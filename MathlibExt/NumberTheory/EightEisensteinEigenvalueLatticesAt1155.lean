/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace BuzzardOrders
open Matrix
public abbrev I := Fin 8
public abbrev V := I → ℤ
public def h : I → V := ![![1,1,1,1,1,1,1,1],
    ![1,-1,1,-1,1,-1,1,-1],
    ![1,1,-1,-1,1,1,-1,-1],
    ![1,-1,-1,1,1,-1,-1,1],
    ![1,1,1,1,-1,-1,-1,-1],
    ![1,-1,1,-1,-1,1,-1,1],
    ![1,1,-1,-1,-1,-1,1,1],
    ![1,-1,-1,1,-1,1,1,-1]]
public def selected : I → Fin 4 → Bool := ![![false,false,false,false],
    ![false,false,true,true],
    ![false,true,false,false],
    ![false,true,true,true],
    ![true,false,false,true],
    ![true,false,true,false],
    ![true,true,false,true],
    ![true,true,true,false]]
public def primes : Fin 4 → ℕ := ![3,5,7,11]
public def leg (q n : ℕ) : ℤ := if n%q=0 then 0 else if (n%q)^(q/2)%q=1 then 1 else -1
public def chi (other : Bool) (u : I) (n : ℕ) : ℤ := ∏ j:Fin 4,if selected u j≠other then leg
    (primes j) n else 1
public def eigen (l : ℕ) : V := fun u => chi false u l+chi true u l
public abbrev eligible (b : Bool) (p : ℕ) := p.Prime ∧ p≤331 ∧ (b=true ∨ p.Coprime 1155)
public def order (b : Bool) := Subring.closure {v:V | ∃ p,eligible b p ∧ eigen p=v}
public def weight (b : Bool) (i : I) : ℤ := if b ∨ i=0 then 1 else 2
public def vec (b : Bool) (i : I) : V := weight b i • h i
public def span (b : Bool) := Submodule.span ℤ (Set.range (vec b))
private lemma xprod (b : Bool) (i j : I) : ∃ k:I,∃ t:Fin 5,vec b i*vec b j=(t.val:ℤ) • vec b k := by
  have z := (by decide +kernel : ∀ (b:Bool) (i j:I),∃ k:I,∃ t:Fin 5,∀ r:I,
    vec b i r*vec b j r=t.val*vec b k r) b i j
  obtain ⟨k,t,ht⟩:=z; exact ⟨k,t,funext (fun r => by simpa [Pi.smul_apply] using ht r)⟩
private lemma closedMul (b : Bool) {x y : V} (hx : x ∈ span b)
    (hy : y ∈ span b) : x * y ∈ span b := by
  induction hx using Submodule.span_induction with
  | mem u h =>
    obtain ⟨i,rfl⟩:=h
    induction hy using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,rfl⟩:=h; obtain ⟨k,t,e⟩:=xprod b i j; rw [e]
      exact (span b).smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
    | zero => rw [mul_zero]; exact (span b).zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact (span b).add_mem hu hv
    | smul a v _ hv => rw [mul_smul_comm]; exact (span b).smul_mem a hv
  | zero => rw [zero_mul]; exact (span b).zero_mem
  | add u v _ _ hu hv => rw [add_mul]; exact (span b).add_mem hu hv
  | smul a v _ hv => rw [smul_mul_assoc]; exact (span b).smul_mem a hv
private def ringOf (b : Bool) : Subring V where
  carrier:=span b
  zero_mem':=(span b).zero_mem
  one_mem':=by
    have e : vec b 0=1 := by funext i; exact (by decide +kernel : ∀ (b:Bool) (i:I),vec b 0 i=1) b i
    exact e ▸ Submodule.subset_span ⟨0,rfl⟩
  add_mem':=(span b).add_mem
  neg_mem':=(span b).neg_mem
  mul_mem':=closedMul b
public def witness : I → ℕ := ![331,29,17,97,19,59,23,43]
private lemma upper (b : Bool) : order b≤ringOf b := by
  apply Subring.closure_le.mpr; rintro _ ⟨p,ep,rfl⟩
  have hp:=ep.2.1
  obtain ⟨i,t,e⟩ := (by decide +kernel : ∀ (b:Bool) (p:Fin 332),eligible b p.val → ∃ i:I,∃ t:Fin 3,
    ∀ u:I,eigen p.val u=t.val*vec b i u) b ⟨p,by omega⟩ ep
  have eq:eigen p=(t.val:ℤ) • vec b i := by ext u; exact e u
  rw [eq]; exact (span b).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
private lemma memT (b : Bool) (p : ℕ) (hp : eligible b p) : eigen p∈order b :=
    Subring.subset_closure ⟨p,hp,rfl⟩
private lemma prodH (v : I) : h v∈order true := by
  have mem (p:Fin 4) : eigen (primes p)∈order true := memT _ _ ((by decide +kernel : ∀ p,
    eligible true (primes p)) p)
  have words := (by decide +kernel : ∀ v:I,∃ a b c:Bool,∀ u:I,h v u=
    (if a then eigen 3 u else 1)*(if b then eigen 5 u else 1)*(if c then eigen 11 u else 1)) v
  obtain ⟨a,b,c,e⟩:=words
  have choice (a:Bool) (j:Fin 4) : (if a then eigen (primes j) else (1:V))∈order true := by
    cases a <;> simp [mem]
  have eq:h v=(if a then eigen 3 else 1)*(if b then eigen 5 else 1)*(if c then eigen 11 else
    1) := by
    funext u; cases a <;> cases b <;> cases c <;> exact e u
  rw [eq]; exact (order true).mul_mem ((order true).mul_mem (choice a 0) (choice b 1)) (choice c 3)
private lemma lower (b : Bool) : span b≤(order b).toAddSubgroup.toIntSubmodule := by
  apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; change vec b i∈order b
  cases b with
  | true => simpa [vec,weight] using prodH i
  | false => by_cases h:i=0
             · subst i
               have eq:vec false 0=1 := funext ((by decide +kernel : ∀ u:I,vec false 0 u=1))
               rw [eq]; exact (order false).one_mem
             · have eq:eigen (witness i)=vec false i := funext ((by decide +kernel : ∀ i:I,
               i≠0 → ∀ u:I,eigen (witness i) u=vec false i u) i h)
               rw [←eq]; apply memT; exact (by decide +kernel : ∀ i,eligible false (witness i)) i
public def W : Matrix I I ℤ := fun r c => h c r
public def Dm (b : Bool) : Matrix I I ℤ := diagonal (weight b)
public def A (b : Bool) : Matrix I I ℤ := W*Dm b
private lemma square : W*W=(8:ℤ) • (1:Matrix I I ℤ) := by ext i j; revert i j; decide +kernel
private lemma nons (b : Bool) (i : I) : weight b i≠0 ∧ weight b i∣weight b 1 :=
    (by decide +kernel : ∀ b i,weight b i≠0 ∧ weight b i∣weight b 1) b i
private lemma aij (b : Bool) (i j : I) : A b i j=vec b j i := by
  simp [A,Dm,vec,W,Matrix.mul_diagonal,mul_comm]
private lemma rangeEq (b : Bool) : LinearMap.range (Matrix.toLin' (A b))=span b := by
  apply le_antisymm
  · rintro v ⟨x,rfl⟩
    have eq : (A b).mulVec x=∑ j:I,x j • vec b j := by
      ext i; simp [Matrix.mulVec,dotProduct,Finset.sum_apply,aij,mul_comm]
    rw [Matrix.toLin'_apply,eq]
    exact (span b).sum_mem (fun j _ => (span b).smul_mem _ (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; refine ⟨Pi.single i 1,?_⟩
    ext j; simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Pi.single_apply,aij]
private lemma transform (b : Bool) (x : V) :
    W.mulVec ((A b).mulVec x)=fun i => 8*weight b i*x i := by
  rw [Matrix.mulVec_mulVec, A,←Matrix.mul_assoc,square]; ext i
  rw [smul_mul_assoc,one_mul,Matrix.smul_mulVec]; simp [Dm,Matrix.mulVec_diagonal,mul_assoc]
private lemma invert : Function.Injective W.mulVec := by
  intro x y e; have z:=congrArg W.mulVec e; simp only [Matrix.mulVec_mulVec,square] at z
  ext i; have zi:=congrFun z i; simpa [Matrix.smul_mulVec] using zi
private lemma memOrder (b : Bool) (v : V) : v∈order b ↔ v∈span b := ⟨fun h => upper b h,
    fun h => lower b h⟩
private lemma divis (b : Bool) (v : V) : v∈order b ↔ ∀ i:I,8*weight b i∣W.mulVec v i := by
  rw [memOrder,←rangeEq]; constructor
  · rintro ⟨x,rfl⟩ i; exact ⟨x i,congrFun (transform b x) i⟩
  · intro h; choose x hx using h; refine ⟨x,invert ?_⟩; ext i
    exact (congrFun (transform b x) i).trans (hx i).symm
private lemma injection (b : Bool) : Function.Injective (Matrix.toLin' (A b)) := by
  intro x y e; have h:=congrArg W.mulVec e
  change W.mulVec ((A b).mulVec x)=W.mulVec ((A b).mulVec y) at h
  rw [transform,transform] at h; ext i
  exact mul_left_cancel₀ (mul_ne_zero (by decide) (nons b i).1) (congrFun h i)
private lemma idxDet (M : Matrix I I ℤ) (hi : Function.Injective (Matrix.toLin' M)) :
    (Matrix.toLin' M).range.toAddSubgroup.index=M.det.natAbs := by
  let L:=Matrix.toLin' M
  let e:=LinearEquiv.ofInjective L hi
  have eq : L.range.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e.toAddEquiv : V →+ L.range)=L := by
    ext; rfl
  have detEq:=Submodule.natAbs_det_equiv L.range e.toAddEquiv
  rw [eq] at detEq; rw [AddSubgroup.index_eq_card]
  change Nat.card (V ⧸ L.range)=M.det.natAbs
  exact detEq.symm.trans (congrArg Int.natAbs (LinearMap.det_toLin' M))
private lemma absHelper (d : ℤ) (h : d * d = 8 ^ 8 * 1) : d.natAbs = 4096 := by
  have e:=congrArg Int.natAbs h
  change (d*d).natAbs=16777216 at e; rw [Int.natAbs_mul] at e
  apply (Nat.pow_left_inj (by decide : 2≠0)).mp
  rw [pow_two,e,show (4096:ℕ)^2=16777216 by decide]
private lemma detW : W.det.natAbs=4096 := by
  apply absHelper; have h:=congrArg Matrix.det square
  simpa only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,Fintype.card_fin] using h
private lemma idx (b : Bool) : (order b).toAddSubgroup.index=if b then 4096 else 524288 := by
  have eq : (order b).toAddSubgroup=(Matrix.toLin' (A b)).range.toAddSubgroup := by
    ext v; exact (memOrder b v).trans (rangeEq b ▸ Iff.rfl)
  rw [eq,idxDet _ (injection b),A,Matrix.det_mul,Int.natAbs_mul,detW,Dm,Matrix.det_diagonal]
  exact (by decide +kernel : ∀ b:Bool,
    4096*(∏ i:I,weight b i).natAbs=(if b then 4096 else 524288)) b
private lemma conductor (b : Bool) (x : V) : (∀ y:V,x*y∈order b) ↔ ∀ j:I,8*weight b 1∣x j := by
  constructor
  · intro h j; have g:=(divis b _).mp (h (Pi.single j 1)) 1
    have eq : W.mulVec (x*Pi.single j 1) 1=W 1 j*x j := by
      simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
    rw [eq] at g
    rcases (by decide +kernel : ∀ j:I,W 1 j=1 ∨ W 1 j= -1) j with e|e <;> simpa [e] using g
  · intro h y; apply (divis b _).mpr; intro i
    change _∣∑ j:I,W i j*(x j*y j)
    apply Finset.dvd_sum; intro j _; apply dvd_mul_of_dvd_right; apply dvd_mul_of_dvd_left
    exact dvd_trans (mul_dvd_mul_left 8 (nons b i).2) (h j)
end BuzzardOrders
open BuzzardOrders

/-- **Two integral Hecke orders on eight Eisenstein characters at level 1155.**
Take the quadratic characters at $3,5,7,11$. For $u=(a,b,c)\in(\mathbb Z/2)^3$ let
$\chi_u$ take the factors with exponents $(a,b,c,a+c)$, reduced modulo two, and let
$\psi_u$ take the others. Set $T_\ell(u)=\chi_u(\ell)+\psi_u(\ell)$ and
$h_v(u)=(-1)^{u\cdot v}$. For primes $\ell\le331$ away from 1155 the unital ring in
$\mathbb Z^8$ generated by $T_\ell$ is $\mathbb Zh_0+\sum_{v\ne0}2\mathbb Zh_v$.
Including primes dividing 1155 gives $\sum_v\mathbb Zh_v$. Their indices are 524288
and 4096; their conductor ideals are $16\mathbb Z^8$ and $8\mathbb Z^8$ respectively.
In lexicographic order on $v$, witnesses for $2h_v$ are $331,29,17,97,19,59,23,43$.

Source: Kevin Buzzard, *Weight one Eisenstein series*,
[p. 1, the two-character coefficient formula](https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/weight_one_eisenstein_series.pdf#page=1). -/
public theorem two_integral_hecke_orders_on_eight_eisenstein_characters_at_level_1155 :
    (∀ b:Bool,∀ v:V,v∈order b ↔ v∈span b) ∧
    (∀ b:Bool,(order b).toAddSubgroup.index=if b then 4096 else 524288) ∧
    (∀ (b:Bool) (x:V),(∀ y:V,x*y∈order b) ↔ ∀ j:I,8*weight b 1∣x j) ∧
    (∀ i:I,eigen (witness i)=(2:ℤ) • h i) ∧
    (eigen 3=h 3 ∧ eigen 5=h 5 ∧ eigen 7=h 7 ∧ eigen 11=h 1) := by
  refine ⟨memOrder,idx,conductor,?_,?_,?_,?_,?_⟩
  · intro i; exact funext ((by decide +kernel : ∀ i j:I,eigen (witness i) j=2*h i j) i)
  all_goals apply funext; decide +kernel
end MetaMathlibExt
