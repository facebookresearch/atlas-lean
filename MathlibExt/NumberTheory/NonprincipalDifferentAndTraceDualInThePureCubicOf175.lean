/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The nonprincipal different of the pure cubic field of radicand 175 -/

namespace MetaMathlibExt
open NumberField Ideal Matrix
open scoped NumberField
section Coordinates
variable {F T : Type*} [CommRing F] [CommRing T] [Algebra F T]
private abbrev vec (a b : T) (x y z : F) : T :=
  algebraMap F T x+algebraMap F T y*a+algebraMap F T z*b
private lemma coord (a b : T) (e : Module.Basis (Fin 3) F T) (E : ⇑e = ![1, a, b]) (x y z : F) :
    e.equivFun (vec a b x y z)=![x,y,z] := by
  have H : vec a b x y z=x • e 0+y • e 1+z • e 2 := by simp [E,vec,Algebra.smul_def]
  rw [H]; funext i; simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    Module.Basis.equivFun_apply,Module.Basis.repr_self]; fin_cases i <;> simp
private lemma expand (a b : T) (e : Module.Basis (Fin 3) F T) (E : ⇑e = ![1, a, b]) (u : T) :
    ∃ x y z : F, u=vec a b x y z := by
  refine ⟨e.repr u 0,e.repr u 1,e.repr u 2,(e.sum_repr u).symm.trans ?_⟩
  rw [Fin.sum_univ_three]; simp [E,vec,Algebra.smul_def]
private lemma mulVec (a b : T) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a) (C : a * b = 35)
    (x y z i j k : F) : vec a b x y z * vec a b i j k =
      vec a b (x*i+35*(y*k+z*j)) (x*j+y*i+7*z*k) (x*k+z*i+5*y*j) := by
  let g := algebraMap F T; dsimp only [vec]; simp only [map_add,map_mul,map_ofNat]
  linear_combination (g y*g j)*A+(g z*g k)*B+(g y*g k+g z*g j)*C
private lemma matrix (a b : T) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a) (C : a * b = 35)
    (e : Module.Basis (Fin 3) F T) (E : ⇑e = ![1, a, b]) (x y z : F) :
    Algebra.leftMulMatrix e (vec a b x y z)=!![x,35*z,35*y;y,x,7*z;z,5*y,x] := by
  let M : Matrix (Fin 3) (Fin 3) F := !![x,35*z,35*y;y,x,7*z;z,5*y,x]
  have H (j : Fin 3) : vec a b x y z*e j=M 0 j • e 0+M 1 j • e 1+M 2 j • e 2 := by
    let m := algebraMap F T
    rw [E]; fin_cases j
    · change vec a b x y z*1=x • (1:T)+y • a+z • b; simp [vec,Algebra.smul_def]
    · change vec a b x y z*a=(35*z) • (1:T)+x • a+(5*y) • b
      simp only [vec,Algebra.smul_def,map_mul,map_ofNat]; linear_combination m y*A+m z*C
    · change vec a b x y z*b=(35*y) • (1:T)+(7*z) • a+x • b
      simp only [vec,Algebra.smul_def,map_mul,map_ofNat]; linear_combination m z*B+m y*C
  change _=M; ext j k; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; simp only [map_add,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self]; fin_cases j <;> simp
end Coordinates
variable {K : Type*} [Field K] [NumberField K]
private abbrev toK (a : 𝓞 K) : K := a
private noncomputable def bQ (e : Module.Basis (Fin 3) ℤ (𝓞 K)) :=
  e.localizationLocalization ℚ (nonZeroDivisors ℤ) K
private lemma bQE (a b : 𝓞 K) (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) :
    ⇑(bQ e) = ![(1:K),toK a,toK b] := by
  funext i; rw [bQ,Module.Basis.localizationLocalization_apply,E]; fin_cases i <;> simp [toK]
private lemma castVec (a b : 𝓞 K) (x y z : ℤ) : toK (vec a b x y z)=
    vec (toK a) (toK b) (x:ℚ) (y:ℚ) (z:ℚ) := by simp [vec,toK,eq_intCast]
private lemma intMem (a b : 𝓞 K) (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b])
    (x y z : ℚ) : vec (toK a) (toK b) x y z∈(1:Submodule (𝓞 K) K) ↔
      ∃ i j k : ℤ, x=i ∧ y=j ∧ z=k := by
  rw [Submodule.mem_one]; constructor
  · rintro ⟨u,H⟩; obtain ⟨i,j,k,rfl⟩ := expand a b e E u
    change toK (vec a b i j k)=_ at H; rw [castVec] at H
    have V := congrArg (bQ e).equivFun H.symm; rw [coord _ _ _ (bQE a b e E),
      coord _ _ _ (bQE a b e E)] at V
    exact ⟨i,j,k,congrFun V 0,congrFun V 1,congrFun V 2⟩
  · rintro ⟨i,j,k,rfl,rfl,rfl⟩; exact ⟨_,castVec a b i j k⟩
private noncomputable abbrev dual (K : Type*) [Field K] [NumberField K] :=
  Submodule.traceDual ℤ ℚ (1:Submodule (𝓞 K) K)
private lemma dualMem (a b : 𝓞 K) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a) (C : a * b = 35)
    (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) (x y z : ℚ) :
    vec (toK a) (toK b) x y z∈dual K ↔ ∃ i j k : ℤ, x=i/3 ∧ y=j/105 ∧ z=k/105 := by
  have A' : (toK a)^2=5*toK b := by
    simpa only [toK,map_pow,map_mul,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) A
  have B' : (toK b)^2=7*toK a := by
    simpa only [toK,map_pow,map_mul,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) B
  have C' : toK a*toK b=35 := by
    simpa only [toK,map_pow,map_mul,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) C
  have tr (u v w : ℚ) : Algebra.trace ℚ K (vec (toK a) (toK b) u v w)=3*u := by
    rw [Algebra.trace_eq_matrix_trace (bQ e),matrix _ _ A' B' C' _ (bQE a b e E),trace_fin_three]
    change u+u+u=3*u; ring
  have pair (u v w : ℚ) : Algebra.traceForm ℚ K (vec (toK a) (toK b) x y z)
      (vec (toK a) (toK b) u v w)=3*(x*u+35*(y*w+z*v)) := by
    rw [Algebra.traceForm_apply,mulVec _ _ A' B' C',tr]
  rw [dual,Submodule.mem_traceDual]; constructor
  · intro H
    have W (u v w : ℤ) := H _ ((intMem a b e E (u:ℚ) v w).mpr ⟨u,v,w,rfl,rfl,rfl⟩)
    obtain ⟨i,I⟩ := W 1 0 0; obtain ⟨j,J⟩ := W 0 0 1; obtain ⟨k,T⟩ := W 0 1 0
    rw [pair] at I J T; simp only [eq_intCast,Int.cast_one,Int.cast_zero] at I J T
    exact ⟨i,j,k,by linarith,by linarith,by linarith⟩
  · rintro ⟨i,j,k,rfl,rfl,rfl⟩ u H; obtain ⟨m,n,l,rfl⟩ := expand _ _ _ (bQE a b e E) u
    obtain ⟨m,n,l,rfl,rfl,rfl⟩ := (intMem a b e E ..).mp H
    rw [pair]; exact ⟨i*m+j*l+k*n,by simp [eq_intCast]; ring⟩
private lemma differentMem (a b : 𝓞 K) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a) (C : a * b = 35)
    (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) (x y z : ℤ) :
    vec a b x y z ∈ differentIdeal ℤ (𝓞 K) ↔ 105∣x ∧ 21∣y ∧ 15∣z := by
  have A' : (toK a)^2=5*toK b := by
    simpa only [toK,map_pow,map_mul,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) A
  have B' : (toK b)^2=7*toK a := by
    simpa only [toK,map_pow,map_mul,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) B
  have C' : toK a*toK b=35 := by
    simpa only [toK,map_pow,map_mul,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) C
  let D := differentIdeal ℤ (𝓞 K)
  have mem (u : 𝓞 K) : u∈D ↔ toK u∈IsLocalization.coeSubmodule K D := by
    rw [FractionalIdeal.mem_coeSubmodule]; exact ⟨fun h ↦ ⟨u,h,rfl⟩,fun ⟨v,h,H⟩ ↦
      RingOfIntegers.coe_injective H ▸ h⟩
  rw [mem,coeSubmodule_differentIdeal ℤ ℚ,Submodule.mem_div_iff_forall_mul_mem,castVec]
  constructor
  · intro H
    have J (i j k : ℤ) := H _ ((dualMem a b A B C e E ((i:ℚ)/3) ((j:ℚ)/105) ((k:ℚ)/105)).mpr
      ⟨i,j,k,rfl,rfl,rfl⟩)
    have X := J 0 0 1; have Y := J 0 1 0
    rw [mulVec _ _ A' B' C',intMem a b e E] at X Y
    obtain ⟨_,v,w,_,V,W⟩ := X; obtain ⟨_,_,s,_,_,S⟩ := Y
    exact ⟨⟨w,by exact_mod_cast (show (x:ℚ)=105*w by push_cast at W; linarith)⟩,
      ⟨s,by exact_mod_cast (show (y:ℚ)=21*s by push_cast at S; linarith)⟩,
      ⟨v,by exact_mod_cast (show (z:ℚ)=15*v by push_cast at V; linarith)⟩⟩
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ u U; obtain ⟨a',b',c',rfl⟩ := expand _ _ _ (bQE a b e E) u
    obtain ⟨i,j,k,rfl,rfl,rfl⟩ := (dualMem _ _ A B C e E ..).mp U
    rw [mulVec _ _ A' B' C',intMem a b e E]
    refine ⟨35*x*i+7*y*k+5*z*j,x*j+7*y*i+z*k,x*k+5*z*i+y*j,?_,?_,?_⟩ <;> push_cast <;> ring
private noncomputable def residue (a b : 𝓞 K) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a)
    (C : a * b = 35) (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) :
    𝓞 K →+* ZMod 5 := by
  let F (u : 𝓞 K) : ZMod 5 := e.equivFun u 0
  have val (x y z : ℤ) : F (vec a b x y z)=(x:ZMod 5) := by
    change (e.equivFun _ 0:ZMod 5)=_; rw [coord _ _ _ E]; rfl
  refine { toFun := F
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_ }
  · simpa [vec] using val 1 0 0
  · intro x y; obtain ⟨m,n,t,rfl⟩ := expand a b e E x; obtain ⟨i,j,k,rfl⟩ := expand a b e E y
    rw [mulVec _ _ A B C,val,val,val]; push_cast; rw [show (35:ZMod 5)=0 by decide]; ring
  · simpa [vec] using val 0 0 0
  · intro x y; simp [F]
private lemma ideals (a b : 𝓞 K) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a) (C : a * b = 35)
    (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) :
    let P := span {(5:𝓞 K),a,b}; let D := differentIdeal ℤ (𝓞 K)
    P.IsMaximal ∧ P.absNorm=5 ∧ D=span {3*b}*P ∧ D.absNorm=33075 ∧
    ¬P.IsPrincipal ∧ ¬D.IsPrincipal := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f := residue a b A B C e E; let P := span {(5:𝓞 K),a,b}; let D := differentIdeal ℤ (𝓞 K)
  have ev (x y z : ℤ) : f (vec a b x y z)=(x:ZMod 5) := by
    change (e.equivFun _ 0:ZMod 5)=_; rw [coord _ _ _ E]; rfl
  have va : f a=0 := by simpa [vec] using ev 0 1 0
  have vb : f b=0 := by simpa [vec] using ev 0 0 1
  have sur : Function.Surjective f := by
    intro x; obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x; exact ⟨n,map_intCast ..⟩
  have ker : P=RingHom.ker f := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ (rfl|rfl|h); · change f 5=0; rw [map_ofNat]; decide
      · exact va
      · obtain rfl := Set.mem_singleton_iff.mp h; exact vb
    · intro x H; obtain ⟨i,j,k,rfl⟩ := expand a b e E x
      rw [RingHom.mem_ker,ev] at H; obtain ⟨n,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H
      have five : (5:𝓞 K)∈P := subset_span (by simp)
      have ha : a∈P := subset_span (by simp); have hb : b∈P := subset_span (by simp)
      dsimp [vec]; push_cast; exact P.add_mem (P.add_mem (P.mul_mem_right _ five)
        (P.mul_mem_left _ ha)) (P.mul_mem_left _ hb)
  have memP (x y z : ℤ) : vec a b x y z∈P ↔ (5:ℤ)∣x := by
    rw [ker,RingHom.mem_ker,ev]; exact ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have normP : P.absNorm=5 := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,ker,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,Nat.card_zmod]
  have d : D=span {3*b}*P := by
    ext u; obtain ⟨x,y,z,rfl⟩ := expand a b e E u; rw [mem_span_singleton_mul]
    change _∈differentIdeal ℤ (𝓞 K) ↔ _; rw [differentMem a b A B C e E]
    have prod (i j k : ℤ) : (3*b)*vec a b i j k=vec a b (105*j) (21*k) (3*i) := by
      have Z : 3*b=vec a b (0:ℤ) 0 3 := by simp [vec]
      rw [Z,mulVec _ _ A B C]; simp; ring_nf
    constructor
    · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩
      refine ⟨vec a b (5*z) x y,(memP ..).mpr (dvd_mul_right ..),?_⟩
      rw [prod]; dsimp [vec]; push_cast; ring
    · rintro ⟨v,M,H⟩; obtain ⟨i,j,k,rfl⟩ := expand a b e E v
      obtain ⟨i,rfl⟩ := (memP ..).mp M; rw [prod] at H
      have V := congrArg e.equivFun H; rw [coord _ _ _ E,coord _ _ _ E] at V
      exact ⟨⟨j,(congrFun V 0).symm⟩,⟨k,(congrFun V 1).symm⟩,⟨i,by
        have Z : 3*(5*i)=z := congrFun V 2; omega⟩⟩
  have norm (x y z : ℤ) : Algebra.norm ℤ (vec a b x y z)=x^3+175*y^3+245*z^3-105*x*y*z := by
    rw [Algebra.norm_eq_matrix_det e,matrix _ _ A B C e E,Matrix.det_fin_three]
    change x*x*x- x*(7*z)*(5*y)-(35*z)*y*x+(35*z)*(7*z)*z+(35*y)*y*(5*y)-(35*y)*x*z=_
    ring
  have normD : D.absNorm=33075 := by
    have Z : (3*b)=vec a b (0:ℤ) 0 3 := by simp [vec]
    rw [d,map_mul,Ideal.absNorm_span_singleton,Z,norm,normP]; decide
  have np : ¬P.IsPrincipal := by
    rintro ⟨v,H⟩; obtain ⟨x,y,z,rfl⟩ := expand a b e E v
    rw [H,Ideal.absNorm_span_singleton,norm] at normP
    have O := Int.natAbs_eq_iff.mp normP
    have no : ∀ m : ZMod 7, m^3≠5 ∧ m^3≠ -5 := by decide +kernel
    have V : (x:ZMod 7)^3=((x^3+175*y^3+245*z^3-105*x*y*z:ℤ):ZMod 7) := by
      push_cast; rw [show (175:ZMod 7)=0 by decide,show (245:ZMod 7)=0 by decide,
        show (105:ZMod 7)=0 by decide]; ring
    rcases O with Q|Q <;> rw [Q] at V
    · exact (no _).1 (by simpa using V)
    · exact (no _).2 (by simpa using V)
  have nz : (3*b)≠0 := by
    intro Z; rw [d,Z,span_singleton_zero,bot_mul,Ideal.absNorm_bot] at normD; contradiction
  have prime : P.IsMaximal := by rw [ker]; exact RingHom.ker_isMaximal_of_surjective f sur
  refine ⟨prime,normP,d,normD,np,?_⟩
  rintro ⟨v,V⟩; change D=span {v} at V
  have m : v∈span {3*b}*P := by rw [← d,V]; exact subset_span (Set.mem_singleton _)
  obtain ⟨w,_,rfl⟩ := mem_span_singleton_mul.mp m
  apply np; refine ⟨w,(span_singleton_mul_right_inj nz).mp ?_⟩
  rw [← d,V,span_singleton_mul_span_singleton]

/-- **The pure cubic of radicand 175 has a nonprincipal different of norm 33075.**
Use the integral basis $1,\alpha,\beta$ with $\alpha^2=5\beta$, $\beta^2=7\alpha$ and
$\alpha\beta=35$. The trace-dual basis in that coordinate order is
$1/3,\beta/105,\alpha/105$. The different has basis $105,21\alpha,15\beta$.
The ideal $P=(5,\alpha,\beta)$ is maximal and nonprincipal, has absolute norm $5$, and the
different is $(3\beta)P$; the different has absolute norm $33075$ and is not principal.

Source: K. Conrad, [*The different ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf),
Example 4.21, (4.11) and Method 2, pp. 15–16. The coordinate bases are derived here. -/
public theorem nonprincipal_different_and_trace_dual_in_the_pure_cubic_of_175
    (a b : 𝓞 K) (A : a ^ 2 = 5 * b) (B : b ^ 2 = 7 * a) (C : a * b = 35)
    (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) :
    let P := span {(5:𝓞 K),a,b}; let D := differentIdeal ℤ (𝓞 K)
    (∀ x y z : ℚ, ((x:K)+y*(a:K)+z*(b:K))∈Submodule.traceDual ℤ ℚ (1:Submodule (𝓞 K) K) ↔
      ∃ i j k : ℤ, x=i/3 ∧ y=j/105 ∧ z=k/105) ∧
    (∀ x y z : ℤ, (x+y*a+z*b)∈D ↔ 105∣x ∧ 21∣y ∧ 15∣z) ∧
    P.IsMaximal ∧ P.absNorm=5 ∧ D=span {3*b}*P ∧ D.absNorm=33075 ∧
    ¬P.IsPrincipal ∧ ¬D.IsPrincipal := by
  exact ⟨dualMem a b A B C e E,differentMem a b A B C e E,ideals a b A B C e E⟩

end MetaMathlibExt
