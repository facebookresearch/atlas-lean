/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.Order
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.NumberTheory.NumberField.QuadraticDedekindZeta
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.NumberField.DedekindZetaNeZero
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticCharacterAux
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic

open scoped Quaternion Pointwise
open QuaternionAlgebra NumberField
namespace MetaMathlibExt
namespace SevenNormTheta

private abbrev Q := ℍ[ℚ,(-1:ℚ),(-7:ℚ)]
private abbrev V := Fin 4 → ℤ
private def G (a b : ℚ) : Q := ⟨a,b,0,0⟩
private def B : Q := ⟨1/2,0,1/2,0⟩
private def iQ := G 0 1
private def vmap (v : V) := G (v 0) (v 1)+B*G (v 2) (v 3)
private def oLin : V →ₗ[ℤ] Q where
  toFun := vmap
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp [vmap,G,B] <;> ring
  map_smul' t x := by apply QuaternionAlgebra.ext <;> simp [vmap,G,B,zsmul_eq_mul] <;> ring
/-- The order with basis one, i, half of one plus j, and its right product with i. -/
public noncomputable def order : Submodule ℤ ℍ[ℚ,(-1:ℚ),(-7:ℚ)] := LinearMap.range oLin
private lemma om (v : V) : vmap v ∈ order := ⟨v,rfl⟩
private lemma gO (a b : ℤ) : G a b ∈ order := ⟨![a,b,0,0],by ext <;> simp [oLin,vmap,G,B]⟩
private lemma bO : B ∈ order := ⟨![0,0,1,0],by ext <;> norm_num [oLin,vmap,G,B]⟩
private lemma oMul (x y : V) : vmap x*vmap y=
    vmap ![1*x 0*y 0-1*x 1*y 1-1*x 1*y 3-2*x 2*y 2-2*x 3*y 3,
    1*x 0*y 1+1*x 1*y 0+1*x 1*y 2-2*x 2*y 3+2*x 3*y 2,
    1*x 0*y 2+1*x 1*y 3+1*x 2*y 0+1*x 2*y 2-1*x 3*y 1,
    1*x 0*y 3-1*x 1*y 2+1*x 2*y 1+1*x 2*y 3+1*x 3*y 0] := by
  ext <;> simp [vmap,G,B] <;> ring
private lemma order_full : IsOrder order where
  one_mem := by convert gO 1 0 using 1; ext <;> norm_num [G]
  mul_mem := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,(oMul x y).symm⟩
  fg := by simp [order]
  spanTop := by
    apply top_unique; intro x _; let L := Submodule.span ℚ (order : Set Q)
    have h (v : V) : vmap v ∈ L := Submodule.subset_span (om v)
    have H := L.add_mem (L.add_mem (L.smul_mem (x.re-x.imJ) (h ![1,0,0,0]))
      (L.smul_mem (x.imI+x.imK) (h ![0,1,0,0]))) (L.add_mem
      (L.smul_mem (2*x.imJ) (h ![0,0,1,0])) (L.smul_mem (-2*x.imK) (h ![0,0,0,1])))
    convert H using 1; ext <;> simp [vmap,G,B] <;> ring
private def N (x : Q) := x.re^2+x.imI^2+7*x.imJ^2+7*x.imK^2
private def T (x : Q) := x.imJ^2+x.imK^2
private lemma nm (x y : Q) : N (x*y)=N x*N y := by simp [N]; ring
private lemma pos {x : Q} (hx : x ≠ 0) : 0 < N x := by
  contrapose! hx; unfold N at hx; ext <;> change _=0 <;>
    nlinarith [sq_nonneg x.re,sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
private lemma tin {x : Q} : 0≤T x := by dsimp [T]; positivity
private lemma nO {x : Q} (hx : x ∈ order) : ∃ k : ℕ, 4*N x=k ∧ ∃ j : ℕ, 4*T x=j := by
  obtain ⟨v,rfl⟩ := hx
  let a := 2*v 0+v 2; let b := 2*v 1+v 3; let t := v 2^2+v 3^2
  have ht : 0≤t := by dsimp [t]; positivity
  have hn : 0≤a^2+b^2+7*t := by positivity
  refine ⟨(a^2+b^2+7*t).toNat,?_,t.toNat,?_⟩ <;>
    rw [←Int.cast_natCast (R:=ℚ),Int.toNat_of_nonneg (by assumption)] <;>
    simp [a,b,t,N,T,oLin,vmap,G,B] <;> ring
private lemma denom (L : Submodule ℤ Q) (hL : L.FG) :
    ∃ d : ℕ, d≠0 ∧ ∀ x ∈ L, (d:ℤ) • x ∈ order := by
  induction L,hL using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d,hd,hx⟩ := exists_natCast_smul_mem_of_mem_span (Λ:=order) (y:=x)
      (by rw [order_full.spanTop]; trivial)
    refine ⟨d,hd,?_⟩; intro y hy; obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]; exact order.smul_mem _ hx
  | sup A B _ _ ha hb =>
    obtain ⟨a,ha,m⟩ := ha; obtain ⟨b,hb,n⟩ := hb
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩; intro x hx; obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add,Nat.cast_mul]; apply order.add_mem
    · rw [mul_comm,mul_smul]; exact order.smul_mem _ (m _ hy)
    · rw [mul_smul]; exact order.smul_mem _ (n _ hz)
private lemma norm_int {M : Submodule ℤ Q} (hM : IsOrder M) {x : Q} (hx : x ∈ M) :
    ∃ n : ℤ, N x=n := by
  obtain ⟨d,hd,den⟩ := denom M hM.fg
  have px (k : ℕ) : x^k ∈ M := by
    induction k with
    | zero => simpa using hM.one_mem
    | succ k ih => simpa [pow_succ] using hM.mul_mem ih hx
  have np (k : ℕ) : N (x^k)=N x^k := by
    induction k with
    | zero => norm_num [N]
    | succ k ih => rw [pow_succ,pow_succ,nm,ih]
  have bound (k : ℕ) : (N x).den^k≤4*d^2 := by
    obtain ⟨n,e,_⟩ := nO (den _ (px k)); have sc : 4*(d:ℚ)^2*(N x)^k=n := by
      rw [←np,←e]; simp [N,zsmul_eq_mul]; ring
    have ne : (d:ℚ)≠0 := by exact_mod_cast hd
    have eq : (N x)^k=Rat.divInt n (4*(d:ℤ)^2) := by
      rw [Rat.divInt_eq_div]; push_cast
      apply (eq_div_iff (by positivity)).mpr; linarith only [sc]
    have h := Rat.den_dvd n (4*(d:ℤ)^2); rw [←eq,Rat.den_pow] at h
    exact Nat.le_of_dvd (by positivity) (by exact_mod_cast h)
  refine ⟨(N x).num,((Rat.den_eq_one_iff _).mp ?_).symm⟩; have := (N x).den_pos
  by_contra h; exact (bound _).not_gt (Nat.lt_pow_self (show 1<(N x).den by omega))
private lemma maximal : IsMaximalOrder order := by
  refine ⟨order_full,fun M hm le => le_antisymm ?_ le⟩; intro x hx
  obtain ⟨n,hn⟩ := norm_int hm hx
  have dot (v : V) : ∃ n : ℤ, N (x+vmap v)-N x-N (vmap v)=n := by
    have h := le (om v); obtain ⟨b,hb⟩ := norm_int hm (M.add_mem hx h)
    obtain ⟨c,hc⟩ := norm_int hm h
    exact ⟨b-n-c,by rw [hb,hc,hn]; push_cast; rfl⟩
  obtain ⟨a,ha⟩ := dot ![1,0,0,0]; obtain ⟨b,hb⟩ := dot ![0,1,0,0]
  obtain ⟨c,hc⟩ := dot ![0,0,1,0]; obtain ⟨d,hd⟩ := dot ![0,0,0,1]
  unfold N at hn
  have eA : (a:ℚ)=2*x.re := by
    norm_num [vmap,G,B,N] at ha
    linarith only [ha]
  have eB : (b:ℚ)=2*x.imI := by
    norm_num [vmap,G,B,N] at hb
    linarith only [hb]
  have eC : (c:ℚ)=x.re+7*x.imJ := by
    norm_num [vmap,G,B,N] at hc
    linarith only [hc]
  have eD : (d:ℚ)=x.imI-7*x.imK := by
    norm_num [vmap,G,B,N] at hd
    linarith only [hd]
  let R := 2*c-a; let S := 2*d-b
  have eq : R^2+S^2=7*(4*n-a^2-b^2) := by
    exact_mod_cast (show ((R:ℚ)^2+(S:ℚ)^2)=7*(4*(n:ℚ)-(a:ℚ)^2-(b:ℚ)^2) by
      dsimp [R,S]; push_cast; rw [eA,eB,eC,eD,←hn]; ring)
  have res := congrArg (Int.castRingHom (ZMod 7)) eq
  simp only [map_add,map_pow,map_mul,map_sub,map_ofNat,show (7:ZMod 7)=0 by decide,
    zero_mul,eq_intCast] at res
  have H := (by decide +kernel : ∀ x y : ZMod 7, x^2+y^2=0 → x=0 ∧ y=0) _ _ res
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H.1
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H.2
  change 2*c-a=7*u at hu; change 2*d-b=7*v at hv
  have huQ : 2*(c:ℚ)-a=7*u := by exact_mod_cast hu
  have h₁ : (2:ℚ)*x.imJ=u := by linarith only [eA,eC,huQ]
  have h₂ : -2*x.imK=v := by linarith only [eB,eD,show 2*(d:ℚ)-b=7*v by exact_mod_cast hv]
  refine ⟨![c-4*u,d-4*v,u,v],?_⟩; apply QuaternionAlgebra.ext <;> simp [oLin,vmap,G,B] <;> linarith

private abbrev K := QuadraticAlgebra ℚ (-2) 1
local instance nonsplit : Fact (∀ r : ℚ, r^2 ≠ -2+1*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (2*r-1)]⟩
local instance quadraticNumber : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
private lemma degree : Module.finrank ℚ K=2 := QuadraticAlgebra.finrank_eq_two ..
private def delta : K := ⟨-1,2⟩
private lemma dsq : delta^2=(-7:ℤ) := by ext <;> norm_num [delta,sq]
private lemma sqfree : Squarefree (-7:ℤ) := by
  rw [←Int.squarefree_natAbs]; exact (by decide : Nat.Prime 7).squarefree
private lemma disc : NumberField.discr K= -7 := by
  simpa using NumberField.discr_eq_of_sq_eq degree dsq sqfree (by decide)
private lemma pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [degree] at h; have le : NumberField.InfinitePlace.nrComplexPlaces K≤1 := by omega
  rw [disc,degree]
  interval_cases e : NumberField.InfinitePlace.nrComplexPlaces K <;>
    norm_num [Nat.factorial]; nlinarith [Real.pi_gt_three]
private abbrev ZK := 𝓞 K
private def ik (v : ℤ × ℤ) : K := ⟨v.1,v.2⟩
private lemma coords (x : K) : x ∈ integralClosure ℤ K ↔ ∃ v,ik v=x := by
  rw [NumberField.mem_integralClosure_iff_of_sq_eq degree dsq sqfree (by decide)]
  have e : (1+delta)/2=(⟨0,1⟩:K) := by apply (div_eq_iff (by norm_num)).mpr; decide +kernel
  have E (a b : ℤ) : (a:K)+b*(⟨0,1⟩:K)=ik (a,b) := by ext <;> simp [ik]
  simp only [show (-7:ℤ)%4=1 by decide,ite_true,e,E]; constructor
  · rintro ⟨a,b,h⟩; exact ⟨(a,b),h.symm⟩
  · rintro ⟨⟨a,b⟩,h⟩; exact ⟨a,b,h.symm⟩
private noncomputable def liftK (v : ℤ × ℤ) : ZK := ⟨ik v,(coords _).mpr ⟨v,rfl⟩⟩
private lemma ikInj : Function.Injective liftK := by
  intro v w e; apply Prod.ext
  · exact Int.cast_injective (α:=ℚ) (congrArg (fun x : ZK => x.val.re) e)
  · exact Int.cast_injective (α:=ℚ) (congrArg (fun x : ZK => x.val.im) e)
private lemma ikSur (x : ZK) : ∃ v,liftK v=x := by
  obtain ⟨v,h⟩ := (coords x.val).mp x.property; exact ⟨v,Subtype.ext h⟩
private def form (v : ℤ × ℤ) := v.1^2+v.1*v.2+2*v.2^2
private lemma fpos (v : ℤ × ℤ) : 0≤form v := by
  unfold form; nlinarith [sq_nonneg (2*v.1+v.2),sq_nonneg v.2]
private lemma nform (v : ℤ × ℤ) : Algebra.norm ℤ (liftK v)=form v := by
  apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int]; change Algebra.norm ℚ (ik v)=_
  rw [Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def]; simp [ik,form]; ring
private lemma spanEq (v : ℤ × ℤ) : (Ideal.span {liftK v}).absNorm=(form v).toNat := by
  rw [Ideal.absNorm_span_singleton,nform]; have := fpos v; omega
private lemma unitK (u : ZKˣ) : u.val=1 ∨ u.val= -1 := by
  obtain ⟨v,hv⟩ := ikSur u.val
  have nu : IsUnit (Algebra.norm ℤ u.val) := u.isUnit.map (Algebra.norm ℤ)
  rw [←hv,nform] at nu
  have eq : form v=1 := (Int.isUnit_iff.mp nu).resolve_right (by have := fpos v; omega)
  have b : v.2=0 := by
    unfold form at eq; by_contra ne; have : 1≤v.2^2 := by nlinarith [sq_pos_of_ne_zero ne]
    nlinarith [sq_nonneg (2*v.1+v.2)]
  have a : v.1=1 ∨ v.1= -1 := by apply sq_eq_one_iff.mp; simpa [form,b] using eq
  rw [←hv]; rcases a with h|h
  · left; apply Subtype.ext; have e : v=(1,0) := Prod.ext h b; rw [e]; rfl
  · right; apply Subtype.ext; have e : v=(-1,0) := Prod.ext h b; rw [e]; rfl
private lemma liftNeg (v : ℤ × ℤ) : liftK (-v)= -liftK v := by
  apply Subtype.ext; ext <;> simp [liftK,ik]
private lemma associate {v w : ℤ × ℤ} :
    Ideal.span {liftK v}=Ideal.span {liftK w} ↔ v=w ∨ v= -w := by
  rw [Ideal.span_singleton_eq_span_singleton]; constructor
  · rintro ⟨u,hu⟩; rcases unitK u with e|e
    · left; apply ikInj; simpa [e] using hu
    · right; apply ikInj; rw [liftNeg]; simpa [e] using congrArg Neg.neg hu
  · rintro (rfl|rfl); exacts [Associated.refl _, by rw [liftNeg]; exact ⟨-1,by simp⟩]
private def ideals (n : ℕ) := {I : Ideal ZK // I.absNorm=n}
private def bin (n : ℕ) := {v : ℤ × ℤ // form v=n}
private lemma generator {n : ℕ} (I : ideals n) : ∃ v : bin n, Ideal.span {liftK v.val}=I.val := by
  let principal : IsPrincipalIdealRing ZK := pid
  obtain ⟨a,ha⟩ := IsPrincipalIdealRing.principal I.val; obtain ⟨v,rfl⟩ := ikSur a
  have h := I.property; rw [ha,spanEq] at h
  refine ⟨⟨v,?_⟩,ha.symm⟩
  have := fpos v
  omega
private lemma countBin {n : ℕ} (hn : n ≠ 0) : Nat.card (bin n)=2*Nat.card (ideals n) := by
  classical
  choose g hg using (fun I : ideals n => generator I)
  let f (a : Bool × ideals n) : bin n :=
    if a.1 then g a.2 else ⟨-(g a.2).val,by simpa [form] using (g a.2).property⟩
  have test (a : Bool × ideals n) : Ideal.span {liftK (f a).val}=a.2.val := by
    obtain ⟨b,i⟩ := a; cases b <;> simp only [f,Bool.false_eq_true,↓reduceIte]
    · exact ((associate ..).mpr (Or.inr rfl)).trans (hg i)
    · exact hg i
  have nz (I : ideals n) : (g I).val≠ -(g I).val := by
    intro h; have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
    change (g I).val.1= -(g I).val.1 at h₁; change (g I).val.2= -(g I).val.2 at h₂
    have hf := (g I).property
    simp [form,show (g I).val.1=0 by omega,show (g I).val.2=0 by omega] at hf
    exact hn (by exact_mod_cast hf.symm)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ h
      have e : i=j := Subtype.ext ((test _).symm.trans
        ((congrArg (fun v : bin n => Ideal.span {liftK v.val}) h).trans (test _)))
      subst j; cases a <;> cases b <;>
        first | rfl | exact False.elim (nz i (congrArg Subtype.val h))
              | exact False.elim (nz i (congrArg Subtype.val h.symm))
    · intro x; let I : ideals n := ⟨_,(spanEq x.val).trans (by rw [x.property,Int.toNat_natCast])⟩
      rcases associate.mp (hg I) with h|h
      · exact ⟨(true,I),Subtype.ext h⟩
      · exact ⟨(false,I),Subtype.ext (by change -(g I).val=x.val; rw [h,neg_neg])⟩
  rw [←Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,
    show Nat.card Bool=2 by simp [Nat.card_eq_fintype_card]]


private def chi (n : ℕ) : ℤ := (![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) ⟨n%7,Nat.mod_lt _ (by decide)⟩
private lemma charEq (n : ℕ) : kroneckerSym (-7) n=chi n := by
  obtain ⟨c,hc,_⟩ := quadraticDirichletCharacter (-7) (Or.inl ⟨sqfree,by decide⟩)
  have eq : (n:ZMod 7)=((n%7:ℕ):ZMod 7) := by simp
  have e : kroneckerSym (-7) n=kroneckerSym (-7) (n%7) := by rw [←hc,←hc]; exact congrArg c eq
  rw [e]
  exact (by decide +kernel : ∀ r : Fin 7, kroneckerSym (-7) r.val=
    (![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) r) ⟨n%7,Nat.mod_lt _ (by decide)⟩
private lemma idealSum {n : ℕ} (hn : n ≠ 0) : (Nat.card (ideals n):ℤ)=∑ d ∈ n.divisors,chi d := by
  let f (n : ℕ) : ℂ := Nat.card (ideals n)
  let g (n : ℕ) : ℂ := chi n
  have bound {s : ℂ} (hs : 1<s.re) : LSeriesSummable g s := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro j _; let r : Fin 7 := ⟨j%7,Nat.mod_lt _ (by decide)⟩
    change ‖(((![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) r):ℂ)‖≤1
    exact (by intro t; fin_cases t <;> norm_num : ∀ t : Fin 7,
      ‖(((![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) t):ℂ)‖≤1) r
  let conv := LSeries.convolution (1:ℕ → ℂ) g
  have eq {s : ℂ} (hs : 1<s.re) : LSeries f s=LSeries conv s := by
    change dedekindZeta K s=LSeries (LSeries.convolution 1 g) s
    rw [dedekindZeta_eq_riemannZeta_mul_quadraticLSeries degree hs,
      LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (bound hs),
      LSeries_one_eq_riemannZeta hs,disc]
    congr 2; funext k; rw [charEq]
  have nz : LSeries f (2:ℂ)≠0 := dedekindZeta_ne_zero_of_one_lt_re K (by norm_num)
  have finite (b : ℕ → ℂ) (h : LSeries b 2≠0) : LSeries.abscissaOfAbsConv b<⊤ := by
    apply lt_top_iff_ne_top.mpr; intro e
    exact h (congrFun (LSeries_eq_zero_of_abscissaOfAbsConv_eq_top e) 2)
  have H := LSeries.eq_of_LSeries_eventually_eq (finite f nz)
    (finite conv ((eq (s:=2) (by norm_num)) ▸ nz)) (by
    filter_upwards [Filter.eventually_gt_atTop (1:ℝ)] with x hx; exact eq (by simpa using hx)) hn
  change (Nat.card (ideals n):ℂ)=LSeries.convolution 1 g n at H
  rw [LSeries.convolution_def] at H
  change (Nat.card (ideals n):ℂ)=∑ p ∈ n.divisorsAntidiagonal,(1:ℂ)*g p.2 at H
  rw [Nat.sum_divisorsAntidiagonal' (fun _ b => (1:ℂ)*g b)] at H
  exact_mod_cast (show (Nat.card (ideals n):ℂ)=((∑ d ∈ n.divisors,chi d:ℤ):ℂ) by
    push_cast; simpa [g] using H)
private def coeff (n : ℕ) : ℤ := if n=0 then 1 else 2*∑ d ∈ n.divisors,chi d
private lemma binCoeff (n : ℕ) : (Nat.card (bin n):ℤ)=coeff n := by
  by_cases hn : n=0
  · subst n; have only (x : bin 0) : x.val=(0,0) := by
      have h := x.property; change form x.val=0 at h; unfold form at h; apply Prod.ext
      · change x.val.1=0
        nlinarith [sq_nonneg (x.val.1+x.val.2),sq_nonneg x.val.1,sq_nonneg x.val.2]
      · change x.val.2=0; nlinarith [sq_nonneg (2*x.val.1+x.val.2),sq_nonneg x.val.2]
    let singleton : Unique (bin 0) := ⟨⟨⟨(0,0),rfl⟩⟩,fun x => Subtype.ext (only x)⟩
    simp [coeff]
  · rw [countBin hn,Nat.cast_mul,idealSum hn]; simp [coeff,hn]
private instance finiteBin (n : ℕ) : Finite (bin n) := by
  let f (v : bin n) (i : Fin 2) : ℤ := ![v.val.1,v.val.2] i
  have B (v : bin n) : ∀ i, f v i ∈ Finset.Icc (-(n:ℤ)-1) (n+1) := by
    have h := v.property; change form v.val=(n:ℤ) at h; unfold form at h
    have a : v.val.1^2≤2*n := by nlinarith [sq_nonneg (v.val.1+v.val.2),sq_nonneg v.val.2]
    have b : v.val.2^2≤n := by nlinarith [sq_nonneg (2*v.val.1+v.val.2),sq_nonneg v.val.2]
    intro i; fin_cases i <;> rw [Finset.mem_Icc] <;> dsimp [f] <;>
      constructor <;> nlinarith [sq_nonneg ((n:ℤ)-1)]
  exact Finite.of_injective (fun v : bin n => fun i : Fin 2 =>
    (⟨f v i,B v i⟩ : ↑(Finset.Icc (-(n:ℤ)-1) (n+1))))
    (fun v w h => Subtype.ext (Prod.ext (congrArg Subtype.val (congrFun h 0))
      (congrArg Subtype.val (congrFun h 1))))
private def pairQ (a b : ℤ × ℤ) := vmap ![a.1,b.1,a.2,b.2]
private lemma pqNorm (a b : ℤ × ℤ) : N (pairQ a b)=((form a+form b:ℤ):ℚ) := by
  simp [pairQ,form,N,vmap,G,B]; ring
private lemma pqInj {a b c d : ℤ × ℤ} (e : pairQ a b = pairQ c d) : a=c ∧ b=d := by
  have A := congrArg QuaternionAlgebra.re e; have B' := congrArg QuaternionAlgebra.imI e
  have C := congrArg QuaternionAlgebra.imJ e; have D := congrArg QuaternionAlgebra.imK e
  dsimp [pairQ,vmap,G,B] at A B' C D
  constructor <;> apply Prod.ext <;> apply Int.cast_injective (α:=ℚ) <;> linarith
private def shell (n : ℕ) := {x : Q // x ∈ order ∧ N x=n}
private lemma convolution (n : ℕ) :
    Nat.card (shell n)=∑ i : Fin (n+1),Nat.card (bin i)*Nat.card (bin (n-i)) := by
  let F (v : Σ i : Fin (n+1),bin i × bin (n-i)) : shell n := ⟨pairQ v.2.1.val v.2.2.val,
    om _,by
      rw [pqNorm,v.2.1.property,v.2.2.property]
      rw [←Nat.cast_add,Nat.add_sub_of_le (by omega : v.1.val≤n)]; simp⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨i,a,b⟩ ⟨j,c,d⟩ eq; have h := pqInj (congrArg Subtype.val eq)
      have E : i=j := Fin.ext (by
        exact_mod_cast (a.property.symm.trans ((congrArg form h.1).trans c.property)))
      subst j; congr 2 <;> apply Subtype.ext <;> tauto
    · rintro ⟨x,⟨v,rfl⟩,hn⟩; let a := (v 0,v 2); let b := (v 1,v 3)
      have e : pairQ a b=oLin v := congrArg vmap (by funext i; fin_cases i <;> rfl)
      rw [←e,pqNorm] at hn; have sum : form a+form b=(n:ℤ) := by exact_mod_cast hn
      let i : Fin (n+1) := ⟨(form a).toNat,by have := fpos a; have := fpos b; omega⟩
      have eq : form a=(i:ℤ) := (Int.toNat_of_nonneg (fpos a)).symm
      refine ⟨⟨i,⟨a,eq⟩,⟨b,?_⟩⟩,Subtype.ext e⟩; have := fpos b; omega
  rw [←Nat.card_congr (Equiv.ofBijective F bij),Nat.card_sigma]; simp [Nat.card_prod]


private lemma cpow (p e : ℕ) : chi (p^e)=(chi p)^e := by
  induction e with
  | zero => simp only [pow_zero,←charEq,kroneckerSym_one]
  | succ e ih => rw [pow_succ,pow_succ,←charEq,kroneckerSym_mul (-7) (by decide),charEq,charEq,ih]
private lemma localCoeff (p : ℕ) (hp : p.Prime) (e : ℕ) :
    coeff (p^e)=if chi p=0 then 2 else if chi p=1 then 2*(e+1:ℕ) else if Even e then 2 else 0 := by
  rw [coeff,ite_eq_right (pow_ne_zero _ hp.ne_zero),Nat.sum_divisors_prime_pow hp]
  simp only [cpow]; by_cases h : chi p=0
  · simp [h]
  by_cases j : chi p=1
  · simp [j]
  have hi : chi p= -1 := by
    have H : ∀ r : Fin 7, (![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) r=0 ∨
        (![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) r=1 ∨ (![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) r= -1 := by
      decide +kernel
    exact ((H ⟨p%7,Nat.mod_lt _ (by decide)⟩).resolve_left h).resolve_left j
  rw [ite_eq_right h,ite_eq_right j,hi]; induction e with
  | zero => norm_num
  | succ e ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    by_cases he : Even e <;>
      simp_all [Nat.even_add_one,Odd.neg_one_pow,Nat.not_even_iff_odd]

end SevenNormTheta

open SevenNormTheta in
/-- **The norm theta series of the maximal order at discriminant seven.**
Let i and j anticommute and square to −1 and −7 over the rationals. The order generated by i and
half of one plus j is maximal. Its norm in the integral basis is the sum of two copies of the
binary form u²+uv+2v². Its theta coefficient at n, counting actual elements of norm n, is the
sum of b(k)b(n−k) from zero to n. Here b counts the binary representations, with b(0)=1.
At positive m it is twice the sum over the positive divisors of m of the quadratic character
modulo seven: zero on multiples of seven, one on residues 1, 2, 4 and minus one otherwise.
At a prime power pᵉ the binary count is 2(e+1) for split primes, 2 for the ramified prime,
and for inert primes it is 2 at even exponents and zero at odd exponents.

Source: John Voight, *Quaternion Algebras*, [Exercise 17.10, pp. 286–287](https://jvoight.github.io/quat-book.pdf#page=306)
and Definition 40.4.1, p. 743. The divisor formula follows by counting generators of ideals in
the quadratic field of discriminant −7. No analytic transformation law is asserted. -/
public theorem the_norm_theta_series_of_the_maximal_order_at_discriminant_seven :
    let F (a b : ℤ) : ℤ := a^2+a*b+2*b^2
    let χ (n : ℕ) := (![0,1,1,-1,1,-1,-1] : Fin 7 → ℤ) ⟨n%7,Nat.mod_lt _ (by decide)⟩
    let b (m : ℕ) : ℤ := if m=0 then 1 else 2*∑ d ∈ m.divisors,χ d
    let N (x : ℍ[ℚ,(-1:ℚ),(-7:ℚ)]) : ℚ := x.re^2+x.imI^2+7*x.imJ^2+7*x.imK^2
    IsMaximalOrder order ∧
    (∀ a b c d : ℤ, N (⟨a+(c:ℚ)/2,b+(d:ℚ)/2,(c:ℚ)/2,-(d:ℚ)/2⟩)=((F a c+F b d:ℤ):ℚ)) ∧
    (∀ m : ℕ, (Nat.card {w : ℤ × ℤ // F w.1 w.2=(m:ℤ)}:ℤ)=b m) ∧
    (∀ p : ℕ,p.Prime → ∀ e : ℕ,b (p^e)=if χ p=0 then 2 else if χ p=1 then 2*(e+1:ℕ)
      else if Even e then 2 else 0) ∧
    (∀ n : ℕ, (Nat.card {x : ℍ[ℚ,(-1:ℚ),(-7:ℚ)] // x ∈ order ∧ N x=(n:ℚ)}:ℤ)=
      ∑ i : Fin (n+1),b i*b (n-i)) ∧
    (∀ i : Fin 8, (Nat.card {x : ℍ[ℚ,(-1:ℚ),(-7:ℚ)] // x ∈ order ∧ N x=(i.val:ℚ)}:ℤ)=
      ![1,4,12,16,28,24,48,4] i) := by
  have C (n : ℕ) : (Nat.card (shell n):ℤ)=∑ i : Fin (n+1),coeff i*coeff (n-i) := by
    rw [convolution,Nat.cast_sum]; simp only [Nat.cast_mul,binCoeff]
  refine ⟨maximal,?_,binCoeff,localCoeff,C,?_⟩
  · intro a b c d; dsimp; push_cast; ring
  · intro i; exact (C i.val).trans ((by decide +kernel : ∀ i : Fin 8,
    ∑ j : Fin (i.val+1),coeff j*coeff (i.val-j)=![1,4,12,16,28,24,48,4] i) i)

end MetaMathlibExt
