/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CuspidalCubicAdditiveGroup
public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint
import all MathlibExt.AlgebraicGeometry.EllipticCurve.NodalTorsion
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ThreeFibers525
open WeierstrassCurve WeierstrassCurve.Affine NodalTorsion
/-- The integral model y²+xy=x³−18x+27. -/
@[expose] public def E : WeierstrassCurve ℤ := ⟨1,0,0,-18,27⟩
/-- The model after extension to a coefficient ring. -/
@[expose] public def W (K : Type*) [CommRing K] : WeierstrassCurve K := ⟨1,0,0,-18,27⟩
private def tangent {K : Type*} [Field K] (x m : K) := m^2+m-3*x
private structure Center {K : Type*} [Field K] (x y : K) : Prop where
  e : y^2+x*y=x^3-18*x+27
  dx : y=3*x^2-18
  dy : 2*y+x=0
private lemma plane {K : Type*} [Field K] {x y : K} (c : Center x y) (X Y : K) :
    (W K).toAffine.Equation (x+X) (y+Y) ↔ Y^2+X*Y-3*x*X^2=X^3 := by
  rw [equation_iff]; change _+1*(x+X)*(y+Y)+0*(y+Y)=_+0*(x+X)^2+(-18)*(x+X)+27 ↔ _
  constructor <;> intro h
  · linear_combination h-c.e-X*c.dx-Y*c.dy
  · linear_combination h+c.e+X*c.dx+Y*c.dy
private lemma pointOn {K : Type*} [Field K] {x y : K} (c : Center x y) (m : K)
    (hm : tangent x m ≠ 0) : let X := tangent x m
    (W K).toAffine.Nonsingular (x + X) (y + m * X) := by
  let u := tangent x m
  rw [nonsingular_iff']; constructor
  · apply (plane c u (m*u)).mpr; dsimp [u,tangent]; ring
  · by_contra! z; obtain ⟨dx,dy⟩ := z
    change 1*(y+m*u)-(3*(x+u)^2+2*0*(x+u)+(-18))=0 at dx
    change 2*(y+m*u)+1*(x+u)+0=0 at dy
    apply hm; apply mul_left_cancel₀ hm; change u*u=u*0
    have val : u=m^2+m-3*x := rfl
    linear_combination -dx-m*dy+c.dx+m*c.dy-2*u*val
private def slopePoint {K : Type*} [Field K] {x y : K} (c : Center x y) :
    Option {m : K // tangent x m≠0} → (W K).toAffine.Point
  | none => .zero
  | some ⟨m,h⟩ => .some _ _ (pointOn c m h)
private lemma slopeEquiv {K : Type*} [Field K] {x y : K} (c : Center x y) :
    Function.Bijective (slopePoint c) := by
  constructor
  · rintro (_|⟨a,ha⟩) (_|⟨b,hb⟩) e
    · rfl
    · exact False.elim (Point.some_ne_zero _ e.symm)
    · exact False.elim (Point.some_ne_zero _ e)
    · obtain ⟨hx,hy⟩ := Point.some.inj e
      change x+tangent x a=x+tangent x b at hx
      change y+a*tangent x a=y+b*tangent x b at hy
      have d := add_left_cancel hx; rw [←d] at hy
      exact congrArg some (Subtype.ext (mul_right_cancel₀ ha (add_left_cancel hy)))
  · rintro (_|⟨a,b,h⟩)
    · exact ⟨none,rfl⟩
    · have e := (plane c (a-x) (b-y)).mp (by simpa using h.1)
      have nz : a-x≠0 := by
        intro z; rw [z] at e; have by0 : b-y=0 := by simpa using e
        have ax := sub_eq_zero.mp z; have byy := sub_eq_zero.mp by0; subst a; subst b
        have s := ((nonsingular_iff' ..).mp h).2
        change 1*y-(3*x^2+2*0*x+(-18))≠0 ∨ 2*y+1*x+0≠0 at s
        rcases s with s|s <;> apply s <;> first | linear_combination c.dx | linear_combination c.dy
      let m := (b-y)/(a-x)
      have mul : m*(a-x)=b-y := div_mul_cancel₀ _ nz
      have sh : tangent x m=a-x := by
        apply mul_left_cancel₀ (pow_ne_zero 2 nz); unfold tangent
        linear_combination e+(m*(a-x)+(b-y)+(a-x))*mul
      refine ⟨some ⟨m,sh ▸ nz⟩,?_⟩; apply (Point.some.injEq ..).mpr
      exact ⟨by rw [sh]; ring,by rw [sh,mul]; ring⟩
private noncomputable def torusHom {K : Type*} [Field K] [DecidableEq K] {x y α : K}
    (c : Center x y) (root : tangent x α = 0) : (W K).toAffine.Point →+ Additive Kˣ := by
  have fr : NodalFrame (W K) x y α := ⟨by simp only [W]; linear_combination c.e,
    by simp only [W]; linear_combination c.dx,
      by simp only [W]; linear_combination c.dy,by simpa [W,tangent] using root⟩
  have nz (P : (W K).toAffine.Point) : tc (W K) x y α P≠0 := by
    cases P with
    | zero => exact one_ne_zero
    | some X Y h => exact div_ne_zero (factors_ne_zero fr h).1 (factors_ne_zero fr h).2
  exact { toFun := fun P => Additive.ofMul (Units.mk0 _ (nz P))
          map_zero' := by apply Units.ext; exact tc_zero (W:=W K) (x₀:=x) (y₀:=y) (α:=α)
          map_add' := fun P Q => by apply Units.ext; exact tc_add fr P Q }
private lemma homEq {K : Type*} [Field K] [DecidableEq K] {x y α : K} (c : Center x y)
    (root : tangent x α = 0) (X Y : K) (h : (W K).toAffine.Nonsingular X Y) :
    ((torusHom c root (.some X Y h)).toMul:K)=
      (Y-y-α*(X-x))/(Y-y-(-1-α)*(X-x)) := rfl
private lemma split {K : Type*} [Field K] [DecidableEq K] {x y α : K} (c : Center x y)
    (root : tangent x α = 0) (dis : α ≠ -1 - α) : Function.Bijective (torusHom c root) := by
  let β := -1-α; let f := torusHom c root; have neq : α≠β := dis
  constructor
  · apply (AddMonoidHom.ker_eq_bot_iff f).mp; apply eq_bot_iff.mpr; intro P h
    have fr : NodalFrame (W K) x y α := ⟨by simp only [W]; linear_combination c.e,
      by simp only [W]; linear_combination c.dx,
      by simp only [W]; linear_combination c.dy,by simpa [W,tangent] using root⟩
    apply eq_zero_of_tc_eq_one fr dis P; exact congrArg (fun v : Additive Kˣ => (v.toMul:K)) h
  · intro u; let v : K := u.toMul; by_cases h : v=1
    · exact ⟨0,by rw [map_zero]; apply Units.ext; exact h.symm⟩
    · let m := (α-v*β)/(1-v); have d : 1-v≠0 := sub_ne_zero.mpr (Ne.symm h)
      have eq := div_mul_cancel₀ (α-v*β) d; change m*(1-v)=α-v*β at eq
      have nb : m≠β := by intro z; rw [z] at eq; apply neq; linear_combination -eq
      have na : m≠α := by
        intro z; rw [z] at eq; have e : v*(α-β)=0 := by linear_combination -eq
        exact sub_ne_zero.mpr neq ((mul_eq_zero.mp e).resolve_left u.toMul.ne_zero)
      have nm : tangent x m≠0 := by
        have e : tangent x m=(m-α)*(m-β) := by
          unfold tangent at root ⊢; dsimp [β]; linear_combination root
        rw [e]; exact mul_ne_zero (sub_ne_zero.mpr na) (sub_ne_zero.mpr nb)
      refine ⟨slopePoint c (some ⟨m,nm⟩),?_⟩; apply Units.ext
      change (y+m*tangent x m-y-α*(x+tangent x m-x))/(y+m*tangent x m-y-β*(x+tangent x m-x))=v
      have den : y+m*tangent x m-y-β*(x+tangent x m-x)=(m-β)*tangent x m := by ring
      rw [den,div_eq_iff (mul_ne_zero (sub_ne_zero.mpr nb) nm)]; linear_combination tangent x m*eq
private lemma c3 (K : Type*) [Field K] [CharP K 3] : Center (0:K) 0 := by
  have p : (3:K)=0 := CharP.cast_eq_zero K 3
  exact ⟨by linear_combination -9*p,by linear_combination 6*p,by ring⟩
private lemma c7 (K : Type*) [Field K] [CharP K 7] : Center (5:K) 1 := by
  have p : (7:K)=0 := CharP.cast_eq_zero K 7
  constructor <;> first | linear_combination -26*p | linear_combination -8*p | linear_combination p
private lemma oddity {K : Type*} [Field K] [Fintype K] [CharP K 7] {r : ℕ}
  (q : Fintype.card K = 7 ^ r) :
    IsSquare (5:K) ↔ Even r := by
  have seven : (7:K)=0 := CharP.cast_eq_zero K 7
  have five : (5:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination 3*h-2*seven)
  have e : (5:K)^3= -1 := by linear_combination 18*seven
  rw [FiniteField.isSquare_iff (by rw [ringChar.eq K 7]; decide) five,q]
  have power (n : ℕ) : (5:K)^(7^n/2)=(-1)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have mod2 : 7^n%2=1 := by rw [Nat.pow_mod]; simp
      have calcN : 7^(n+1)/2=7^n/2+3*7^n := by rw [pow_succ]; omega
      rw [calcN,pow_add,pow_mul,e,ih,pow_succ]
      have neg : (-1:K)^(7^n)= -1 := (Nat.odd_iff.mpr mod2).neg_one_pow; rw [neg]
  rw [power]; rcases Nat.even_or_odd r with h|h
  · simp [h,h.neg_one_pow]
  · have ne : (-1:K)≠1 := by intro h; apply five; linear_combination seven+h
    simp [h.neg_one_pow,ne,Nat.not_even_iff_odd.mpr h]

private def changeW {K : Type*} [Field K] [DecidableEq K] {A B : WeierstrassCurve K} (e : A = B) :
    A.toAffine.Point ≃+ B.toAffine.Point := e ▸ AddEquiv.refl _
private lemma changeSome {K : Type*} [Field K] [DecidableEq K] {A B : WeierstrassCurve K}
  (e : A = B)
    {x y : K} (h : A.toAffine.Nonsingular x y) : changeW e (.some _ _ h)=.some _ _ (e ▸ h) :=
      by subst B; rfl
private lemma weq (K : Type*) [Field K] : E⁄K=W K := by ext <;> simp [E,W]
private noncomputable def extend {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (φ : K →+* L) : (W K).toAffine.Point →+ (W L).toAffine.Point :=
  (changeW (weq L)).toAddMonoidHom.comp ((Point.map (W':=E) φ.toIntAlgHom).comp (changeW
    (weq K).symm).toAddMonoidHom)
private lemma extendInj {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
  (φ : K →+* L) :
    Function.Injective (extend φ) := (changeW (weq L)).injective.comp
      ((Point.map_injective φ.toIntAlgHom).comp (changeW (weq K).symm).injective)
private lemma extendSome {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
  (φ : K →+* L)
    (x y : K) (h : (W K).toAffine.Nonsingular x y) : ∃ h',
      extend φ (.some x y h)=.some (φ x) (φ y) h' := by
  simp only [extend,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,changeSome,Point.map_some]
  generalize_proofs hh; exact ⟨hh,rfl⟩
private lemma root7 {K : Type*} [Field K] [CharP K 7] {s : K} (hs : s ^ 2 = 5) :
    tangent (5:K) ((s-1)/2)=0 ∧ (s-1)/2≠ -1-(s-1)/2 := by
  have p : (7:K)=0 := CharP.cast_eq_zero K 7
  have two : (2:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination p-3*h)
  have five : (5:K)≠0 := fun h => one_ne_zero (α:=K) (by linear_combination 3*h-2*p)
  have sn : s≠0 := by rintro rfl; exact five (by linear_combination -hs)
  constructor
  · unfold tangent; field_simp; linear_combination hs-8*p
  · intro e; apply sn; field_simp at e; apply mul_left_cancel₀ two; linear_combination e
private lemma countSplit {K : Type*} [Field K] [Fintype K] {x y α : K}
  (c : Center x y)
    (h : tangent x α = 0) (d : α ≠ -1 - α) : Nat.card
      (W K).toAffine.Point = Fintype.card K - 1 := by
  classical
  rw [Nat.card_congr (AddEquiv.ofBijective (torusHom c h) (split c h d)).toEquiv]
  change Nat.card Kˣ=_; rw [Nat.card_eq_fintype_card,Fintype.card_units]
private lemma nonSplit {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 7]
    (non : ¬IsSquare (5:K)) : Nat.card (W K).toAffine.Point=Fintype.card K+1 ∧
    ∃ (s : AlgebraicClosure K) (_ : s^2=5) (e : (W K).toAffine.Point ≃+
      Additive (rootsOfUnity (Fintype.card K+1) (AlgebraicClosure K))),
      ∀ X Y : K,∀ h : (W K).toAffine.Nonsingular X Y,
      let f := algebraMap K (AlgebraicClosure K); let m := (s-1)/2
      (((e (.some X Y h)).toMul.val):(AlgebraicClosure K))=
        (f Y-1-m*(f X-5))/(f Y-1-(-1-m)*(f X-5)) := by
  classical
  have p : (7:K)=0 := CharP.cast_eq_zero K 7
  have notRoot (m : K) : tangent (5:K) m≠0 := by
    intro h; apply non; refine ⟨2*m+1,?_⟩; unfold tangent at h; linear_combination -4*h-8*p
  have eq := Nat.card_congr (Equiv.ofBijective _ (slopeEquiv (c7 K)))
  rw [Nat.card_eq_fintype_card (α:=Option _),Fintype.card_option,Fintype.card_subtype] at eq
  have hc : Nat.card (W K).toAffine.Point=Fintype.card K+1 := by simpa [notRoot] using eq.symm
  refine ⟨hc,?_⟩; let L := AlgebraicClosure K; let f := algebraMap K L
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:L) (by decide : 0<2)
  let α := (s-1)/2; have r := root7 hs; let t := torusHom (c7 L) r.1; let j := t.comp (extend f)
  have fi : Function.Injective j := (split (c7 L) r.1 r.2).1.comp (extendInj f)
  let n := Fintype.card K+1
  have k (P : (W K).toAffine.Point) : (j P).toMul∈rootsOfUnity n L := by
    rw [mem_rootsOfUnity]; change n • j P=0; rw [←map_nsmul]
    have o := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard P); rw [hc] at o
    rw [o,map_zero]
  let emb : (W K).toAffine.Point →+ Additive (rootsOfUnity n L) :=
    { toFun := fun P => Additive.ofMul ⟨_,k P⟩
      map_zero' := Subtype.ext j.map_zero
      map_add' := fun P Q => Subtype.ext (j.map_add P Q) }
  have inj : Function.Injective emb := fun P Q h => fi (congrArg (fun v : Additive
    (rootsOfUnity n L) => Additive.ofMul v.toMul.val) h)
  let ng : NeZero n := ⟨by dsimp [n]; omega⟩
  have tgt : Nat.card (Additive (rootsOfUnity n L))=n := le_antisymm (card_rootsOfUnity L n)
    (by change Fintype.card K+1≤_; rw [←hc]; exact Nat.card_le_card_of_injective emb inj)
  let e := AddEquiv.ofBijective emb ((Nat.bijective_iff_injective_and_card (f:=emb)).mpr ⟨inj,
    hc.trans tgt.symm⟩)
  refine ⟨s,hs,e,?_⟩; intro X Y h; obtain ⟨h',he⟩ := extendSome f X Y h
  change ((t (extend f (.some X Y h))).toMul:L)=_; rw [he]; exact homEq (c7 L) r.1 _ _ h'
private def C (K : Type*) [Field K] : VariableChange K := ⟨1,2,2,4⟩
private abbrev cuspW (K : Type*) [Field K] : WeierstrassCurve K := ⟨0,0,0,0,0⟩
private lemma shift (K : Type*) [Field K] [CharP K 5] : C K • W K=cuspW K := by
  have p : (5:K)=0 := CharP.cast_eq_zero K 5; ext <;>
    dsimp [C,W,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
      variableChange_a₆] <;> simp only [inv_one,Units.val_one,one_pow,one_mul] <;>
    first | linear_combination p | linear_combination -2*p | linear_combination 2*p |
      linear_combination -6*p | linear_combination -3*p | linear_combination 5*p |
      linear_combination 0*p | linear_combination -4*p | linear_combination -5*p
private lemma cusp (K : Type*) [Field K] [DecidableEq K] [CharP K 5] :
    ∃ e : (W K).toAffine.Point ≃+ K,∀ X Y : K,∀ h : (W K).toAffine.Nonsingular X Y,
      e (.some X Y h)=(X-2)/(Y-4-2*(X-2)) := by
  let f := (Point.variableChangeAddEquiv (C K) (W K)).symm
  let e := (f.trans (changeW (shift K))).trans cuspidalCubicAddEquiv
  refine ⟨e,?_⟩; intro X Y h
  have eq := Point.variableChangeAddEquiv_symm_some (C:=C K) (W:=W K) h
  change cuspidalCubicAddEquiv (changeW _ (f (.some X Y h)))=_
  dsimp [f]; rw [eq,changeSome,cuspidalCubicAddEquiv_some]
  simp [VariableChange.mapAffineCoordinates,C,VariableChange.inv_def]; congr 1 <;> ring

private lemma minimal (A : WeierstrassCurve ℤ) (C : VariableChange ℚ)
    (h : C • E.map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ)) : ∃ k : ℤ,
      0 < k ∧ A.Δ = k * E.Δ := by
  let t : ℚ := (C.u⁻¹ : ℚˣ); have e : (A.Δ:ℚ)=t^12*(23625:ℚ) := by
    have m := (congrArg WeierstrassCurve.Δ h).symm
    simpa only [variableChange_Δ,map_Δ,Int.coe_castRingHom,show E.Δ=23625 by decide +kernel,
      Int.cast_ofNat,t] using m
  let z := t^12; have rat : (z.num:ℚ)=z*z.den := by rw [Rat.mul_den_eq_num]
  have integer : z.num*23625=A.Δ*(z.den:ℤ) := by
    exact_mod_cast (show (z.num:ℚ)*23625=A.Δ*z.den by rw [rat,e]; ring)
  have d : z.den∣23625 := z.reduced.symm.dvd_of_dvd_mul_left (by
    have eq := congrArg Int.natAbs integer; rw [Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast] at eq
    exact ⟨A.Δ.natAbs,eq.trans (Nat.mul_comm ..)⟩)
  change (t^12).den∣23625 at d; rw [Rat.den_pow] at d
  have lim := Nat.le_of_dvd (by decide : 0<23625) d
  have b : t.den<3 := by by_contra! big; have := Nat.pow_le_pow_left big 12; omega
  have p := t.den_pos; have one : t.den=1 := by
    interval_cases v : t.den <;> first | rfl | omega
  have k : ((t.num^12:ℤ):ℚ)=t^12 := by rw [Int.cast_pow,(Rat.den_eq_one_iff _).mp one]
  have tn : t≠0 := Units.ne_zero C.u⁻¹
  refine ⟨t.num^12,?_,?_⟩
  · exact_mod_cast (show (0:ℚ)<((t.num^12:ℤ):ℚ) by rw [k]; positivity)
  · exact_mod_cast (show (A.Δ:ℚ)=((t.num^12:ℤ):ℚ)*(E.Δ:ℚ) by rw [k,e]; rfl)
/-- Primes, centers of the singular fibers, and their minimal discriminant exponents. -/
@[expose] public def bad : Fin 3 → ℕ × ℕ × ℕ × ℕ := ![(3,0,0,3),(5,2,4,3),(7,5,1,1)]
private def singular (i : Fin 3) := let p := (bad i).1
  ∀ x y : ZMod p, y^2+x*y=x^3-18*x+27 ∧ y=3*x^2-18 ∧ 2*y+x=0 ↔ x=(bad i).2.1 ∧ y=(bad i).2.2.1
private instance decSing (i : Fin 3) : Decidable (singular i) := by
  unfold singular; dsimp only; let ne : NeZero (bad i).1 := ⟨(by decide : ∀ j : Fin 3,
    (bad j).1≠0) i⟩; infer_instance
private lemma singularAll : ∀ i,singular i := by decide +kernel
/-- The local outputs are either multiplicative with a specified index, or of type III. -/
public inductive FiberType where
  | multiplicative (n : ℕ)
  | three
  deriving DecidableEq
@[expose] public local instance nzBad (i : Fin 3) : NeZero (bad i).1 :=
  ⟨(by decide : ∀ j : Fin 3,(bad j).1≠0) i⟩
private lemma localOutputs (symbol : Fin 3 → FiberType) (tam cond : Fin 3 → ℕ)
    (mult : ∀ i, (¬((bad i).1 : ℤ) ∣ E.c₄) → symbol i = .multiplicative (bad i).2.2.2 ∧
      tam i = (if ∃ m : ZMod (bad i).1, m ^ 2 + m = 3 * (bad i).2.1 then
        (bad i).2.2.2 else Nat.gcd 2 (bad i).2.2.2) ∧ cond i = 1)
    (additive : ∀ i, 5 ≤ (bad i).1 → (bad i).2.2.2 = 3 →
      ((bad i).1 : ℤ) ∣ E.c₄ → symbol i = .three ∧ tam i = 2 ∧ cond i = 2) :
    (∀ i,symbol i=(![.multiplicative 3,.three,.multiplicative 1] : Fin 3 → FiberType) i) ∧
    (∀ i,tam i=(![3,2,1] : Fin 3 → ℕ) i) ∧ (∏ i,tam i)=6 ∧ (∏ i,(bad i).1^(cond i))=525 := by
  obtain ⟨s0,t0,c0⟩ := mult 0 (by decide +kernel)
  obtain ⟨s1,t1,c1⟩ := additive 1 (by decide) rfl (by decide +kernel)
  obtain ⟨s2,t2,c2⟩ := mult 2 (by decide +kernel)
  change tam 0=3 at t0; change tam 2=1 at t2
  exact ⟨by intro i; fin_cases i <;> assumption,by intro i; fin_cases i <;> assumption,
    by rw [Fin.prod_univ_three,t0,t1,t2]; decide,by rw [Fin.prod_univ_three,c0,c1,c2]; decide⟩
end ThreeFibers525
open ThreeFibers525 WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] nzBad

/-- **Three reduction types and the local groups of a conductor-525 curve.**
On y²+xy=x³−18x+27 the invariants are c₄=865, c₆=−24625, Δ=3³·5³·7. The equation is
minimal and has good reduction away from 3,5,7. Direct calculation gives the three singular
points (0,0), (2,4), (5,1), respectively. A tangent slope m at (x₀,y₀) satisfies
m²+m−3x₀=0. At 3 the slopes are 0,−1; at 5 the double slope is 2; at 7 the slopes are
(−1±√5)/2 and become rational over extensions of even degree.
At a node the multiplicative coordinate is (y−y₀−α(x−x₀))/(y−y₀−β(x−x₀)) for its two slopes
α,β. At the cusp the additive coordinate is (x−2)/(y−4−2(x−2)). Thus over the extensions of
degree r the smooth point groups have orders 3ʳ−1, 5ʳ and 7ʳ−(−1)ʳ. The last group is
multiplicative for even r; for odd r it consists of the units of norm one in the quadratic
extension, that is, the (7ʳ+1)-st roots of unity. The calculation uses the tangent-coordinate
group law for a node and the additive group law on the cuspidal cubic.
Use the multiplicative and type-III cases of Tate’s algorithm: multiplicative reduction of
exponent n gives Iₙ and conductor exponent one, with component order n in the split case and
gcd(2,n) otherwise; additive reduction with discriminant exponent three at p≥5 gives III,
component order two and conductor exponent two. The symbols are I₃, III, I₁; the Tamagawa
numbers are 3,2,1, their product is 6, and the conductor is 3·5²·7=525.

Source: I. Connell, *Elliptic Curve Handbook*, February 1999,
[§§1.8–1.8.1, Proposition 1.8.1, Corollary 1.8.2 and its example, pp. 153–157](https://www.math.rug.nl/~top/ian.pdf#page=59).
The local component numbers and the conductor are deduced here. -/
public theorem three_reduction_types_and_the_local_groups_of_a_conductor_525_curve :
    E.c₄=865 ∧ E.c₆= -24625 ∧ E.Δ=3^3*5^3*7 ∧
    (∀ A : WeierstrassCurve ℤ,∀ C : VariableChange ℚ,
      C • E.map (Int.castRingHom ℚ)=A.map (Int.castRingHom ℚ) →
      ∃ k : ℤ,0<k ∧ A.Δ=k*E.Δ) ∧
    (∀ i : Fin 3,let p := (bad i).1;∀ x y : ZMod p,y^2+x*y=x^3-18*x+27 ∧ y=3*x^2-18 ∧ 2*y+x=0 ↔
      x=(bad i).2.1 ∧ y=(bad i).2.2.1) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] [Fintype K] [CharP K 3],
      ∃ e : (W K).toAffine.Point ≃+ Additive Kˣ,Nat.card (W K).toAffine.Point=Fintype.card K-1 ∧
      ∀ x y : K,∀ h : (W K).toAffine.Nonsingular x y,((e (.some x y h)).toMul:K)=y/(y+x)) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] [Fintype K] [CharP K 5],
      ∃ e : (W K).toAffine.Point ≃+ K,Nat.card (W K).toAffine.Point=Fintype.card K ∧
      ∀ x y : K,∀ h : (W K).toAffine.Nonsingular x y,e (.some x y h)=(x-2)/(y-4-2*(x-2))) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] [Fintype K] [CharP K 7] (r : ℕ), Fintype.card K=7^r →
      (if Even r then Nat.card (W K).toAffine.Point=7^r-1 ∧ Nonempty
        ((W K).toAffine.Point ≃+ Additive Kˣ)
       else Nat.card (W K).toAffine.Point=7^r+1 ∧ ∃ s : AlgebraicClosure K,s^2=5 ∧
         ∃ e : (W K).toAffine.Point ≃+ Additive (rootsOfUnity (7^r+1) (AlgebraicClosure K)),
          ∀ X Y : K,∀ h : (W K).toAffine.Nonsingular X Y,
            let f := algebraMap K (AlgebraicClosure K); let m := (s-1)/2
          (((e (.some X Y h)).toMul.val):(AlgebraicClosure K))=(f Y-1-m*(f X-5))/(f
            Y-1-(-1-m)*(f X-5)))) ∧
    (∀ (symbol : Fin 3 → FiberType) (tam cond : Fin 3 → ℕ),
      (∀ i,(¬((bad i).1:ℤ)∣E.c₄) → symbol i=.multiplicative (bad i).2.2.2 ∧
        tam i=(if ∃ m : ZMod (bad i).1,m^2+m=3*(bad i).2.1 then (bad i).2.2.2 else Nat.gcd 2
          (bad i).2.2.2) ∧ cond i=1) →
      (∀ i,5 ≤ (bad i).1 → (bad i).2.2.2=3 → ((bad i).1:ℤ)∣E.c₄ → symbol i=.three ∧ tam i=2 ∧
        cond i=2) →
      (∀ i,symbol i=(![.multiplicative 3,.three,.multiplicative 1] : Fin 3 → FiberType) i) ∧
      (∀ i,tam i=(![3,2,1] : Fin 3 → ℕ) i) ∧ (∏ i,tam i)=6 ∧ (∏ i,(bad i).1^(cond i))=525) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,minimal,singularAll,?_,?_,?_,
    localOutputs⟩
  · intro K _ _ _ _; have c := c3 K; have h : tangent (0:K) 0=0 := by simp [tangent]
    have d : (0:K)≠ -1-0 := by simp
    refine ⟨AddEquiv.ofBijective _ (split c h d),countSplit c h d,?_⟩; intro X Y H
    simpa using homEq c h X Y H
  · intro K _ _ _ _; obtain ⟨e,eq⟩ := cusp K
    exact ⟨e,(Nat.card_congr e.toEquiv).trans Nat.card_eq_fintype_card,eq⟩
  · intro K _ _ _ _ r q; split_ifs with e
    · obtain ⟨s,hs⟩ := (oddity q).mpr e; have ss : s^2=5 := by rw [hs,pow_two]
      have a := root7 ss; exact ⟨(countSplit (c7 K) a.1 a.2).trans (congrArg (·-1) q),
        ⟨AddEquiv.ofBijective _ (split (c7 K) a.1 a.2)⟩⟩
    · obtain ⟨count,s,hs,iso,extra⟩ := nonSplit ((oddity q).not.mpr e); rw [←q]
      exact ⟨count,s,hs,iso,extra⟩

end MetaMathlibExt
