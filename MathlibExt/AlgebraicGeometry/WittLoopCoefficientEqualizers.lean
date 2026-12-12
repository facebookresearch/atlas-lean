/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectFpqcTestCovers
public import MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization

/-!
# Equalizers for ramified Witt coefficients

Witt restriction maps act on each coefficient separately. Thus a ring equalizer gives a Witt
vector equalizer, which remains exact after tensoring with a flat coefficient algebra.
-/

namespace MathlibExt.AlgebraicGeometry.RelativeWittLoopTests

open _root_.CategoryTheory RelativeWittCoefficientDVRModels

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k]

attribute [local instance] wittAlgebra

/-- Flat extension of the Witt coefficients preserves an equalizer of restriction maps on perfect
algebras. The unique amalgamation is taken in the integral tensor rings themselves.

Sources: derived here by coefficientwise descent and exactness of tensoring with a flat module. -/
public theorem integralMap_equalizer (D : Type) [CommRing D] [Algebra (WittVector p k) D]
    [Module.Flat (WittVector p k) D] {R S T : PerfectAlgebra p k} (f : R ⟶ S) (i j : S ⟶ T)
    (hf : Function.Injective f.hom.hom) (h : ∀ x : S.obj,
      i.hom.hom x = j.hom.hom x ↔ ∃ y : R.obj, f.hom.hom y = x) (z : Integral p k D S)
    (hz : integralMap p k D i z = integralMap p k D j z) :
    ∃! y : Integral p k D R, integralMap p k D f y = z := by
  let F := (wittMap p k f).toLinearMap
  let I := (wittMap p k i).toLinearMap
  let J := (wittMap p k j).toLinearMap
  have he : Function.Exact F (I - J) := by
    intro x
    change I x - J x = 0 ↔ ∃ y, F y = x
    rw [sub_eq_zero]
    constructor
    · intro e
      choose a ha using fun n ↦ (h (x.coeff n)).mp
        (congrArg (fun w : WittVector p T.obj ↦ w.coeff n) e)
      exact ⟨WittVector.mk p a, WittVector.ext ha⟩
    · rintro ⟨y, rfl⟩
      exact WittVector.ext fun n ↦ (h _).mpr ⟨y.coeff n, rfl⟩
  have hi : Function.Injective F := WittVector.map_injective _ hf
  have heD := Module.Flat.rTensor_exact D he
  obtain ⟨y, hy⟩ := (heD z).mp (by
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact hz)
  exact ⟨y, hy, fun y' h' ↦ Module.Flat.rTensor_preserves_injective_linearMap F hi
    (show F.rTensor D y' = F.rTensor D y from h'.trans hy.symm)⟩

section Localization

open scoped TensorProduct

variable (B : Type) [CommRing B] [Algebra (WittVector p k) B] (pi : B)

private noncomputable def localizedEquiv (R : PerfectAlgebra p k) :
    Integral p k (Localization.Away pi) R ≃+* Rational p k B pi R :=
  (IsLocalization.Away.tensorProductEquivTMulRight (WittVector p k) (WittVector p R.obj) pi
    (Localization.Away pi)).toRingEquiv

private theorem localizedEquiv_tmul (R : PerfectAlgebra p k) (w : WittVector p R.obj) (b : B) :
    localizedEquiv B pi R (w ⊗ₜ[WittVector p k] algebraMap B (Localization.Away pi) b) =
      algebraMap _ (Rational p k B pi R) (w ⊗ₜ[WittVector p k] b) :=
  IsLocalization.Away.tensorProductEquivTMulRight_tmul (R := WittVector p k)
    (S := WittVector p R.obj) (A := B) (g := pi) (B := Localization.Away pi) (x := w) (a := b)

private theorem localizedEquiv_natural {R S : PerfectAlgebra p k} (f : R ⟶ S)
    (x : Integral p k (Localization.Away pi) R) :
    rationalMap p k B pi f (localizedEquiv B pi R x) =
      localizedEquiv B pi S (integralMap p k (Localization.Away pi) f x) := by
  let l := (rationalMap p k B pi f).comp (localizedEquiv B pi R).toRingHom
  let r := (localizedEquiv B pi S).toRingHom.comp (integralMap p k (Localization.Away pi) f)
  have base (w : WittVector p R.obj) (b : B) :
      l (w ⊗ₜ[WittVector p k] algebraMap B (Localization.Away pi) b) =
        r (w ⊗ₜ[WittVector p k] algebraMap B (Localization.Away pi) b) := by
    change rationalMap p k B pi f (localizedEquiv B pi R
        (w ⊗ₜ[WittVector p k] algebraMap B (Localization.Away pi) b)) =
      localizedEquiv B pi S (wittMap p k f w ⊗ₜ[WittVector p k] algebraMap B _ b)
    rw [localizedEquiv_tmul, rationalMap_unit, localizedEquiv_tmul]
    rfl
  suffices l = r from RingHom.congr_fun this x
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro w
    change l (w ⊗ₜ[WittVector p k] (1 : Localization.Away pi)) = r (w ⊗ₜ[WittVector p k] 1)
    simpa only [map_one] using base w 1
  · apply IsLocalization.ringHom_ext (Submonoid.powers pi)
    apply RingHom.ext
    exact fun b ↦ base 1 b

/-- Localization at the coefficient uniformizer preserves the same restriction equalizers as the
integral Witt tensor rings: one can localize the flat coefficient algebra before tensoring.

Sources: derived here using base change for principal localization and flatness of localization. -/
public theorem rationalMap_equalizer [Module.Flat (WittVector p k) B]
    {R S T : PerfectAlgebra p k} (f : R ⟶ S) (i j : S ⟶ T)
    (hf : Function.Injective f.hom.hom) (h : ∀ x : S.obj,
      i.hom.hom x = j.hom.hom x ↔ ∃ y : R.obj, f.hom.hom y = x) (z : Rational p k B pi S)
    (hz : rationalMap p k B pi i z = rationalMap p k B pi j z) :
    ∃! y : Rational p k B pi R, rationalMap p k B pi f y = z := by
  obtain ⟨s, rfl⟩ := (localizedEquiv B pi S).surjective z
  rw [localizedEquiv_natural, localizedEquiv_natural] at hz
  obtain ⟨r, hr, hu⟩ := integralMap_equalizer (Localization.Away pi) f i j hf h s
    ((localizedEquiv B pi T).injective hz)
  refine ⟨localizedEquiv B pi R r, ?_, ?_⟩
  · exact (localizedEquiv_natural B pi f r).trans (congrArg _ hr)
  · intro w hw
    obtain ⟨v, rfl⟩ := (localizedEquiv B pi R).surjective w
    rw [localizedEquiv_natural] at hw
    exact congrArg _ (hu v ((localizedEquiv B pi S).injective hw))

end Localization

/-- The ramified integral Witt coefficient rings commute with finite products of test algebras,
including the empty product. The comparison is the family of the native restriction maps.

Sources: derived here from the coefficient description of Witt vectors and the distributivity of
tensor products over finite products. -/
public theorem integralMap_product (D : Type) [CommRing D] [Algebra (WittVector p k) D]
    {I : Type} [Finite I] (S : I → PerfectAlgebra p k) :
    Function.Bijective (fun x : Integral p k D (productTest S) ↦
      fun i ↦ integralMap p k D (factorMap S i) x) := by
  classical
  let _ := Fintype.ofFinite I
  let _ : Algebra (WittVector p k) (WittVector p (productTest S).obj) :=
    wittAlgebra p k (productTest S)
  let W := WittVector p k
  let w := AlgHom.pi (fun i ↦ wittMap p k (factorMap S i))
  have hw : Function.Bijective w := by
    refine ⟨fun a b e ↦ WittVector.ext fun n ↦ funext fun i ↦ ?_, fun a ↦ ?_⟩
    · exact congrArg (fun t : WittVector p (S i).obj ↦ t.coeff n) (congrFun e i)
    · exact ⟨WittVector.mk p fun n i ↦ (a i).coeff n, funext fun i ↦ WittVector.ext fun _ ↦ rfl⟩
  let e₀ := AlgEquiv.ofBijective w hw
  let e : Integral p k D (productTest S) ≃ₐ[W] ((i : I) → Integral p k D (S i)) :=
    (Algebra.TensorProduct.comm W _ D).trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[W] D) e₀).trans <|
      (Algebra.TensorProduct.piRight W W D (fun i ↦ WittVector p (S i).obj)).trans <|
      AlgEquiv.piCongrRight fun i ↦ Algebra.TensorProduct.comm W D (WittVector p (S i).obj)
  suffices (fun x : Integral p k D (productTest S) ↦
    fun i ↦ integralMap p k D (factorMap S i) x) = e from this ▸ e.bijective
  funext x i
  induction x using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
      (congrFun (map_add e x y) i).symm)

/-- The localized Witt coefficient rings commute with finite products of test algebras.

Sources: derived here by localizing the coefficient algebra in the integral product calculation. -/
public theorem rationalMap_product (B : Type) [CommRing B] [Algebra (WittVector p k) B] (pi : B)
    {I : Type} [Finite I] (S : I → PerfectAlgebra p k) :
    Function.Bijective (fun x : Rational p k B pi (productTest S) ↦
      fun i ↦ rationalMap p k B pi (factorMap S i) x) := by
  let e (R : PerfectAlgebra p k) := localizedEquiv B pi R
  let e' := Equiv.piCongrRight fun i ↦ (e (S i)).toEquiv
  let E := ((e (productTest S)).symm.toEquiv.trans <|
    (Equiv.ofBijective _ (integralMap_product (Localization.Away pi) S)).trans e')
  suffices (fun x : Rational p k B pi (productTest S) ↦
      fun i ↦ rationalMap p k B pi (factorMap S i) x) = E from this ▸ E.bijective
  funext x i
  obtain ⟨y, rfl⟩ := (e (productTest S)).surjective x
  change rationalMap p k B pi (factorMap S i) (e _ y) =
    e _ (integralMap p k (Localization.Away pi) (factorMap S i) ((e _).symm (e _ y)))
  rw [RingEquiv.symm_apply_apply]
  exact localizedEquiv_natural B pi (factorMap S i) y

end MathlibExt.AlgebraicGeometry.RelativeWittLoopTests

namespace MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels

/-- The totally ramified coefficient ring is flat over the Witt vectors of the residue field.
Indeed, its scalar map is injective because a power of the nonzero uniformizer generates $(p)$.

Sources: derived here from the valuation-ring structure of Witt vectors and torsion-free flatness
for modules over a discrete valuation ring. -/
public theorem CoefficientData.flat {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {B : Type} [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] {pi : B}
    (C : CoefficientData p k B pi) : Module.Flat (WittVector p k) B := by
  have : PerfectRing k p := ⟨C.perfect⟩
  have hp : (p : B) ≠ 0 := by
    intro h
    have e := C.ramification_ideal
    rw [h, Ideal.span_singleton_zero, Ideal.span_singleton_pow] at e
    exact pow_ne_zero _ C.uniformizer_nonzero (Ideal.span_singleton_eq_bot.mp e.symm)
  have : Module.IsTorsionFree (WittVector p k) B := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot,
      RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    by_contra hn
    obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x hn
    rw [map_mul, map_pow, map_natCast] at hx
    exact mul_ne_zero (pow_ne_zero _ hp) (u.isUnit.map (algebraMap (WittVector p k) B)).ne_zero hx
  infer_instance

end MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
