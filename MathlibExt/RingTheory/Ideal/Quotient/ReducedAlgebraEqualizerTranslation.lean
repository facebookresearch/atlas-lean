/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.RingTheory.Polynomial.Nilpotent
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraEqualizer

/-!
# Reduction need not preserve the equalizer of automorphisms

On the polynomial algebra over the integer dual numbers, translation by the infinitesimal
and the identity induce the same reduced automorphism. Translation fixes every nilpotent
polynomial. The class of `X` therefore equalizes the reduced maps but has no representative
in the original equalizer: its nonzero displacement cannot be changed by adding a nilpotent.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Polynomial

namespace CommAlgCat
namespace DualNumberTranslation

local notation "D" => DualNumber ℤ
local notation "P" => Polynomial (DualNumber ℤ)
local notation "ε" => (DualNumber.eps : DualNumber ℤ)
local notation "A" => CommAlgCat.of ℤ (Polynomial (DualNumber ℤ))

/-- Translation `X ↦ X + C ε`, as an automorphism over the integers. -/
def translation : P ≃ₐ[ℤ] P := (Polynomial.taylorEquiv ε).restrictScalars ℤ

/-- The arrow induced by the translation automorphism. -/
def translationHom : A ⟶ A := ofHom translation.toAlgHom

/-- The image of the polynomial variable under translation. -/
@[simp]
theorem translation_X : translation (X : P) = X + C ε := taylor_X _

/-- The inverse of translation is the native translation by the negative infinitesimal. -/
theorem translation_symm_apply (p : P) : translation.symm p = taylor (-ε) p := rfl

/-- The inverse sends the polynomial variable to `X - C ε`. -/
@[simp]
theorem translation_symm_X : translation.symm (X : P) = X - C ε := by
  rw [translation_symm_apply, taylor_X, map_neg, sub_eq_add_neg]

private theorem eps_ne_zero : ε ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private theorem C_eps_sq : (C ε : P) ^ 2 = 0 := by
  rw [← map_pow, DualNumber.eps_pow_two, map_zero]

/-- The displacement of `X` is the nonzero constant polynomial `C ε`. -/
theorem translation_displacement_X : translation (X : P) - X = C ε ∧ (C ε : P) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [translation_X, add_sub_cancel_left]
  · intro h
    exact eps_ne_zero (C_injective (h.trans C_0.symm))

/-- Translation at a square-zero increment has only its first-order Taylor term. -/
theorem translation_apply (p : P) : translation p = p + p.derivative * C ε := by
  change taylor ε p = _
  rw [taylor_apply, comp_eq_aeval, aeval_add_of_sq_eq_zero _ _ _ C_eps_sq,
    aeval_X_left_apply, aeval_X_left_apply]

private theorem nilpotent_mul_eps (d : D) (hd : IsNilpotent d) : d * ε = 0 := by
  have h : d.fst = 0 := IsReduced.eq_zero _ (hd.map (TrivSqZeroExt.fstHom ℤ ℤ ℤ))
  apply TrivSqZeroExt.ext
  · change d.fst * (ε).fst = 0
    rw [DualNumber.fst_eps, mul_zero]
  · change d.fst * (ε).snd + d.snd * (ε).fst = 0
    rw [h, DualNumber.fst_eps, zero_mul, mul_zero, add_zero]

/-- Every nilpotent polynomial is fixed: each coefficient of its derivative is
annihilated by the square-zero increment. -/
theorem translation_fixes_nilpotent (p : P) (hp : IsNilpotent p) : translation p = p := by
  rw [translation_apply]
  have hz : p.derivative * C ε = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [coeff_mul_C, coeff_derivative, coeff_zero, mul_right_comm,
      nilpotent_mul_eps _ (Polynomial.isNilpotent_iff.mp hp (n + 1)), zero_mul]
  rw [hz, add_zero]

/-- Translation and identity induce the same map on the actual nilradical quotient. -/
theorem reductionMap_translationHom : reductionMap translationHom = reductionMap (𝟙 A) := by
  apply hom_ext
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro p
  change Ideal.Quotient.mk (nilradical P) (translation p) = Ideal.Quotient.mk (nilradical P) p
  apply Ideal.Quotient.eq.mpr
  rw [translation_apply, add_sub_cancel_left]
  exact (nilradical P).mul_mem_left _ (mem_nilradical.mpr ⟨2, C_eps_sq⟩)

/-- The residue class of `X` as a point of the actual equalizer of the reduced maps. -/
def variableClass : CommAlgCat.of ℤ
    (AlgHom.equalizer (reductionMap translationHom).hom (reductionMap (𝟙 A)).hom) :=
  ⟨Ideal.Quotient.mk (nilradical P) X, by
    change reductionMap translationHom _ = reductionMap (𝟙 A) _
    rw [reductionMap_translationHom]⟩

/-- There is no nilpotent correction of `X`, so its class is excluded from the image of the
reduction of the original equalizer. -/
theorem variableClass_not_mem_range :
    variableClass ∉ Set.range (reductionEqualizerComparison translationHom (𝟙 A)) := by
  intro h
  have hm := (mem_range_reductionEqualizerComparison_iff translationHom (𝟙 A)
    variableClass (X : P) rfl).mp h
  obtain ⟨d, hd, hdiff⟩ :=
    (mem_equalizerNilpotentDifferenceImage_iff translationHom (𝟙 A) _).mp hm
  change translation d - d = translation (X : P) - X at hdiff
  rw [translation_fixes_nilpotent d hd, sub_self, translation_displacement_X.1] at hdiff
  exact translation_displacement_X.2 hdiff.symm

end DualNumberTranslation

section CategoricalEqualizer

variable {R : Type*} [CommRing R] {U V : CommAlgCat R} (f g : U ⟶ V)

private abbrev subalgebraFork : Fork f g :=
  Fork.ofι (ofHom (AlgHom.equalizer f.hom g.hom).val)
    (hom_ext (AlgHom.ext fun x ↦ x.property))

private def subalgebraForkIsLimit : IsLimit (subalgebraFork f g) := by
  refine Fork.IsLimit.mk _ (fun s ↦ ofHom (s.ι.hom.codRestrict _ ?_)) ?_ ?_
  · intro x
    exact congrArg (fun k : _ ⟶ V ↦ k x) s.condition
  · intro s
    exact hom_ext (AlgHom.ext fun _ ↦ rfl)
  · intro s m hm
    exact hom_ext (AlgHom.ext fun x ↦ Subtype.ext (congrArg (fun k : _ ⟶ U ↦ k x) hm))

private theorem surjective_of_preserves [PreservesLimit (parallelPair f g) (reductionFunctor R)] :
    Function.Surjective (reductionEqualizerComparison f g) := by
  let l := isLimitForkMapOfIsLimit (reductionFunctor R) _ (subalgebraForkIsLimit f g)
  let l' := subalgebraForkIsLimit (reductionMap f) (reductionMap g)
  let e := l.conePointUniqueUpToIso l'
  have he : e.hom = reductionEqualizerComparison f g := by
    apply Fork.IsLimit.hom_ext l'
    exact (l.conePointUniqueUpToIso_hom_comp l' WalkingParallelPair.zero).trans
      (reductionEqualizerComparison_comp_val f g).symm
  rw [← he]
  exact (algEquivOfIso e).surjective

end CategoricalEqualizer

/-- Nilradical reduction fails to preserve the equalizer of dual-number translation and
identity, although their reductions agree and both maps are algebra automorphisms. -/
theorem not_preservesLimit_dualNumberTranslation :
    ¬ PreservesLimit
      (parallelPair DualNumberTranslation.translationHom
        (𝟙 (CommAlgCat.of ℤ (Polynomial (DualNumber ℤ))))) (reductionFunctor ℤ) := by
  intro h
  let := h
  exact DualNumberTranslation.variableClass_not_mem_range
    (surjective_of_preserves _ _ DualNumberTranslation.variableClass)

end CommAlgCat
