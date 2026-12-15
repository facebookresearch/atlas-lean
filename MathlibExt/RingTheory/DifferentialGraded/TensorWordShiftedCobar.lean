/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Monoidal.TensorWord
public import MathlibExt.RingTheory.DifferentialGraded.ReducedKernels
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexCocycle
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Tensor words on the desuspended coaugmentation coideal

For a coaugmentation η, let Q be its coideal and put T = Q[-1]. The length-one
generator of the tensor-word monoid on T gives a degree-one Hom cocycle on Q
by the native shift equivalence. Precomposition with the original coideal
projection gives the C-indexed cocycle and its change-of-coaugmentation law.

Complex maps from T lift to monoid morphisms with the original generator
computation. The zero generator gives the canonical augmentation.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.MonoidalCategory.TensorWord

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [∀ (f : ℕ → CochainComplex (ModuleCat R) ℤ), HasCoproduct f]
variable [∀ (f : (Σ _ : ℕ, ℕ) → CochainComplex (ModuleCat R) ℤ), HasCoproduct f]
variable [∀ (M : CochainComplex (ModuleCat R) ℤ),
  PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M)]
variable [∀ (T : CochainComplex (ModuleCat R) ℤ),
  PreservesColimitsOfShape (Discrete ℕ) (tensorRight T)]
variable [∀ (T : CochainComplex (ModuleCat R) ℤ),
  PreservesColimitsOfShape (Discrete (Σ _ : ℕ, ℕ)) (tensorRight T)]

variable (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)

/-- The coaugmentation coideal `Q := coaugCoideal ηC`, the reduced Cobar input. -/
noncomputable abbrev shiftedCobarObj : CochainComplex (ModuleCat R) ℤ :=
  coaugCoideal ηC

/-- The desuspended coideal `Q⟦-1⟧`, the generator object of the Cobar tensor word. -/
noncomputable abbrev shiftedCobarShiftObj : CochainComplex (ModuleCat R) ℤ :=
  (shiftedCobarObj ηC)⟦-1⟧

/-- Length-one generator map on the desuspended coideal, via the generic
tensor-word generator. -/
noncomputable def shiftedCobarGeneratorMap :
    shiftedCobarShiftObj ηC ⟶ tensorWordObj (shiftedCobarShiftObj ηC) :=
  tensorWordGenerator (shiftedCobarShiftObj ηC)

/-- Canonical degree-one generator cocycle on `Q`: the generic length-one
generator transported by pinned `Cocycle.equivHomShift'`. -/
noncomputable def shiftedCobarGeneratorCocycle :
    HomComplex.Cocycle (shiftedCobarObj ηC)
      (tensorWordObj (shiftedCobarShiftObj ηC)) 1 :=
  HomComplex.Cocycle.equivHomShift' (-1) 1 (by omega)
    (shiftedCobarGeneratorMap ηC)

/-- Thin coerced `Cochain` facade of the generator cocycle. -/
noncomputable def shiftedCobarGeneratorCochain :
    HomComplex.Cochain (shiftedCobarObj ηC)
      (tensorWordObj (shiftedCobarShiftObj ηC)) 1 :=
  ↑(shiftedCobarGeneratorCocycle ηC)

/-- Degree-one cocycle from `C`: precomposition of the generator cocycle with
the coaugmentation projection via pinned `Cocycle.precomp`. -/
noncomputable def shiftedCobarCocycle :
    HomComplex.Cocycle C (tensorWordObj (shiftedCobarShiftObj ηC)) 1 :=
  HomComplex.Cocycle.precomp (shiftedCobarGeneratorCocycle ηC)
    (coaugCoidealπ ηC)

/-- Thin coerced `Cochain` facade of the `C`-indexed cocycle. -/
noncomputable def shiftedCobarCochain :
    HomComplex.Cochain C (tensorWordObj (shiftedCobarShiftObj ηC)) 1 :=
  ↑(shiftedCobarCocycle ηC)

omit [∀ (f : (Σ _ : ℕ, ℕ) → CochainComplex (ModuleCat R) ℤ), HasCoproduct f]
  [∀ (M : CochainComplex (ModuleCat R) ℤ),
    PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M)]
  [∀ (T : CochainComplex (ModuleCat R) ℤ),
    PreservesColimitsOfShape (Discrete ℕ) (tensorRight T)]
  [∀ (T : CochainComplex (ModuleCat R) ℤ),
    PreservesColimitsOfShape (Discrete (Σ _ : ℕ, ℕ)) (tensorRight T)] in
/-- Change-of-coaugmentation naturality for the `C`-indexed cocycle:
precomposition with `ψ` factors through the canonical coideal map and the
source projection. The shared bridge for forward representability and its
coerced cochain consequence. -/
theorem shiftedCobarCocycle_precomp_coaug
    {C' : CochainComplex (ModuleCat R) ℤ}
    (ηC' : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C')
    (ψ : C' ⟶ C) (hη : ηC' ≫ ψ = ηC) :
    (shiftedCobarCocycle ηC).precomp ψ =
      ((shiftedCobarGeneratorCocycle ηC).precomp
        (coaugCoidealMap ηC' ηC ψ hη)).precomp (coaugCoidealπ ηC') := by
  unfold shiftedCobarCocycle
  rw [← HomComplex.Cocycle.precomp_comp, ← HomComplex.Cocycle.precomp_comp,
    coaugCoideal_π_map]

/-- Induced monoid hom from the shifted tensor word, via the generic lift. -/
noncomputable def shiftedCobarLiftHom (M : Mon (CochainComplex (ModuleCat R) ℤ))
    (f : shiftedCobarShiftObj ηC ⟶ M.X) :
    tensorWordMon (shiftedCobarShiftObj ηC) ⟶ M :=
  tensorWordLiftHom M f

/-- Generator computation for the induced hom: the generic beta law at the
shifted object. -/
theorem shiftedCobarLift_beta (M : Mon (CochainComplex (ModuleCat R) ℤ))
    (f : shiftedCobarShiftObj ηC ⟶ M.X) :
    tensorWordGenerator (shiftedCobarShiftObj ηC) ≫
      (shiftedCobarLiftHom ηC M f).hom = f :=
  tensorWordLift_beta M f

/-- Canonical augmentation: the zero generator map lifted into the trivial
monoid, a genuine Cobar-specific consumer of the generic universal property. -/
noncomputable def shiftedCobarAugmentation :
    tensorWordMon (shiftedCobarShiftObj ηC) ⟶
      Mon.trivial (CochainComplex (ModuleCat R) ℤ) :=
  tensorWordLiftHom (Mon.trivial _) 0

/-- Length-one target-vanishing law for the augmentation: the generator
computation at the zero map. -/
theorem shiftedCobarAugmentation_beta :
    tensorWordGenerator (shiftedCobarShiftObj ηC) ≫
      (shiftedCobarAugmentation ηC).hom = 0 :=
  tensorWordLift_beta _ _

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
    X₁.HasTensor₄ObjExt X₂ X₃ X₄]
  [∀ (f : ℕ → CochainComplex (ModuleCat R) ℤ), HasCoproduct f]
  [∀ (f : (Σ _ : ℕ, ℕ) → CochainComplex (ModuleCat R) ℤ), HasCoproduct f]
  [∀ (M : CochainComplex (ModuleCat R) ℤ),
    PreservesColimitsOfShape (Discrete ℕ) (tensorLeft M)]
  [∀ (T : CochainComplex (ModuleCat R) ℤ),
    PreservesColimitsOfShape (Discrete ℕ) (tensorRight T)]
  [∀ (T : CochainComplex (ModuleCat R) ℤ),
    PreservesColimitsOfShape (Discrete (Σ _ : ℕ, ℕ)) (tensorRight T)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty (ModuleCat R)) ((curriedTensor (ModuleCat R)).obj X)] in
/-- Source vanishing: the unit map followed by the coideal projection is zero. -/
theorem shiftedCobarSourceVanish :
    ηC ≫ coaugCoidealπ ηC = 0 :=
  coaugCoideal_condition ηC

end CochainComplex
