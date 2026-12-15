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

public import MathlibExt.RingTheory.DifferentialGraded.TensorWordShiftedCobar
public import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration
public import MathlibExt.RingTheory.DifferentialGraded.DgCobarShiftedExternalInsertions
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowerCochainInsertion
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Finite sums of recursive Cobar insertions

For each word of length n+1, sum the recursive tensor-power insertion over
Fin(n+1), using the specified binary insertion on the desuspended coideal.
The binary insertion carries its internal shift sign, and recursive cochain
tensoring supplies the positional Koszul sign. The sum has no extra scalar
coefficient. Its defining summands and finite-sum computation are exposed.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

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

variable [ComonObj C]

/-- Single summand for the per-length insertion sum: the generic recursive
insertion of the binary Cobar cochain at left position `k` on a fixed
`(n + 1)`-word, with no additional coefficient. Explicit `(Δbar) (h)`. -/
noncomputable def cobarShiftedInsertionSummand
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (n : ℕ) (k : Fin (n + 1)) :
    HomComplex.Cochain
      (tensorPowObj (shiftedCobarShiftObj ηC) (n + 1))
      (tensorPowObj (shiftedCobarShiftObj ηC) (n + 2)) 1 :=
  tensorPowInsert (shiftedCobarShiftObj ηC)
    (cobarShiftedInsertionTwoCochain ηC Δbar h) n k

/-- Per-length insertion sum on fixed `(n + 1)`-words: finite sum over all
valid recursive insertion positions, with no
additional coefficient and explicit `(Δbar) (h)`. Later carrier assembly
consumes this family. -/
noncomputable def cobarShiftedInsertionSum
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (n : ℕ) :
    HomComplex.Cochain
      (tensorPowObj (shiftedCobarShiftObj ηC) (n + 1))
      (tensorPowObj (shiftedCobarShiftObj ηC) (n + 2)) 1 :=
  ∑ k : Fin (n + 1), cobarShiftedInsertionSummand ηC Δbar h n k

/-- Usable computation: the per-length sum is the finite sum of recursive
insertions with no additional coefficient. Consumers rewrite with
this, then use `Fin.sum_univ_succ` for later assembly. -/
@[simp]
theorem cobarShiftedInsertionSum_as_sum
    (ηC : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (h : IsRedComul ηC Δbar) (n : ℕ) :
    cobarShiftedInsertionSum ηC Δbar h n =
      ∑ k : Fin (n + 1), cobarShiftedInsertionSummand ηC Δbar h n k := rfl

end CochainComplex
