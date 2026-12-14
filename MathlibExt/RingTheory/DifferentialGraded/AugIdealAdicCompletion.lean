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

public import Mathlib.CategoryTheory.Limits.HasLimits
public import MathlibExt.RingTheory.DifferentialGraded.AugIdealQuotientTower

/-!
# The limit of the original augmentation quotient tower

Let A be a cochain monoid over a commutative ring, ε its augmentation,
and μbar reduced multiplication data satisfying `IsRedMul ε μbar`.
The adic completion is the limit of the original finite quotient tower,
whose adjacent maps run from quotient n+1 to quotient n.

Only existence of the limit of this specific tower is required. Its native
projections satisfy the original adjacent transition equations. Compatible
cones induce a map into the completion, with projection computations and
uniqueness given by the limit universal property.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {A : CochainComplex (ModuleCat R) ℤ}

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

variable [MonObj A]

/-- Augmentation-adic completion as the limit of the finite quotient tower,
under the weakest honest `HasLimit` hypothesis on that tower. -/
noncomputable def augIdealAdicCompletion
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] :
    CochainComplex (ModuleCat R) ℤ :=
  limit (augIdealQuotientTower ε μbar h)

/-- Canonical projection from the completion to every finite quotient. -/
noncomputable def augIdealAdicCompletionπ
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] (n : ℕ) :
    augIdealAdicCompletion ε μbar h ⟶ augIdealQuotient ε μbar h n :=
  limit.π (augIdealQuotientTower ε μbar h) ⟨n⟩

/-- Adjacent compatibility of the canonical projections. -/
theorem augIdealAdicCompletion_π_map
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] (n : ℕ) :
    augIdealAdicCompletionπ ε μbar h (n + 1) ≫
      augIdealQuotientMap ε μbar h n =
      augIdealAdicCompletionπ ε μbar h n := by
  unfold augIdealAdicCompletionπ
  have hlim := limit.w (F := augIdealQuotientTower ε μbar h)
    ((homOfLE (Nat.le_add_right n 1)).op)
  rw [augIdealQuotientTower_map_succ] at hlim
  exact hlim

/-- Cone constructor into the completion by direct specialization. -/
noncomputable def augIdealAdicCompletion_lift
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)]
    (c : Cone (augIdealQuotientTower ε μbar h)) :
    c.pt ⟶ augIdealAdicCompletion ε μbar h :=
  limit.lift (augIdealQuotientTower ε μbar h) c

/-- Computation for the cone constructor. -/
theorem augIdealAdicCompletion_lift_π
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)]
    (c : Cone (augIdealQuotientTower ε μbar h)) (n : ℕ) :
    augIdealAdicCompletion_lift ε μbar h c ≫
      augIdealAdicCompletionπ ε μbar h n = c.π.app ⟨n⟩ :=
  limit.lift_π c ⟨n⟩

/-- Uniqueness into the completion by direct specialization. -/
theorem augIdealAdicCompletion_hom_ext
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)]
    {X : CochainComplex (ModuleCat R) ℤ}
    {f f' : X ⟶ augIdealAdicCompletion ε μbar h}
    (w : ∀ n, f ≫ augIdealAdicCompletionπ ε μbar h n =
      f' ≫ augIdealAdicCompletionπ ε μbar h n) :
    f = f' := by
  apply limit.hom_ext
  intro j
  obtain ⟨n⟩ := j
  exact w n

end CochainComplex
