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

public import Mathlib.CategoryTheory.Functor.OfSequence
public import MathlibExt.RingTheory.DifferentialGraded.AugIdealPowers

/-!
# Finite augmentation quotients as an inverse tower

The finite quotient is the actual cokernel of the lifted power map, with its
original projection and universal descent equations. The higher power factors
through the lower one, so the lower quotient kills it. Cokernel descent gives
the adjacent map from quotient n+1 to quotient n and its projection triangle.
The native opposite-sequence constructor packages these actual maps into an
inverse tower. No inverse-limit or adic-completeness result is asserted here.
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

/-- Finite stage quotient of the augmentation ideal by the image of its
`(n+1)`-fold reduced-multiplication power, as the categorical cokernel of the
lifted power map. No separate image object is constructed. -/
noncomputable def augIdealQuotient
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) : CochainComplex (ModuleCat R) ℤ :=
  cokernel (augIdealPowMap ε μbar h n)

/-- Canonical quotient projection onto the finite stage quotient. -/
noncomputable def augIdealQuotientπ
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdeal ε ⟶ augIdealQuotient ε μbar h n :=
  cokernel.π _

/-- Quotient condition: the lifted power map is killed by the projection. -/
theorem augIdealQuotient_condition
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealPowMap ε μbar h n ≫ augIdealQuotientπ ε μbar h n = 0 :=
  cokernel.condition _

/-- Generic desc through the finite stage quotient. -/
noncomputable def augIdealQuotient_desc
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    {W : CochainComplex (ModuleCat R) ℤ} (k : augIdeal ε ⟶ W)
    (hk : augIdealPowMap ε μbar h n ≫ k = 0) :
    augIdealQuotient ε μbar h n ⟶ W :=
  cokernel.desc _ k hk

/-- Computation for the finite-stage-quotient desc. -/
theorem augIdealQuotient_π_desc
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    {W : CochainComplex (ModuleCat R) ℤ} (k : augIdeal ε ⟶ W)
    (hk : augIdealPowMap ε μbar h n ≫ k = 0) :
    augIdealQuotientπ ε μbar h n ≫
      augIdealQuotient_desc ε μbar h n k hk = k :=
  cokernel.π_desc _ k hk

/-- Uniqueness for the finite-stage-quotient desc via the pinned generic
cokernel universal property. -/
theorem augIdealQuotient_desc_unique
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    {W : CochainComplex (ModuleCat R) ℤ} (k : augIdeal ε ⟶ W)
    (hk : augIdealPowMap ε μbar h n ≫ k = 0)
    (g : augIdealQuotient ε μbar h n ⟶ W)
    (hg : augIdealQuotientπ ε μbar h n ≫ g = k) :
    g = augIdealQuotient_desc ε μbar h n k hk := by
  unfold augIdealQuotient augIdealQuotient_desc augIdealQuotientπ at *
  have h1 : cokernel.π (augIdealPowMap ε μbar h n) ≫ g =
      cokernel.π (augIdealPowMap ε μbar h n) ≫
        cokernel.desc (augIdealPowMap ε μbar h n) k hk := by
    rw [hg, cokernel.π_desc]
  exact Cofork.IsColimit.hom_ext (cokernelIsCokernel _) h1

/-- Canonical adjacent transition `Q (n+1) ⟶ Q n`: the higher power is killed
by the lower quotient projection through the factor triangle, so
`cokernel.desc` applies. -/
noncomputable def augIdealQuotientMap
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealQuotient ε μbar h (n + 1) ⟶ augIdealQuotient ε μbar h n :=
  cokernel.desc _ (augIdealQuotientπ ε μbar h n) (by
    have htri := augIdealPowFactor_triangle ε μbar h n
    have hcond := augIdealQuotient_condition ε μbar h n
    rw [← htri, Category.assoc, hcond, comp_zero])

/-- Quotient-projection triangle for the canonical adjacent transition. -/
theorem augIdealQuotient_π_map
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealQuotientπ ε μbar h (n + 1) ≫ augIdealQuotientMap ε μbar h n =
      augIdealQuotientπ ε μbar h n :=
  cokernel.π_desc _ _ _

/-- Actual `ℕᵒᵖ` quotient tower over the finite stage quotients. -/
noncomputable def augIdealQuotientTower
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) : ℕᵒᵖ ⥤ CochainComplex (ModuleCat R) ℤ :=
  Functor.ofOpSequence (augIdealQuotientMap ε μbar h)

/-- Object computation for the quotient tower. -/
@[simp]
theorem augIdealQuotientTower_obj
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    (augIdealQuotientTower ε μbar h).obj ⟨n⟩ =
      augIdealQuotient ε μbar h n :=
  rfl

/-- Adjacent-map computation for the quotient tower. -/
@[simp]
theorem augIdealQuotientTower_map_succ
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    (augIdealQuotientTower ε μbar h).map
        (homOfLE (Nat.le_add_right n 1)).op =
      augIdealQuotientMap ε μbar h n :=
  Functor.ofOpSequence_map_homOfLE_succ (augIdealQuotientMap ε μbar h) n

end CochainComplex
