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

public import MathlibExt.RingTheory.DifferentialGraded.AugIdealFiltration

/-!
# Lifted finite powers and their original factor maps

For reduced multiplication data, the original augmentation-side power is
killed by the augmentation. It therefore lifts uniquely to the actual kernel.
The level-zero map is the left unitor, and each successor is the tensor of the
previous lift with the identity followed by the kernel multiplication.

The canonical adjacent factor from the n+2 tensor power to the n+1 tensor
power satisfies the original power triangle. These maps and their inclusion
characteristics retain the left-associated tensor-power convention.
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

/-- Vanishing of the `(n+1)`-fold reduced-multiplication power against the
augmentation. Degree zero is left-unitor naturality past `augIdeal_condition`;
the successor step reassociates to expose the `IsRedMul` vanishing
`μbar ≫ ε = 0`. Neither unit-leg vanishing in `IsRedMul` is used. -/
theorem augIdealPow_vanish
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    (tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n) ≫ ε = 0 := by
  cases n with
  | zero =>
    have hι : augIdealι ε ≫ ε = 0 := augIdeal_condition ε
    simp only [tensorPowMap_succ, tensorPowMap_zero, redMulPowFrom_zero]
    change ((𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ augIdealι ε) ≫
      (λ_ A).hom) ≫ ε = 0
    rw [MonoidalCategory.leftUnitor_naturality, Category.assoc, hι, comp_zero]
  | succ n =>
    change (HomologicalComplex.tensorHom (tensorPowMap (augIdealι ε) (Nat.succ n))
        (augIdealι ε) ≫
      (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A) ≫ μbar)) ≫
      ε = 0
    rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
      Category.comp_id, Category.assoc, h.2.2.1, comp_zero]

/-- Lifted finite power of the reduced multiplication landing in the
augmentation ideal, via the kernel universal property. No `MonObj` on the
ideal is claimed. -/
noncomputable def augIdealPowMap
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    tensorPowObj (augIdeal ε) (n + 1) ⟶ augIdeal ε :=
  augIdeal_lift ε
    (tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n)
    (augIdealPow_vanish ε μbar h n)

/-- Computation for `augIdealPowMap` via the kernel universal property. -/
theorem augIdealPowMap_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealPowMap ε μbar h n ≫ augIdealι ε =
      tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n :=
  augIdeal_lift_ι ε _ _

/-- Uniqueness for `augIdealPowMap` via the kernel universal property. -/
theorem augIdealPowMap_unique
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    (g : tensorPowObj (augIdeal ε) (n + 1) ⟶ augIdeal ε)
    (hg : g ≫ augIdealι ε =
      tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n) :
    g = augIdealPowMap ε μbar h n := by
  unfold augIdealPowMap
  exact augIdeal_lift_unique ε _ _ g hg

/-- Identity coherence: level zero is the canonical left unitor of the ideal. -/
theorem augIdealPowMap_zero
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    augIdealPowMap ε μbar h 0 =
      (HomologicalComplex.leftUnitor (augIdeal ε)).hom := by
  have hnat := MonoidalCategory.leftUnitor_naturality (augIdealι ε)
  have hg : (HomologicalComplex.leftUnitor (augIdeal ε)).hom ≫ augIdealι ε =
      tensorPowMap (augIdealι ε) (0 + 1) ≫ redMulPowFrom μbar 0 :=
    hnat.symm
  exact (augIdealPowMap_unique ε μbar h 0 _ hg).symm

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [MonObj A] in
/-- A-side one-step factorization: the `(n+2)`-fold power is the tensor of the
`(n+1)`-fold power with the inclusion, followed by the candidate `μbar`. Uses
only `tensorHom` functoriality; no `IsRedMul` witness is needed. -/
theorem augIdealPow_succ
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A) (n : ℕ) :
    tensorPowMap (augIdealι ε) (n + 1 + 1) ≫ redMulPowFrom μbar (n + 1) =
      HomologicalComplex.tensorHom
        (tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n)
        (augIdealι ε) ≫ μbar := by
  change HomologicalComplex.tensorHom (tensorPowMap (augIdealι ε) (n + 1))
      (augIdealι ε) ≫
    (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A) ≫ μbar) =
    HomologicalComplex.tensorHom
      (tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n)
      (augIdealι ε) ≫ μbar
  rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
    Category.comp_id]

/-- Lifted defining triangle: each successor power is the tensor of the
previous lifted power with the identity, followed by `redMul`. -/
theorem augIdealPowMap_step
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealPowMap ε μbar h (n + 1) =
      HomologicalComplex.tensorHom (augIdealPowMap ε μbar h n)
        (𝟙 (augIdeal ε)) ≫ redMul ε μbar h := by
  have hred := redMul_ι ε μbar h
  have hcomp := augIdealPowMap_ι ε μbar h n
  have key : (HomologicalComplex.tensorHom (augIdealPowMap ε μbar h n)
        (𝟙 (augIdeal ε)) ≫ redMul ε μbar h) ≫ augIdealι ε =
      tensorPowMap (augIdealι ε) (n + 1 + 1) ≫ redMulPowFrom μbar (n + 1) := by
    rw [Category.assoc, hred, ← Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp, hcomp,
      augIdealPow_succ]
  exact (augIdealPowMap_unique ε μbar h (n + 1) _ key).symm

/-- Canonical factor `I^(n+2) ⟶ I^(n+1)` by recursion in the precise
left-associated form of `tensorPowObj`: base is `F 1 ≫ leftUnitor.inv`,
successor tensors the previous factor on the left with `𝟙 I`. -/
noncomputable def augIdealPowFactor
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) : ∀ n, tensorPowObj (augIdeal ε) (n + 2) ⟶
      tensorPowObj (augIdeal ε) (n + 1)
  | 0 => augIdealPowMap ε μbar h 1 ≫
      ((HomologicalComplex.leftUnitor (augIdeal ε)).inv :
        augIdeal ε ⟶ tensorPowObj (augIdeal ε) 1)
  | n + 1 => (HomologicalComplex.tensorHom (augIdealPowFactor ε μbar h n)
      (𝟙 (augIdeal ε)) :
      tensorPowObj (augIdeal ε) (n + 1 + 2) ⟶
        tensorPowObj (augIdeal ε) (n + 1 + 1))

/-- Factor triangle: the factor precomposed with the lower power recovers the
higher power, from tensor functoriality and `augIdealPowMap_step`. -/
theorem augIdealPowFactor_triangle
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealPowFactor ε μbar h n ≫ augIdealPowMap ε μbar h n =
      augIdealPowMap ε μbar h (n + 1) := by
  induction n with
  | zero =>
    have h0 := augIdealPowMap_zero ε μbar h
    change (augIdealPowMap ε μbar h 1 ≫
        (HomologicalComplex.leftUnitor (augIdeal ε)).inv) ≫
      augIdealPowMap ε μbar h 0 = augIdealPowMap ε μbar h 1
    rw [h0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  | succ n ih =>
    have hstep1 := augIdealPowMap_step ε μbar h (n + 1)
    have hstep0 := augIdealPowMap_step ε μbar h n
    change HomologicalComplex.tensorHom (augIdealPowFactor ε μbar h n)
        (𝟙 (augIdeal ε)) ≫ augIdealPowMap ε μbar h (n + 1) =
      augIdealPowMap ε μbar h (n + 1 + 1)
    rw [hstep0, hstep1, ← Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp, ih]

end CochainComplex
