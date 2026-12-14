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

public import MathlibExt.RingTheory.DifferentialGraded.AugIdealAdicComparison
public import MathlibExt.RingTheory.DifferentialGraded.AugIdealFiltrationStages

/-!
# Augmentation-preserving maps of finite powers and adic completions

Let A and B be cochain monoids over a commutative ring, with explicit
augmentations and reduced multiplication data satisfying `IsRedMul`.
An augmentation-preserving monoid morphism induces the original kernel map.
Its reduced multiplication and finite power squares give maps on the actual
cokernel quotients and image filtration stages.

The quotient maps form a natural transformation of the original inverse
towers. For the stated limits of those specific towers, the native limit map
induces a map of adic completions with its every-stage projection formula.
The canonical ideal-to-completion comparisons commute with these maps.

Identity, composition and adjacent-stage equations retain the original kernel
inclusions, quotient projections and image inclusions. All maps are covariant
in the augmentation-preserving morphism and keep the stated monoid and tensor
hypotheses.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {A B C : CochainComplex (ModuleCat R) ℤ}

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

variable [MonObj A] [MonObj B] [MonObj C]

/-- Induced augmentation-ideal map for an augmentation-preserving morphism,
via the kernel UP. -/
noncomputable def augIdealMap
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (φ : A ⟶ B) (hε : φ ≫ ε_B = ε_A) :
    augIdeal ε_A ⟶ augIdeal ε_B :=
  augIdeal_lift ε_B (augIdealι ε_A ≫ φ) (by
    rw [Category.assoc, hε]
    exact augIdeal_condition ε_A)

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [MonObj A] [MonObj B]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] in
/-- Inclusion triangle for the induced ideal map. -/
theorem augIdealMap_ι
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (φ : A ⟶ B) (hε : φ ≫ ε_B = ε_A) :
    augIdealMap ε_A ε_B φ hε ≫ augIdealι ε_B =
      augIdealι ε_A ≫ φ :=
  augIdeal_lift_ι _ _ _

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [MonObj A] [MonObj B]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] in
/-- Uniqueness for the induced ideal map via the kernel UP. -/
theorem augIdealMap_unique
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (φ : A ⟶ B) (hε : φ ≫ ε_B = ε_A)
    (g : augIdeal ε_A ⟶ augIdeal ε_B)
    (hg : g ≫ augIdealι ε_B = augIdealι ε_A ≫ φ) :
    g = augIdealMap ε_A ε_B φ hε := by
  unfold augIdealMap
  exact augIdeal_lift_unique _ _ _ g hg

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [MonObj A]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] in
/-- Identity law for the ideal map. -/
theorem augIdealMap_id
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) :
    augIdealMap ε ε (𝟙 A) (Category.id_comp ε) = 𝟙 _ := by
  symm
  apply augIdealMap_unique
  rw [Category.id_comp, Category.comp_id]

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [MonObj A] [MonObj B]
  [MonObj C]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)] in
/-- Composition law for ideal maps. -/
theorem augIdealMap_comp
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_C : C ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (φ : A ⟶ B) (ψ : B ⟶ C)
    (hφ : φ ≫ ε_B = ε_A) (hψ : ψ ≫ ε_C = ε_B) :
    augIdealMap ε_A ε_B φ hφ ≫ augIdealMap ε_B ε_C ψ hψ =
      augIdealMap ε_A ε_C (φ ≫ ψ) (by
        rw [Category.assoc, hψ, hφ]) := by
  apply augIdealMap_unique
  rw [Category.assoc, augIdealMap_ι, ← Category.assoc, augIdealMap_ι,
    Category.assoc]

/-- Reduced-candidate naturality from honest multiplicativity, augmentation
preservation, unitor naturality, and unit preservation, by additive
cancellation. -/
theorem muBar_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) :
    μbar_A ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫ μbar_B := by
  have hMul := IsMonHom.mul_hom φ
  have hdecA := hA.2.1
  have hdecB := hB.2.1
  -- Left ε-legs agree after transport. The complex unitors are
  -- definitionally the monoidal ones, so bridge them before using
  -- `leftUnitor_naturality`.
  have hL : (HomologicalComplex.tensorHom ε_A (𝟙 A) ≫
      (HomologicalComplex.leftUnitor A).hom) ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫
        (HomologicalComplex.tensorHom ε_B (𝟙 B) ≫
          (HomologicalComplex.leftUnitor B).hom) := by
    have hbridgeA : (HomologicalComplex.leftUnitor A).hom = (λ_ A).hom := rfl
    have hbridgeB : (HomologicalComplex.leftUnitor B).hom = (λ_ B).hom := rfl
    have hnat := MonoidalCategory.leftUnitor_naturality φ
    have hmerge : HomologicalComplex.tensorHom φ φ ≫
        HomologicalComplex.tensorHom ε_B (𝟙 B) =
        HomologicalComplex.tensorHom ε_A φ := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, hε, Category.comp_id]
    have hsplit : HomologicalComplex.tensorHom ε_A (𝟙 A) ≫
        (𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ φ) =
        HomologicalComplex.tensorHom ε_A φ := by
      have e : (𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ φ) =
          HomologicalComplex.tensorHom
            (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) φ := rfl
      rw [e, HomologicalComplex.tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.id_comp]
    rw [hbridgeA, hbridgeB]
    calc ((HomologicalComplex.tensorHom ε_A (𝟙 A) ≫ (λ_ A).hom) ≫ φ)
        = (HomologicalComplex.tensorHom ε_A (𝟙 A) ≫
          ((𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ φ) ≫ (λ_ B).hom)) := by
          rw [Category.assoc, ← hnat]
      _ = (HomologicalComplex.tensorHom ε_A φ ≫ (λ_ B).hom) := by
          rw [← Category.assoc, hsplit]
      _ = ((HomologicalComplex.tensorHom φ φ ≫
          HomologicalComplex.tensorHom ε_B (𝟙 B)) ≫ (λ_ B).hom) := by
          rw [hmerge]
      _ = (HomologicalComplex.tensorHom φ φ ≫
          (HomologicalComplex.tensorHom ε_B (𝟙 B) ≫ (λ_ B).hom)) := by
          rw [Category.assoc]
  -- Right ε-legs agree after transport.
  have hR : (HomologicalComplex.tensorHom (𝟙 A) ε_A ≫
      (HomologicalComplex.rightUnitor A).hom) ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫
        (HomologicalComplex.tensorHom (𝟙 B) ε_B ≫
          (HomologicalComplex.rightUnitor B).hom) := by
    have hbridgeA : (HomologicalComplex.rightUnitor A).hom = (ρ_ A).hom := rfl
    have hbridgeB : (HomologicalComplex.rightUnitor B).hom = (ρ_ B).hom := rfl
    have hnat := MonoidalCategory.rightUnitor_naturality φ
    have hmerge : HomologicalComplex.tensorHom φ φ ≫
        HomologicalComplex.tensorHom (𝟙 B) ε_B =
        HomologicalComplex.tensorHom φ ε_A := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, hε, Category.comp_id]
    have hsplit : HomologicalComplex.tensorHom (𝟙 A) ε_A ≫
        (φ ▷ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
        HomologicalComplex.tensorHom φ ε_A := by
      have e : (φ ▷ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
          HomologicalComplex.tensorHom φ
            (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) := rfl
      rw [e, HomologicalComplex.tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.id_comp]
    rw [hbridgeA, hbridgeB]
    calc ((HomologicalComplex.tensorHom (𝟙 A) ε_A ≫ (ρ_ A).hom) ≫ φ)
        = (HomologicalComplex.tensorHom (𝟙 A) ε_A ≫
          ((φ ▷ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) ≫ (ρ_ B).hom)) := by
          rw [Category.assoc, ← hnat]
      _ = (HomologicalComplex.tensorHom φ ε_A ≫ (ρ_ B).hom) := by
          rw [← Category.assoc, hsplit]
      _ = ((HomologicalComplex.tensorHom φ φ ≫
          HomologicalComplex.tensorHom (𝟙 B) ε_B) ≫ (ρ_ B).hom) := by
          rw [hmerge]
      _ = (HomologicalComplex.tensorHom φ φ ≫
          (HomologicalComplex.tensorHom (𝟙 B) ε_B ≫ (ρ_ B).hom)) := by
          rw [Category.assoc]
  -- Double-ε unit term agrees after transport, using unit preservation.
  have hU : (HomologicalComplex.tensorHom ε_A ε_A ≫
      (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A)) ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫
        (HomologicalComplex.tensorHom ε_B ε_B ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := B)) := by
    have hone : MonObj.one (X := A) ≫ φ = MonObj.one (X := B) :=
      IsMonHom.one_hom φ
    have hmerge : HomologicalComplex.tensorHom φ φ ≫
        HomologicalComplex.tensorHom ε_B ε_B =
        HomologicalComplex.tensorHom ε_A ε_A := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, hε]
    calc ((HomologicalComplex.tensorHom ε_A ε_A ≫
          ((HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A))) ≫ φ)
        = ((HomologicalComplex.tensorHom ε_A ε_A ≫
          (HomologicalComplex.leftUnitor _).hom) ≫ MonObj.one (X := B)) := by
          simp only [Category.assoc, hone]
      _ = ((HomologicalComplex.tensorHom φ φ ≫
          HomologicalComplex.tensorHom ε_B ε_B) ≫
          ((HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := B))) := by
          show ((HomologicalComplex.tensorHom ε_A ε_A ≫
            (HomologicalComplex.leftUnitor _).hom) ≫ MonObj.one (X := B)) =
            ((HomologicalComplex.tensorHom φ φ ≫
              HomologicalComplex.tensorHom ε_B ε_B) ≫
              ((HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := B)))
          rw [← hmerge, Category.assoc]
      _ = (HomologicalComplex.tensorHom φ φ ≫
          (HomologicalComplex.tensorHom ε_B ε_B ≫
            (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := B))) := by
          rw [Category.assoc]
  -- Expand honest multiplicativity through both decompositions and cancel.
  have hExpand : (μbar_A + (HomologicalComplex.tensorHom ε_A (𝟙 A) ≫
      (HomologicalComplex.leftUnitor A).hom) +
      (HomologicalComplex.tensorHom (𝟙 A) ε_A ≫
        (HomologicalComplex.rightUnitor A).hom) -
      (HomologicalComplex.tensorHom ε_A ε_A ≫
        (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A))) ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫ (μbar_B +
        (HomologicalComplex.tensorHom ε_B (𝟙 B) ≫
          (HomologicalComplex.leftUnitor B).hom) +
        (HomologicalComplex.tensorHom (𝟙 B) ε_B ≫
          (HomologicalComplex.rightUnitor B).hom) -
        (HomologicalComplex.tensorHom ε_B ε_B ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := B))) := by
    rw [← hdecA, ← hdecB]
    exact hMul
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
    Preadditive.comp_sub, hL, hR, hU] at hExpand
  -- Cancel the three shared summands.
  simp only [sub_eq_add_neg] at hExpand
  exact add_right_cancel (add_right_cancel (add_right_cancel hExpand))

/-- Naturality of the canonical reduced data along augmentation-preserving
monoid maps: the landed `muBar_naturality` for the canonical witnesses. -/
theorem canonRedMul_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    [IsMonHom ε_A] [IsMonHom ε_B]
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) :
    canonRedMul ε_A ≫ φ =
      HomologicalComplex.tensorHom φ φ ≫ canonRedMul ε_B :=
  muBar_naturality ε_A ε_B _ _ (canonRedMul_isRedMul ε_A)
    (canonRedMul_isRedMul ε_B) φ hε

/-- Reduced-multiplication naturality via the kernel UP. -/
theorem redMul_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) :
    HomologicalComplex.tensorHom
        (augIdealMap ε_A ε_B φ hε) (augIdealMap ε_A ε_B φ hε) ≫
        redMul ε_B μbar_B hB =
      redMul ε_A μbar_A hA ≫ augIdealMap ε_A ε_B φ hε := by
  apply Fork.IsLimit.hom_ext (kernelIsKernel ε_B)
  have hredA := redMul_ι ε_A μbar_A hA
  have hredB := redMul_ι ε_B μbar_B hB
  have hideal := augIdealMap_ι ε_A ε_B φ hε
  have hmu := muBar_naturality ε_A ε_B μbar_A μbar_B hA hB φ hε
  calc HomologicalComplex.tensorHom
          (augIdealMap ε_A ε_B φ hε) (augIdealMap ε_A ε_B φ hε) ≫
          redMul ε_B μbar_B hB ≫ augIdealι ε_B
      = HomologicalComplex.tensorHom
          (augIdealMap ε_A ε_B φ hε ≫ augIdealι ε_B)
          (augIdealMap ε_A ε_B φ hε ≫ augIdealι ε_B) ≫ μbar_B := by
        rw [hredB, ← Category.assoc,
          HomologicalComplex.tensorHom_comp_tensorHom]
    _ = HomologicalComplex.tensorHom
          (augIdealι ε_A ≫ φ) (augIdealι ε_A ≫ φ) ≫ μbar_B := by
        rw [hideal]
    _ = HomologicalComplex.tensorHom (augIdealι ε_A) (augIdealι ε_A) ≫
          (HomologicalComplex.tensorHom φ φ ≫ μbar_B) := by
        rw [← Category.assoc,
          ← HomologicalComplex.tensorHom_comp_tensorHom]
    _ = HomologicalComplex.tensorHom (augIdealι ε_A) (augIdealι ε_A) ≫
          (μbar_A ≫ φ) := by
        rw [← hmu]
    _ = (redMul ε_A μbar_A hA ≫ augIdealMap ε_A ε_B φ hε) ≫ augIdealι ε_B := by
        rw [Category.assoc, hideal, ← Category.assoc, ← hredA,
          Category.assoc]

/-- Lifted power-map naturality by induction, using `augIdealPowMap_step` and
reduced-multiplication naturality. -/
theorem augIdealPowMap_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    tensorPowMap (augIdealMap ε_A ε_B φ hε) (n + 1) ≫
        augIdealPowMap ε_B μbar_B hB n =
      augIdealPowMap ε_A μbar_A hA n ≫ augIdealMap ε_A ε_B φ hε := by
  induction n with
  | zero =>
    have hzA := augIdealPowMap_zero ε_A μbar_A hA
    have hzB := augIdealPowMap_zero ε_B μbar_B hB
    simp only [tensorPowMap_succ, tensorPowMap_zero, hzA, hzB] at ⊢
    exact MonoidalCategory.leftUnitor_naturality
      (augIdealMap ε_A ε_B φ hε)
  | succ n ih =>
    have hstepA := augIdealPowMap_step ε_A μbar_A hA n
    have hstepB := augIdealPowMap_step ε_B μbar_B hB n
    have hred := redMul_naturality ε_A ε_B μbar_A μbar_B hA hB φ hε
    simp only [tensorPowMap_succ] at ⊢
    rw [hstepA, hstepB]
    have hsplit : HomologicalComplex.tensorHom
        (augIdealPowMap ε_A μbar_A hA n ≫ augIdealMap ε_A ε_B φ hε)
        (augIdealMap ε_A ε_B φ hε) =
        HomologicalComplex.tensorHom (augIdealPowMap ε_A μbar_A hA n)
          (𝟙 _) ≫ HomologicalComplex.tensorHom
          (augIdealMap ε_A ε_B φ hε) (augIdealMap ε_A ε_B φ hε) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom]
      simp only [Category.id_comp]
    calc HomologicalComplex.tensorHom
            (tensorPowMap (augIdealMap ε_A ε_B φ hε) (n + 1))
            (augIdealMap ε_A ε_B φ hε) ≫
          (HomologicalComplex.tensorHom (augIdealPowMap ε_B μbar_B hB n)
            (𝟙 _) ≫ redMul ε_B μbar_B hB)
        = (HomologicalComplex.tensorHom
            (tensorPowMap (augIdealMap ε_A ε_B φ hε) (n + 1) ≫
              augIdealPowMap ε_B μbar_B hB n)
            (augIdealMap ε_A ε_B φ hε) ≫ redMul ε_B μbar_B hB) := by
          rw [← Category.assoc,
            HomologicalComplex.tensorHom_comp_tensorHom]
          simp only [Category.comp_id]
      _ = (HomologicalComplex.tensorHom
            (augIdealPowMap ε_A μbar_A hA n ≫ augIdealMap ε_A ε_B φ hε)
            (augIdealMap ε_A ε_B φ hε) ≫ redMul ε_B μbar_B hB) := by
          rw [ih]
      _ = (HomologicalComplex.tensorHom (augIdealPowMap ε_A μbar_A hA n)
            (𝟙 _) ≫ HomologicalComplex.tensorHom
            (augIdealMap ε_A ε_B φ hε) (augIdealMap ε_A ε_B φ hε) ≫
          redMul ε_B μbar_B hB) := by
          rw [hsplit, Category.assoc]
      _ = (HomologicalComplex.tensorHom (augIdealPowMap ε_A μbar_A hA n)
            (𝟙 _) ≫ redMul ε_A μbar_A hA ≫ augIdealMap ε_A ε_B φ hε) := by
          rw [hred]

/-- Descended finite-quotient maps via `cokernel.desc`. -/
noncomputable def augIdealQuotientFunctorMap
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augIdealQuotient ε_A μbar_A hA n ⟶ augIdealQuotient ε_B μbar_B hB n :=
  augIdealQuotient_desc ε_A μbar_A hA n
    (augIdealMap ε_A ε_B φ hε ≫ augIdealQuotientπ ε_B μbar_B hB n) (by
    have hnat := augIdealPowMap_naturality ε_A ε_B μbar_A μbar_B hA hB φ hε n
    have hcond := augIdealQuotient_condition ε_B μbar_B hB n
    rw [← Category.assoc, ← hnat, Category.assoc, hcond, comp_zero])

/-- Projection triangle for descended quotient maps. -/
theorem augIdealQuotientFunctorMap_π
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augIdealQuotientπ ε_A μbar_A hA n ≫
        augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n =
      augIdealMap ε_A ε_B φ hε ≫ augIdealQuotientπ ε_B μbar_B hB n :=
  augIdealQuotient_π_desc _ _ _ _ _ _

/-- Uniqueness for descended quotient maps. -/
theorem augIdealQuotientFunctorMap_unique
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ)
    (g : augIdealQuotient ε_A μbar_A hA n ⟶ augIdealQuotient ε_B μbar_B hB n)
    (hg : augIdealQuotientπ ε_A μbar_A hA n ≫ g =
      augIdealMap ε_A ε_B φ hε ≫ augIdealQuotientπ ε_B μbar_B hB n) :
    g = augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n := by
  unfold augIdealQuotientFunctorMap
  exact augIdealQuotient_desc_unique _ _ _ _ _ _ _ hg

/-- Adjacent-transition naturality for descended quotient maps. -/
theorem augIdealQuotientFunctorMap_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε (n + 1) ≫
        augIdealQuotientMap ε_B μbar_B hB n =
      augIdealQuotientMap ε_A μbar_A hA n ≫
        augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n := by
  have e1 : augIdealQuotientπ ε_A μbar_A hA (n + 1) ≫
      (augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε (n + 1) ≫
        augIdealQuotientMap ε_B μbar_B hB n) =
      augIdealMap ε_A ε_B φ hε ≫ augIdealQuotientπ ε_B μbar_B hB n := by
    rw [← Category.assoc, augIdealQuotientFunctorMap_π, Category.assoc,
      augIdealQuotient_π_map]
  have e2 : augIdealQuotientπ ε_A μbar_A hA (n + 1) ≫
      (augIdealQuotientMap ε_A μbar_A hA n ≫
        augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n) =
      augIdealMap ε_A ε_B φ hε ≫ augIdealQuotientπ ε_B μbar_B hB n := by
    rw [← Category.assoc, augIdealQuotient_π_map,
      augIdealQuotientFunctorMap_π]
  apply Cofork.IsColimit.hom_ext (cokernelIsCokernel _)
  change augIdealQuotientπ ε_A μbar_A hA (n + 1) ≫
      (augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε (n + 1) ≫
        augIdealQuotientMap ε_B μbar_B hB n) =
    augIdealQuotientπ ε_A μbar_A hA (n + 1) ≫
      (augIdealQuotientMap ε_A μbar_A hA n ≫
        augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n)
  rw [e1, e2]

/-- Covariant natural transformation between quotient towers via
`NatTrans.ofOpSequence`. -/
noncomputable def augIdealQuotientTowerNT
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) :
    augIdealQuotientTower ε_A μbar_A hA ⟶
      augIdealQuotientTower ε_B μbar_B hB :=
  NatTrans.ofOpSequence
    (fun n => augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n)
    (fun n => by
      simp only [augIdealQuotientTower_map_succ]
      exact (augIdealQuotientFunctorMap_naturality ε_A ε_B μbar_A μbar_B
        hA hB φ hε n).symm)

/-- App formula for the tower natural transformation. -/
@[simp]
theorem augIdealQuotientTowerNT_app
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    (augIdealQuotientTowerNT ε_A ε_B μbar_A μbar_B hA hB φ hε).app ⟨n⟩ =
      augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n :=
  rfl

/-- Induced map between adic completions via `Limits.limMap` of the
quotient-tower natural transformation. -/
noncomputable def adicCompletionFunctorMap
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A)
    [HasLimit (augIdealQuotientTower ε_A μbar_A hA)]
    [HasLimit (augIdealQuotientTower ε_B μbar_B hB)] :
    augIdealAdicCompletion ε_A μbar_A hA ⟶
      augIdealAdicCompletion ε_B μbar_B hB :=
  Limits.limMap (augIdealQuotientTowerNT ε_A ε_B μbar_A μbar_B hA hB φ hε)

/-- Every-stage projection formula for the induced completion map. -/
theorem adicCompletionFunctorMap_π
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A)
    [HasLimit (augIdealQuotientTower ε_A μbar_A hA)]
    [HasLimit (augIdealQuotientTower ε_B μbar_B hB)] (n : ℕ) :
    adicCompletionFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε ≫
        augIdealAdicCompletionπ ε_B μbar_B hB n =
      augIdealAdicCompletionπ ε_A μbar_A hA n ≫
        augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε n := by
  have hlim := Limits.limMap_π
    (augIdealQuotientTowerNT ε_A ε_B μbar_A μbar_B hA hB φ hε) (⟨n⟩ : ℕᵒᵖ)
  rw [augIdealQuotientTowerNT_app] at hlim
  exact hlim

/-- Quotient identity law. -/
theorem augIdealQuotientFunctorMap_id
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealQuotientFunctorMap ε ε μbar μbar h h (𝟙 A)
        (Category.id_comp ε) n = 𝟙 _ := by
  symm
  apply augIdealQuotientFunctorMap_unique
  rw [augIdealMap_id, Category.id_comp, Category.comp_id]

/-- Quotient composition law. -/
theorem augIdealQuotientFunctorMap_comp
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_C : C ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (μbar_C : HomologicalComplex.tensorObj C C ⟶ C)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (hC : IsRedMul ε_C μbar_C)
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ]
    (hφ : φ ≫ ε_B = ε_A) (hψ : ψ ≫ ε_C = ε_B) (n : ℕ) :
    augIdealQuotientFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hφ n ≫
        augIdealQuotientFunctorMap ε_B ε_C μbar_B μbar_C hB hC ψ hψ n =
      augIdealQuotientFunctorMap ε_A ε_C μbar_A μbar_C hA hC (φ ≫ ψ)
        (by rw [Category.assoc, hψ, hφ]) n := by
  apply augIdealQuotientFunctorMap_unique
  rw [← Category.assoc, augIdealQuotientFunctorMap_π, Category.assoc,
    augIdealQuotientFunctorMap_π, ← Category.assoc, augIdealMap_comp]

/-- Tower identity law. -/
theorem augIdealQuotientTowerNT_id
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    augIdealQuotientTowerNT ε ε μbar μbar h h (𝟙 A) (Category.id_comp ε) =
      𝟙 _ := by
  apply NatTrans.ext
  funext X
  obtain ⟨n⟩ := X
  simp only [augIdealQuotientTowerNT_app, NatTrans.id_app,
    augIdealQuotientTower_obj]
  exact augIdealQuotientFunctorMap_id ε μbar h n

/-- Tower composition law. -/
theorem augIdealQuotientTowerNT_comp
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_C : C ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (μbar_C : HomologicalComplex.tensorObj C C ⟶ C)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (hC : IsRedMul ε_C μbar_C)
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ]
    (hφ : φ ≫ ε_B = ε_A) (hψ : ψ ≫ ε_C = ε_B) :
    augIdealQuotientTowerNT ε_A ε_B μbar_A μbar_B hA hB φ hφ ≫
        augIdealQuotientTowerNT ε_B ε_C μbar_B μbar_C hB hC ψ hψ =
      augIdealQuotientTowerNT ε_A ε_C μbar_A μbar_C hA hC (φ ≫ ψ)
        (by rw [Category.assoc, hψ, hφ]) := by
  apply NatTrans.ext
  funext X
  obtain ⟨n⟩ := X
  simp only [NatTrans.comp_app, augIdealQuotientTowerNT_app,
    augIdealQuotientTower_obj]
  exact augIdealQuotientFunctorMap_comp ε_A ε_B ε_C μbar_A μbar_B μbar_C
    hA hB hC φ ψ hφ hψ n

/-- Completion identity law via `limit.hom_ext`. -/
theorem adicCompletionFunctorMap_id
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)] :
    adicCompletionFunctorMap ε ε μbar μbar h h (𝟙 A) (Category.id_comp ε) =
      𝟙 _ := by
  apply augIdealAdicCompletion_hom_ext
  intro n
  rw [adicCompletionFunctorMap_π, augIdealQuotientFunctorMap_id,
    Category.comp_id, Category.id_comp]

/-- Completion composition law via `limit.hom_ext`. -/
theorem adicCompletionFunctorMap_comp
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_C : C ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (μbar_C : HomologicalComplex.tensorObj C C ⟶ C)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (hC : IsRedMul ε_C μbar_C)
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ]
    (hφ : φ ≫ ε_B = ε_A) (hψ : ψ ≫ ε_C = ε_B)
    [HasLimit (augIdealQuotientTower ε_A μbar_A hA)]
    [HasLimit (augIdealQuotientTower ε_B μbar_B hB)]
    [HasLimit (augIdealQuotientTower ε_C μbar_C hC)] :
    adicCompletionFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hφ ≫
        adicCompletionFunctorMap ε_B ε_C μbar_B μbar_C hB hC ψ hψ =
      adicCompletionFunctorMap ε_A ε_C μbar_A μbar_C hA hC (φ ≫ ψ)
        (by rw [Category.assoc, hψ, hφ]) := by
  apply augIdealAdicCompletion_hom_ext
  intro n
  rw [Category.assoc, adicCompletionFunctorMap_π, ← Category.assoc,
    adicCompletionFunctorMap_π, Category.assoc,
    augIdealQuotientFunctorMap_comp, adicCompletionFunctorMap_π]

/-- Naturality of the canonical completion comparison. -/
theorem adicComparison_naturality
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A)
    [HasLimit (augIdealQuotientTower ε_A μbar_A hA)]
    [HasLimit (augIdealQuotientTower ε_B μbar_B hB)] :
    augIdealMap ε_A ε_B φ hε ≫ augIdealAdicCompletionMap ε_B μbar_B hB =
      augIdealAdicCompletionMap ε_A μbar_A hA ≫
        adicCompletionFunctorMap ε_A ε_B μbar_A μbar_B hA hB φ hε := by
  apply augIdealAdicCompletion_hom_ext
  intro n
  simp only [Category.assoc]
  rw [augIdealAdicCompletionMap_π,
    adicCompletionFunctorMap_π, ← Category.assoc,
    augIdealAdicCompletionMap_π, ← augIdealQuotientFunctorMap_π]

section StageFunctoriality

variable [HasImages (CochainComplex (ModuleCat R) ℤ)]

/-- Induced filtration-stage map for an augmentation-preserving morphism,
via the categorical image universal property (`Limits.image.map` over the
power-map naturality square). -/
noncomputable def augIdealStageMap
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augFiltStage ε_A μbar_A hA n ⟶ augFiltStage ε_B μbar_B hB n :=
  Limits.image.map
    (Arrow.homMk' (tensorPowMap (augIdealMap ε_A ε_B φ hε) (n + 1))
      (augIdealMap ε_A ε_B φ hε)
      (augIdealPowMap_naturality ε_A ε_B μbar_A μbar_B hA hB φ hε n))

/-- Inclusion triangle for the induced stage map, via the image UP. -/
theorem augIdealStageMap_ι
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε n ≫
        augFiltStageι ε_B μbar_B hB n =
      augFiltStageι ε_A μbar_A hA n ≫ augIdealMap ε_A ε_B φ hε := by
  unfold augIdealStageMap augFiltStageι
  exact Limits.image.map_ι _

/-- Adjacent-stage descent naturality for induced stage maps. -/
theorem augIdealStageMap_desc
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (φ : A ⟶ B) [IsMonHom φ] (hε : φ ≫ ε_B = ε_A) (n : ℕ) :
    augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε (n + 1) ≫
        augFiltDesc ε_B μbar_B hB n =
      augFiltDesc ε_A μbar_A hA n ≫
        augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hε n := by
  apply (cancel_mono (augFiltStageι ε_B μbar_B hB n)).1
  rw [Category.assoc, augFiltDesc_ι, augIdealStageMap_ι, Category.assoc,
    augIdealStageMap_ι, ← Category.assoc, augFiltDesc_ι]

/-- Stage identity law. -/
theorem augIdealStageMap_id
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ) :
    augIdealStageMap ε ε μbar μbar h h (𝟙 A) (Category.id_comp ε) n = 𝟙 _ := by
  apply (cancel_mono (augFiltStageι ε μbar h n)).1
  rw [augIdealStageMap_ι, augIdealMap_id, Category.comp_id, Category.id_comp]

/-- Stage composition law. -/
theorem augIdealStageMap_comp
    (ε_A : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_B : B ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (ε_C : C ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar_A : HomologicalComplex.tensorObj A A ⟶ A)
    (μbar_B : HomologicalComplex.tensorObj B B ⟶ B)
    (μbar_C : HomologicalComplex.tensorObj C C ⟶ C)
    (hA : IsRedMul ε_A μbar_A) (hB : IsRedMul ε_B μbar_B)
    (hC : IsRedMul ε_C μbar_C)
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ]
    (hφ : φ ≫ ε_B = ε_A) (hψ : ψ ≫ ε_C = ε_B) (n : ℕ) :
    augIdealStageMap ε_A ε_B μbar_A μbar_B hA hB φ hφ n ≫
        augIdealStageMap ε_B ε_C μbar_B μbar_C hB hC ψ hψ n =
      augIdealStageMap ε_A ε_C μbar_A μbar_C hA hC (φ ≫ ψ)
        (by rw [Category.assoc, hψ, hφ]) n := by
  apply (cancel_mono (augFiltStageι ε_C μbar_C hC n)).1
  rw [Category.assoc, augIdealStageMap_ι, ← Category.assoc,
    augIdealStageMap_ι, Category.assoc, augIdealMap_comp,
    augIdealStageMap_ι]

end StageFunctoriality

end CochainComplex
