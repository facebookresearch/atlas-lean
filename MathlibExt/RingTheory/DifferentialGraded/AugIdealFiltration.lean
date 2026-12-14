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

public import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers
public import MathlibExt.RingTheory.DifferentialGraded.ReducedKernels

/-!
# Reduced multiplication and finite augmentation powers

Let A be a cochain monoid over a commutative ring and ε an augmentation.
Reduced multiplication data specify the original multiplication decomposition
and vanishing on the augmentation and unit legs. The canonical candidate has
these properties for an augmentation preserving the monoid structure.

The actual augmentation kernel receives a nonunital associative product via
its original inclusion. The kernel projection and leg-transfer equations give
its computation and uniqueness. Bare left-associated powers of an arbitrary
candidate retain the tensor-power objects; their splitting law requires the
stated candidate associativity. Augmentation-ideal stage membership is image
membership under these powers, with stage zero containing every kernel element.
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

/-- Reduced-multiplication predicate for an explicit augmentation `ε` and a
candidate `μbar`: `ε` is a monoid morphism to the tensor-unit monoid; the
actual multiplication decomposes as `μbar` plus the two `ε`-legs minus the
double-`ε` term, with exact pinned unitor/`tensorHom` paths; moreover `μbar`
is killed by `ε` and both unit legs kill `μbar`. Existence of `μbar` is not
claimed. -/
def IsRedMul (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A) : Prop :=
  IsMonHom ε ∧
    MonObj.mul (X := A) =
      μbar +
        (HomologicalComplex.tensorHom ε (𝟙 A) ≫
          (HomologicalComplex.leftUnitor A).hom) +
        (HomologicalComplex.tensorHom (𝟙 A) ε ≫
          (HomologicalComplex.rightUnitor A).hom) -
        (HomologicalComplex.tensorHom ε ε ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A)) ∧
    μbar ≫ ε = 0 ∧
    HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A) ≫ μbar = 0 ∧
    HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A)) ≫ μbar = 0

/-- Canonical reduced multiplication for an augmented monoid object: solve the
`IsRedMul` decomposition for `μbar`. -/
noncomputable def canonRedMul (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) :
    HomologicalComplex.tensorObj A A ⟶ A :=
  MonObj.mul (X := A) -
      (HomologicalComplex.tensorHom ε (𝟙 A) ≫
        (HomologicalComplex.leftUnitor A).hom) -
      (HomologicalComplex.tensorHom (𝟙 A) ε ≫
        (HomologicalComplex.rightUnitor A).hom) +
      (HomologicalComplex.tensorHom ε ε ≫ (HomologicalComplex.leftUnitor _).hom ≫
        MonObj.one (X := A))

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- The complex left unitor is definitionally the monoidal one. -/
@[nolint unusedArguments]
private theorem leftUnitor_hom_eq (K : CochainComplex (ModuleCat R) ℤ) :
    (HomologicalComplex.leftUnitor K).hom = (λ_ K).hom := rfl

omit [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- The complex right unitor is definitionally the monoidal one. -/
@[nolint unusedArguments]
private theorem rightUnitor_hom_eq (K : CochainComplex (ModuleCat R) ℤ) :
    (HomologicalComplex.rightUnitor K).hom = (ρ_ K).hom := rfl

/-- The canonical candidate satisfies `IsRedMul`: the decomposition holds by
construction, and the three vanishing laws follow from the monoid-morphism
laws of the augmentation, unitor naturality, and `unitors_equal`. -/
theorem canonRedMul_isRedMul (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    [IsMonHom ε] : IsRedMul ε (canonRedMul ε) := by
  have hε_one : MonObj.one (X := A) ≫ ε = 𝟙 _ := IsMonHom.one_hom ε
  have hε_mul : MonObj.mul (X := A) ≫ ε =
      HomologicalComplex.tensorHom ε ε ≫ (HomologicalComplex.leftUnitor _).hom :=
    IsMonHom.mul_hom ε
  have h_one_mul : HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A) ≫
      MonObj.mul (X := A) = (HomologicalComplex.leftUnitor A).hom := by
    have h := MonObj.one_mul_hom (M := A) (Z := A) (𝟙 A)
    rw [Category.comp_id] at h
    exact h
  have h_mul_one : HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A)) ≫
      MonObj.mul (X := A) = (HomologicalComplex.rightUnitor A).hom := by
    have h := MonObj.mul_one_hom (M := A) (Z := A) (𝟙 A)
    rw [Category.comp_id] at h
    exact h
  have hwL : (𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ ε) =
      HomologicalComplex.tensorHom (𝟙 _) ε := rfl
  have hwR : (ε ▷ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
      HomologicalComplex.tensorHom ε (𝟙 _) := rfl
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · -- Decomposition: holds by construction.
    unfold canonRedMul
    abel
  · -- The augmentation kills the canonical candidate.
    have eL : (HomologicalComplex.tensorHom ε (𝟙 A) ≫
        (HomologicalComplex.leftUnitor A).hom) ≫ ε =
        HomologicalComplex.tensorHom ε ε ≫
          (HomologicalComplex.leftUnitor _).hom := by
      simp only [leftUnitor_hom_eq]
      rw [Category.assoc, ← MonoidalCategory.leftUnitor_naturality ε, hwL,
        ← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    have eR : (HomologicalComplex.tensorHom (𝟙 A) ε ≫
        (HomologicalComplex.rightUnitor A).hom) ≫ ε =
        HomologicalComplex.tensorHom ε ε ≫
          (HomologicalComplex.leftUnitor _).hom := by
      simp only [rightUnitor_hom_eq, leftUnitor_hom_eq]
      rw [Category.assoc, ← MonoidalCategory.rightUnitor_naturality ε, hwR,
        ← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, MonoidalCategory.unitors_equal]
    have eU : (HomologicalComplex.tensorHom ε ε ≫
        (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A)) ≫ ε =
        HomologicalComplex.tensorHom ε ε ≫
          (HomologicalComplex.leftUnitor _).hom := by
      have hnorm : (HomologicalComplex.tensorHom ε ε ≫
            (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A)) ≫ ε =
          HomologicalComplex.tensorHom ε ε ≫ ((HomologicalComplex.leftUnitor _).hom ≫
            (MonObj.one (X := A) ≫ ε)) := by
        simp only [Category.assoc]
      rw [hnorm, hε_one, Category.comp_id]
    unfold canonRedMul
    rw [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.sub_comp,
      hε_mul, eL, eR, eU]
    abel
  · -- Left unit leg kills the canonical candidate.
    have lL : HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A) ≫
        (HomologicalComplex.tensorHom ε (𝟙 A) ≫
          (HomologicalComplex.leftUnitor A).hom) =
        (HomologicalComplex.leftUnitor A).hom := by
      rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hε_one,
        Category.id_comp, HomologicalComplex.tensorHom_id_id, Category.id_comp]
    have step1 : HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A) ≫
        (HomologicalComplex.tensorHom (𝟙 A) ε ≫
          (HomologicalComplex.rightUnitor A).hom) =
        HomologicalComplex.tensorHom (MonObj.one (X := A)) ε ≫
          (HomologicalComplex.rightUnitor A).hom := by
      rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    have step2 : HomologicalComplex.tensorHom (MonObj.one (X := A)) ε =
        HomologicalComplex.tensorHom (𝟙 _) ε ≫
          HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 _) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    have hwOneR : (MonObj.one (X := A) ▷ 𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
        HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 _) := rfl
    have rL : HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A) ≫
        (HomologicalComplex.tensorHom (𝟙 A) ε ≫
          (HomologicalComplex.rightUnitor A).hom) =
        HomologicalComplex.tensorHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) ε ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A) := by
      rw [step1, step2, Category.assoc, ← hwOneR, rightUnitor_hom_eq,
        leftUnitor_hom_eq,
        MonoidalCategory.rightUnitor_naturality (MonObj.one (X := A)),
        ← MonoidalCategory.unitors_equal]
    have uL : HomologicalComplex.tensorHom (MonObj.one (X := A)) (𝟙 A) ≫
        (HomologicalComplex.tensorHom ε ε ≫ (HomologicalComplex.leftUnitor _).hom ≫
          MonObj.one (X := A)) =
        HomologicalComplex.tensorHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) ε ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A) := by
      rw [← Category.assoc, ← Category.assoc,
        HomologicalComplex.tensorHom_comp_tensorHom, hε_one, Category.id_comp,
        Category.assoc]
    unfold canonRedMul
    rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub,
      h_one_mul, lL, rL, uL]
    abel
  · -- Right unit leg kills the canonical candidate.
    have rR : HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A)) ≫
        (HomologicalComplex.tensorHom (𝟙 A) ε ≫
          (HomologicalComplex.rightUnitor A).hom) =
        (HomologicalComplex.rightUnitor A).hom := by
      rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hε_one,
        Category.id_comp, HomologicalComplex.tensorHom_id_id, Category.id_comp]
    have step1' : HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A)) ≫
        (HomologicalComplex.tensorHom ε (𝟙 A) ≫
          (HomologicalComplex.leftUnitor A).hom) =
        HomologicalComplex.tensorHom ε (MonObj.one (X := A)) ≫
          (HomologicalComplex.leftUnitor A).hom := by
      rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have step2' : HomologicalComplex.tensorHom ε (MonObj.one (X := A)) =
        HomologicalComplex.tensorHom ε (𝟙 _) ≫
          HomologicalComplex.tensorHom (𝟙 _) (MonObj.one (X := A)) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
    have hwOneL : (𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ MonObj.one (X := A)) =
        HomologicalComplex.tensorHom (𝟙 _) (MonObj.one (X := A)) := rfl
    have lR : HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A)) ≫
        (HomologicalComplex.tensorHom ε (𝟙 A) ≫
          (HomologicalComplex.leftUnitor A).hom) =
        HomologicalComplex.tensorHom ε (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A) := by
      rw [step1', step2', Category.assoc, ← hwOneL, leftUnitor_hom_eq,
        leftUnitor_hom_eq,
        MonoidalCategory.leftUnitor_naturality (MonObj.one (X := A))]
    have uR : HomologicalComplex.tensorHom (𝟙 A) (MonObj.one (X := A)) ≫
        (HomologicalComplex.tensorHom ε ε ≫ (HomologicalComplex.leftUnitor _).hom ≫
          MonObj.one (X := A)) =
        HomologicalComplex.tensorHom ε (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ))) ≫
          (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A) := by
      rw [← Category.assoc, ← Category.assoc,
        HomologicalComplex.tensorHom_comp_tensorHom, hε_one, Category.id_comp,
        Category.assoc]
    unfold canonRedMul
    rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub,
      h_mul_one, lR, rR, uR]
    abel

/-- Reduced multiplication landing in the augmentation ideal, via the kernel
universal property. No `MonObj` on the kernel is claimed. -/
noncomputable def redMul
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    HomologicalComplex.tensorObj (augIdeal ε) (augIdeal ε) ⟶ augIdeal ε :=
  augIdeal_lift ε
    (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ μbar)
    (by
      rw [Category.assoc, h.2.2.1, comp_zero])

/-- Computation for `redMul` via the kernel universal property. -/
theorem redMul_ι
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    redMul ε μbar h ≫ augIdealι ε =
      HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ μbar :=
  augIdeal_lift_ι ε _ _

/-- Uniqueness for `redMul` via the kernel universal property. -/
theorem redMul_unique
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    (g : HomologicalComplex.tensorObj (augIdeal ε) (augIdeal ε) ⟶ augIdeal ε)
    (hg : g ≫ augIdealι ε =
      HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ μbar) :
    g = redMul ε μbar h := by
  unfold redMul
  exact augIdeal_lift_unique ε _ _ g hg

/-- The `(ι ⊗ ι)`-legs of the honest multiplication agree with the candidate:
only the `tensorHom`-zero laws are used; the two unit-leg vanishings in
`IsRedMul` serve the convolution-nilpotence chain and are explicitly unused. -/
theorem redMul_leg_transfer
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ MonObj.mul (X := A) =
      HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ μbar := by
  have hdec := h.2.1
  have hι : augIdealι ε ≫ ε = 0 := augIdeal_condition ε
  have hL : HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
      (HomologicalComplex.tensorHom ε (𝟙 A) ≫
        (HomologicalComplex.leftUnitor A).hom) = 0 := by
    rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
      hι, CochainComplex.zero_tensorHom, zero_comp]
  have hR : HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
      (HomologicalComplex.tensorHom (𝟙 A) ε ≫
        (HomologicalComplex.rightUnitor A).hom) = 0 := by
    rw [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
      hι, CochainComplex.tensorHom_zero, zero_comp]
  have hU : HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
      (HomologicalComplex.tensorHom ε ε ≫
        (HomologicalComplex.leftUnitor _).hom ≫ MonObj.one (X := A)) = 0 := by
    rw [← Category.assoc, ← Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom,
      hι, CochainComplex.zero_tensorHom, zero_comp, zero_comp]
  rw [hdec]
  simp only [Preadditive.comp_add, Preadditive.comp_sub, hL, hR, hU,
    add_zero, sub_zero]

/-- Associativity of `redMul` with the pinned `MonObj.mul_assoc` orientation,
via the kernel universal property and base associativity only. No
`TensorCokernel`, split-mono/epi, or iso lifting is used. -/
theorem redMul_assoc
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) :
    HomologicalComplex.tensorHom (redMul ε μbar h) (𝟙 _) ≫ redMul ε μbar h =
      (HomologicalComplex.associator _ _ _).hom ≫
        HomologicalComplex.tensorHom (𝟙 _) (redMul ε μbar h) ≫ redMul ε μbar h := by
  apply Fork.IsLimit.hom_ext (kernelIsKernel ε)
  change HomologicalComplex.tensorHom (redMul ε μbar h) (𝟙 _) ≫ redMul ε μbar h ≫
      augIdealι ε =
    (HomologicalComplex.associator _ _ _).hom ≫
      HomologicalComplex.tensorHom (𝟙 _) (redMul ε μbar h) ≫ redMul ε μbar h ≫
      augIdealι ε
  have hrι : redMul ε μbar h ≫ augIdealι ε =
      HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ μbar :=
    redMul_ι ε μbar h
  have hleg : HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
      MonObj.mul (X := A) =
      HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫ μbar :=
    redMul_leg_transfer ε μbar h
  have hbase : HomologicalComplex.tensorHom (MonObj.mul (X := A)) (𝟙 A) ≫
      MonObj.mul (X := A) =
      (HomologicalComplex.associator A A A).hom ≫
        HomologicalComplex.tensorHom (𝟙 A) (MonObj.mul (X := A)) ≫
          MonObj.mul (X := A) :=
    MonObj.mul_assoc A
  have hnat : HomologicalComplex.tensorHom
      (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε))
      (augIdealι ε) ≫ (HomologicalComplex.associator A A A).hom =
      (HomologicalComplex.associator _ _ _).hom ≫ HomologicalComplex.tensorHom
        (augIdealι ε) (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε)) :=
    associator_naturality _ _ _
  simp only [hrι, ← hleg]
  simp only [← Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
    hrι, ← hleg, Category.id_comp]
  have hsplitL : HomologicalComplex.tensorHom
      (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
        MonObj.mul (X := A)) (augIdealι ε) =
      HomologicalComplex.tensorHom
        (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε))
        (augIdealι ε) ≫
        HomologicalComplex.tensorHom (MonObj.mul (X := A)) (𝟙 A) := by
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
    simp only [Category.comp_id]
  have hsplitR : HomologicalComplex.tensorHom (augIdealι ε)
      (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
        MonObj.mul (X := A)) =
      HomologicalComplex.tensorHom (augIdealι ε)
        (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε)) ≫
        HomologicalComplex.tensorHom (𝟙 A) (MonObj.mul (X := A)) := by
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
    simp only [Category.comp_id]
  calc HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
            MonObj.mul (X := A)) (augIdealι ε) ≫ MonObj.mul (X := A)
      = HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε))
          (augIdealι ε) ≫
          (HomologicalComplex.tensorHom (MonObj.mul (X := A)) (𝟙 A) ≫
            MonObj.mul (X := A)) := by
        rw [hsplitL, Category.assoc]
    _ = HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε))
          (augIdealι ε) ≫
          ((HomologicalComplex.associator A A A).hom ≫
            (HomologicalComplex.tensorHom (𝟙 A) (MonObj.mul (X := A)) ≫
              MonObj.mul (X := A))) := by
        rw [hbase]
    _ = (HomologicalComplex.associator _ _ _).hom ≫
          HomologicalComplex.tensorHom (augIdealι ε)
            (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε)) ≫
          (HomologicalComplex.tensorHom (𝟙 A) (MonObj.mul (X := A)) ≫
            MonObj.mul (X := A)) := by
        rw [← Category.assoc, hnat, Category.assoc]
    _ = (HomologicalComplex.associator _ _ _).hom ≫
          HomologicalComplex.tensorHom (augIdealι ε)
            (HomologicalComplex.tensorHom (augIdealι ε) (augIdealι ε) ≫
              MonObj.mul (X := A)) ≫ MonObj.mul (X := A) := by
        rw [hsplitR, Category.assoc]

/-- Finite left-associated iterate of a candidate reduced multiplication:
`0` is the canonical left unitor out of the degree-one power (not an ill-typed
literal identity); successor tensors the previous iterate on the left with
`𝟙 A` then applies the candidate `μbar`. Uses only the committed
`TensorPowers` interface; no coherence is reproved here. Takes no `IsRedMul`
witness. -/
noncomputable def redMulPowFrom
    (μbar : HomologicalComplex.tensorObj A A ⟶ A) :
    ∀ n, tensorPowObj A (n + 1) ⟶ A
  | 0 => (HomologicalComplex.leftUnitor A).hom
  | n + 1 =>
      HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A) ≫ μbar

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [MonObj A] in
/-- Endpoint computation for the reduced-multiplication iterate: degree `0`
uses the canonical left unitor out of the degree-one tensor power. -/
@[simp]
theorem redMulPowFrom_zero
    (μbar : HomologicalComplex.tensorObj A A ⟶ A) :
    redMulPowFrom μbar 0 = (HomologicalComplex.leftUnitor A).hom :=
  rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [MonObj A] in
/-- Recursive computation for the reduced-multiplication iterate: the successor
tensors the previous iterate on the left with `𝟙 A` then applies `μbar`. -/
@[simp]
theorem redMulPowFrom_succ
    (μbar : HomologicalComplex.tensorObj A A ⟶ A) (n : ℕ) :
    redMulPowFrom μbar (n + 1) =
      HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A) ≫ μbar :=
  rfl

set_option maxHeartbeats 400000 in
-- Distributing `tensorHom` over the `(tensorPowObj_add _ _ _).hom`-composite
-- and closing the final associativity residue by `rfl` needs more than the
-- default 200000 heartbeats of `isDefEq`/`whnf` work through semireducible
-- tensor objects; measured 200000/300000/350000 insufficient, 400000
-- sufficient (statement, indexing, and forward induction are unchanged).
omit [MonObj A] in
/-- Splitting of associative reduced-multiplication iterates: joining the
`(m+1)`- and `(n+1)`-tensor blocks via `(tensorPowObj_add _ _ _).inv` then
evaluating the `(m+1+n)`-iterate equals tensoring the two iterates then
applying `μbar`. This is candidate associativity for an arbitrary associative
`μbar`, not an `IsRedMul` specialization nor filtration multiplicativity. -/
theorem redMulPowFrom_split
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h_assoc : HomologicalComplex.tensorHom μbar (𝟙 A) ≫ μbar =
      (HomologicalComplex.associator A A A).hom ≫
        HomologicalComplex.tensorHom (𝟙 A) μbar ≫ μbar)
    (m n : ℕ) :
    (tensorPowObj_add A (m + 1) (n + 1)).inv ≫
      redMulPowFrom μbar (m + 1 + n) =
      HomologicalComplex.tensorHom
        (redMulPowFrom μbar m) (redMulPowFrom μbar n) ≫ μbar := by
  rw [Iso.inv_comp_eq]
  have hAddGen : ∀ (p q : ℕ), (tensorPowObj_add A p (q + 1)).hom =
      HomologicalComplex.tensorHom (tensorPowObj_add A p q).hom (𝟙 A) ≫
        (HomologicalComplex.associator (tensorPowObj A p)
          (tensorPowObj A q) A).hom := fun p q => rfl
  induction n with
  | zero =>
    change HomologicalComplex.tensorHom (redMulPowFrom μbar m) (𝟙 A) ≫ μbar =
      (tensorPowObj_add A (m + 1) 1).hom ≫
        (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
          (HomologicalComplex.leftUnitor A).hom ≫ μbar)
    have hAddHom : (tensorPowObj_add A (m + 1) 1).hom =
        HomologicalComplex.tensorHom
          (tensorPowObj_add A (m + 1) 0).hom (𝟙 A) ≫
          (HomologicalComplex.associator (tensorPowObj A (m + 1))
            (HomologicalComplex.tensorUnit (ModuleCat R)
              (ComplexShape.up ℤ)) A).hom := hAddGen (m + 1) 0
    have hAdd0 : (tensorPowObj_add A (m + 1) 0).hom =
        (HomologicalComplex.rightUnitor (tensorPowObj A (m + 1))).symm.hom := by
      rw [tensorPowObj_add_zero_right]
      have h1 : (eqToIso (congrArg (tensorPowObj A)
          (Nat.add_zero (m + 1)))).hom = 𝟙 _ := rfl
      rw [h1, Category.id_comp]
    have hSplitY : HomologicalComplex.tensorHom (redMulPowFrom μbar m)
        (HomologicalComplex.leftUnitor A).hom =
        HomologicalComplex.tensorHom (𝟙 (tensorPowObj A (m + 1)))
          (HomologicalComplex.leftUnitor A).hom ≫
          HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (𝟙 A) := by
      have h := HomologicalComplex.tensorHom_comp_tensorHom
        (𝟙 (tensorPowObj A (m + 1))) (redMulPowFrom μbar m)
        (HomologicalComplex.leftUnitor A).hom (𝟙 A)
      rw [Category.id_comp, Category.comp_id] at h
      exact h.symm
    have hTri : (HomologicalComplex.associator (tensorPowObj A (m + 1))
          (HomologicalComplex.tensorUnit (ModuleCat R)
            (ComplexShape.up ℤ)) A).hom ≫
        HomologicalComplex.tensorHom (𝟙 (tensorPowObj A (m + 1)))
          (HomologicalComplex.leftUnitor A).hom =
      HomologicalComplex.tensorHom
        (HomologicalComplex.rightUnitor (tensorPowObj A (m + 1))).hom
        (𝟙 A) :=
      CategoryTheory.MonoidalCategory.triangle _ _
    have hCancel : (HomologicalComplex.rightUnitor
          (tensorPowObj A (m + 1))).symm.hom ≫
        (HomologicalComplex.rightUnitor (tensorPowObj A (m + 1))).hom =
        𝟙 _ :=
      Iso.hom_inv_id _
    have hKey : HomologicalComplex.tensorHom (redMulPowFrom μbar m) (𝟙 A) ≫
        μbar =
        (tensorPowObj_add A (m + 1) 1).hom ≫
          (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (HomologicalComplex.leftUnitor A).hom ≫ μbar) := by
      rw [hAddHom, hAdd0, hSplitY]
      change HomologicalComplex.tensorHom (redMulPowFrom μbar m) (𝟙 A) ≫ μbar =
        (HomologicalComplex.tensorHom
            (HomologicalComplex.rightUnitor (A.tensorPowObj (m + 1))).symm.hom
            (𝟙 A) ≫
          (HomologicalComplex.associator (A.tensorPowObj (m + 1))
            (HomologicalComplex.tensorUnit (ModuleCat R) (ComplexShape.up ℤ)) A).hom) ≫
        (HomologicalComplex.tensorHom (𝟙 (A.tensorPowObj (m + 1)))
          (HomologicalComplex.leftUnitor A).hom ≫
          HomologicalComplex.tensorHom (redMulPowFrom μbar m) (𝟙 A)) ≫ μbar
      rw [Category.assoc, Category.assoc]
      nth_rewrite 2 [← Category.assoc]
      rw [hTri, ← Category.assoc,
        HomologicalComplex.tensorHom_comp_tensorHom, hCancel,
        Category.id_comp, HomologicalComplex.tensorHom_id_id,
        Category.id_comp]
    exact hKey
  | succ n ih =>
    change HomologicalComplex.tensorHom (redMulPowFrom μbar (m + 1 + n)) (𝟙 A) ≫ μbar =
      (tensorPowObj_add A (m + 1) ((n + 1) + 1)).hom ≫
        (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
          (redMulPowFrom μbar (n + 1)) ≫ μbar)
    have hPn : redMulPowFrom μbar (n + 1) =
        HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A) ≫ μbar :=
      rfl
    have hSplit : HomologicalComplex.tensorHom (redMulPowFrom μbar m)
        (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A) ≫ μbar) =
        HomologicalComplex.tensorHom (redMulPowFrom μbar m)
          (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A)) ≫
          HomologicalComplex.tensorHom (𝟙 A) μbar := by
      have h := HomologicalComplex.tensorHom_comp_tensorHom
        (redMulPowFrom μbar m) (𝟙 A)
        (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A)) μbar
      rw [Category.comp_id] at h
      exact h.symm
    have hRight :
        HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (redMulPowFrom μbar (n + 1)) ≫ μbar =
          (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
              (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A)) ≫
            HomologicalComplex.tensorHom (𝟙 A) μbar) ≫ μbar := by
      rw [hPn]
      exact congrArg (· ≫ μbar) hSplit
    have hES := by
      have h := HomologicalComplex.tensorHom_comp_tensorHom
        (tensorPowObj_add A (m + 1) (n + 1)).hom
        (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
          (redMulPowFrom μbar n) ≫ μbar) (𝟙 A) (𝟙 A)
      rw [Category.comp_id] at h
      exact h.symm
    have hE : HomologicalComplex.tensorHom
        (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (redMulPowFrom μbar n) ≫ μbar) (𝟙 A) =
        (HomologicalComplex.tensorHom
            (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
              (redMulPowFrom μbar n)) (𝟙 A) ≫
          HomologicalComplex.tensorHom μbar (𝟙 A)) := by
      have h := HomologicalComplex.tensorHom_comp_tensorHom
        (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
          (redMulPowFrom μbar n)) μbar (𝟙 A) (𝟙 A)
      rw [Category.comp_id] at h
      exact h.symm
    have hSD : HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (redMulPowFrom μbar n) ≫ μbar) (𝟙 A) ≫ μbar =
        (HomologicalComplex.tensorHom
            (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
              (redMulPowFrom μbar n)) (𝟙 A) ≫
          (HomologicalComplex.tensorHom μbar (𝟙 A) ≫ μbar)) := by
      rw [hE]
      simp only [Category.assoc]
    have hNat := CategoryTheory.MonoidalCategory.associator_naturality
      (redMulPowFrom μbar m) (redMulPowFrom μbar n) (𝟙 A)
    have hNat' : HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (redMulPowFrom μbar n)) (𝟙 A) ≫
          (HomologicalComplex.associator A A A).hom =
        (HomologicalComplex.associator (tensorPowObj A (m + 1))
            (tensorPowObj A (n + 1)) A).hom ≫
          HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A)) :=
      hNat
    have hMid : (HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (redMulPowFrom μbar m)
            (redMulPowFrom μbar n)) (𝟙 A) ≫
          (HomologicalComplex.tensorHom μbar (𝟙 A) ≫ μbar)) =
        (HomologicalComplex.associator (tensorPowObj A (m + 1))
            (tensorPowObj A (n + 1)) A).hom ≫
          ((HomologicalComplex.tensorHom (redMulPowFrom μbar m)
              (HomologicalComplex.tensorHom (redMulPowFrom μbar n) (𝟙 A)) ≫
              HomologicalComplex.tensorHom (𝟙 A) μbar) ≫ μbar) := by
      rw [h_assoc]
      simp only [← Category.assoc]
      rw [hNat']
    have hAddHom : (tensorPowObj_add A (m + 1) ((n + 1) + 1)).hom =
        HomologicalComplex.tensorHom
          (tensorPowObj_add A (m + 1) (n + 1)).hom (𝟙 A) ≫
          (HomologicalComplex.associator (tensorPowObj A (m + 1))
            (tensorPowObj A (n + 1)) A).hom :=
      hAddGen (m + 1) (n + 1)
    rw [hRight, ih, hES]
    simp only [Category.assoc]
    rw [hSD, hMid, ← Category.assoc, ← hAddHom]
    simp only [Category.assoc]
    rfl

/-- Stage membership as image membership: `y` lies in stage `n` when it is the
image of some degree-`i` element of the `(n+1)`-st tensor power of the
augmentation ideal under `tensorPowMap ι ≫ redMulPowFrom`. Stage indexing is
kept as `n`, so `F₀ = I`; the coalgebra-side extra offset is deliberately not
copied. -/
def IsInFiltA
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (n : ℕ) (i : ℤ) (y : (augIdeal ε).X i) : Prop :=
  ∃ z : (tensorPowObj (augIdeal ε) (n + 1)).X i,
    ((tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n).f i) z =
      (augIdealι ε).f i y

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [MonObj A] in
/-- Evergreen unfolding for `IsInFiltA`: membership is exactly the stated image
existence. -/
theorem IsInFiltA_iff
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (n : ℕ) (i : ℤ) (y : (augIdeal ε).X i) :
    IsInFiltA ε μbar n i y ↔
      ∃ z : (tensorPowObj (augIdeal ε) (n + 1)).X i,
        ((tensorPowMap (augIdealι ε) (n + 1) ≫ redMulPowFrom μbar n).f i) z =
          (augIdealι ε).f i y :=
  Iff.rfl

omit [MonObj A] in
/-- Every augmentation-ideal element lies in stage zero, via the actual
degree-one tensor-power/unitor naturality route (not a vanishing claim and not
whole-`A` membership). -/
theorem IsInFiltA_zero
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (i : ℤ) (y : (augIdeal ε).X i) :
    IsInFiltA ε μbar 0 i y := by
  unfold IsInFiltA
  refine ⟨((HomologicalComplex.leftUnitor (augIdeal ε)).inv.f i) y, ?_⟩
  simp only [tensorPowMap_succ, tensorPowMap_zero, redMulPowFrom_zero] at ⊢
  change (((𝟙_ (CochainComplex (ModuleCat R) ℤ) ◁ augIdealι ε) ≫
      (λ_ A).hom).f i)
      (((HomologicalComplex.leftUnitor (augIdeal ε)).inv.f i) y) =
    (augIdealι ε).f i y at ⊢
  rw [MonoidalCategory.leftUnitor_naturality] at ⊢
  rw [HomologicalComplex.comp_f] at ⊢
  change ((augIdealι ε).f i)
      (((λ_ (augIdeal ε)).hom.f i)
        (((HomologicalComplex.leftUnitor (augIdeal ε)).inv.f i) y)) =
    (augIdealι ε).f i y at ⊢
  change ((augIdealι ε).f i)
      (((HomologicalComplex.leftUnitor (augIdeal ε)).hom.f i)
        (((HomologicalComplex.leftUnitor (augIdeal ε)).inv.f i) y)) =
    (augIdealι ε).f i y at ⊢
  have hinv : ((HomologicalComplex.leftUnitor (augIdeal ε)).hom.f i)
      (((HomologicalComplex.leftUnitor (augIdeal ε)).inv.f i) y) = y := by
    have h := Iso.inv_hom_id (HomologicalComplex.leftUnitor (augIdeal ε))
    have h2 : (((HomologicalComplex.leftUnitor (augIdeal ε)).inv ≫
        (HomologicalComplex.leftUnitor (augIdeal ε)).hom).f i) y = y := by
      rw [h]
      rfl
    rw [HomologicalComplex.comp_f] at h2
    exact h2
  simp only [hinv]

end CochainComplex
