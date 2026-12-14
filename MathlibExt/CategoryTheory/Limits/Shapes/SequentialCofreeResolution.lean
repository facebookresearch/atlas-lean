/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeDifference
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# A functorial two-term cofree resolution of inverse sequences

For an inverse sequence X, the adjunction unit and the signed difference give the short exact
sequence `0 → X → U(X) → U(X⁺) → 0`. Here U is the existing cofree envelope and X⁺ has coefficient
family 0, X₀, X₁, … . At stage n, the difference sends a finite tuple y to the tuple with
coordinates `0, y₀ − t₀ y₁, …, yₙ₋₁ − tₙ₋₁ yₙ`.

For z in the target finite product, a section is given by the finite backward recursion
`yₙ = 0`, `yᵢ = zᵢ₊₁ + tᵢ yᵢ₊₁`. This is a section in C at each stage. The sequence itself is
functorial in X; no section in the category of inverse sequences is used. Finite products
suffice for the construction and short exactness.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe u v

variable (C : Type u) [Category.{v} C] [Abelian C] [HasFiniteProducts C]

/-- Finite backward recursion solving the adjacent difference equations, with last value zero. -/
def sequentialCofreeBackwardCoordinate (X : ℕᵒᵖ ⥤ C) (n : ℕ)
    (i : Fin (n + 1)) : sequentialCofreeShiftProduct C X n ⟶ X.obj (op i.val) :=
  Fin.reverseInduction
    (motive := fun i : Fin (n + 1) =>
      sequentialCofreeShiftProduct C X n ⟶ X.obj (op i.val))
    (0 : sequentialCofreeShiftProduct C X n ⟶ X.obj (op n))
    (fun j y => Pi.π _ j.succ + y ≫ X.map (homOfLE (Nat.le_succ j.val)).op) i

/-- The last coordinate of the backward solution is zero. -/
@[simp]
theorem sequentialCofreeBackwardCoordinate_last (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeBackwardCoordinate C X n (Fin.last n) = 0 := by
  simp only [sequentialCofreeBackwardCoordinate, Fin.reverseInduction_last]

/-- The backward solution at i is zᵢ₊₁ + tᵢ yᵢ₊₁. -/
theorem sequentialCofreeBackwardCoordinate_castSucc (X : ℕᵒᵖ ⥤ C) (n : ℕ) (i : Fin n) :
    sequentialCofreeBackwardCoordinate C X n i.castSucc =
      Pi.π _ i.succ + sequentialCofreeBackwardCoordinate C X n i.succ ≫
        X.map (homOfLE (Nat.le_succ i.val)).op := by
  simp only [sequentialCofreeBackwardCoordinate, Fin.reverseInduction_castSucc]

/-- The finite backward solution assembled by the product universal property. -/
def sequentialCofreeDifferenceMatrixSection (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeShiftProduct C X n ⟶ sequentialCofreeProduct C X n :=
  Pi.lift (sequentialCofreeBackwardCoordinate C X n)

/-- Every coordinate of the finite section is the backward recursive coordinate. -/
@[reassoc (attr := simp)]
theorem sequentialCofreeDifferenceMatrixSection_π (X : ℕᵒᵖ ⥤ C) (n : ℕ)
    (i : Fin (n + 1)) :
    sequentialCofreeDifferenceMatrixSection C X n ≫ Pi.π _ i =
      sequentialCofreeBackwardCoordinate C X n i :=
  Pi.lift_comp_π _ _

/-- The finite backward solution is a right inverse to the signed difference matrix. -/
@[reassoc]
theorem sequentialCofreeDifferenceMatrixSection_difference (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeDifferenceMatrixSection C X n ≫
      sequentialCofreeDifferenceMatrix C X n = 𝟙 (sequentialCofreeShiftProduct C X n) := by
  apply Pi.hom_ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (isZero_zero C).eq_of_tgt _ _
  · simp only [Category.assoc, sequentialCofreeDifferenceMatrix_π_succ,
      Preadditive.comp_sub, sequentialCofreeDifferenceMatrixSection_π,
      sequentialCofreeDifferenceMatrixSection_π_assoc, Category.id_comp]
    rw [sequentialCofreeBackwardCoordinate_castSucc, add_sub_cancel_right]

/-- The backward section transported to the two cofree values at stage n. -/
def sequentialCofreeDifferenceStageSection (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((sequentialCofreeSecondFunctor C).obj X).obj (op n) ⟶
      ((sequentialCofreeFunctor C).obj X).obj (op n) :=
  (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).hom ≫
    sequentialCofreeDifferenceMatrixSection C X n ≫ (sequentialCofreePrefixIso C X n).inv

/-- Every stage difference is split epic by the transported finite backward solution. -/
def sequentialCofreeDifferenceStageSplitEpi (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    SplitEpi (sequentialCofreeDifferenceStage C X n) where
  section_ := sequentialCofreeDifferenceStageSection C X n
  id := by
    simp only [sequentialCofreeDifferenceStageSection, sequentialCofreeDifferenceStage,
      Category.assoc, Iso.inv_hom_id_assoc,
      sequentialCofreeDifferenceMatrixSection_difference_assoc,
      Category.id_comp, Iso.hom_inv_id]

/-- A finite tuple killed by the difference is determined by its last coordinate. -/
theorem sequentialCofreeDifferenceMatrix_kernel_factor (X : ℕᵒᵖ ⥤ C) (n : ℕ)
    {Z : C} (f : Z ⟶ sequentialCofreeProduct C X n)
    (hf : f ≫ sequentialCofreeDifferenceMatrix C X n = 0) :
    (f ≫ Pi.π _ (Fin.last n)) ≫ sequentialCofreeUnitMatrix C X n = f := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, sequentialCofreeUnitMatrix, Pi.lift_comp_π]
  refine Fin.reverseInduction ?_ (fun i hi => ?_) j
  · have h : (homOfLE (Nat.le_of_lt_succ (Fin.last n).isLt)).op = 𝟙 (op n) :=
      Subsingleton.elim _ _
    rw [h, X.map_id, Category.comp_id]
  · have h := congrArg (fun k => k ≫ Pi.π
      (fun j : Fin (n + 1) => sequentialCofreeShiftObj C X j.val) i.succ) hf
    simp only [Category.assoc, sequentialCofreeDifferenceMatrix_π_succ,
      Preadditive.comp_sub, zero_comp] at h
    have he := sub_eq_zero.mp h
    calc
      _ = ((f ≫ Pi.π _ (Fin.last n)) ≫
          X.map (homOfLE (Nat.le_of_lt_succ i.succ.isLt)).op) ≫
            X.map (homOfLE (Nat.le_succ i.val)).op := by
        simp only [Category.assoc, sequentialCofreeOriginalMap_step]
      _ = (f ≫ Pi.π _ i.succ) ≫ X.map (homOfLE (Nat.le_succ i.val)).op := by
        simpa only [Category.assoc] using
          congrArg (fun k => k ≫ X.map (homOfLE (Nat.le_succ i.val)).op) hi
      _ = _ := by simpa only [Category.assoc] using he.symm

/-- The original last-coordinate retraction of the cofree unit at stage n. -/
abbrev sequentialCofreeStageRetraction (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((sequentialCofreeFunctor C).obj X).obj (op n) ⟶ X.obj (op n) :=
  (sequentialCofreePrefixIso C X n).hom ≫ Pi.π _ (Fin.last n)

/-- The stage kernel factorization uses the original last-coordinate retraction. -/
theorem sequentialCofreeDifferenceStage_kernel_factor (X : ℕᵒᵖ ⥤ C) (n : ℕ)
    {Z : C} (f : Z ⟶ ((sequentialCofreeFunctor C).obj X).obj (op n))
    (hf : f ≫ sequentialCofreeDifferenceStage C X n = 0) :
    (f ≫ sequentialCofreeStageRetraction C X n) ≫
        ((sequentialCofreeUnit C).app X).app (op n) = f := by
  have h := congrArg (fun k => k ≫
    (sequentialCofreePrefixIso C (sequentialCofreeShift C X) n).hom) hf
  have hm : (f ≫ (sequentialCofreePrefixIso C X n).hom) ≫
      sequentialCofreeDifferenceMatrix C X n = 0 := by
    simpa only [sequentialCofreeDifferenceStage, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, zero_comp] using h
  apply (cancel_mono (sequentialCofreePrefixIso C X n).hom).1
  simpa only [sequentialCofreeStageRetraction, Category.assoc,
    sequentialCofreeUnit_stage_hom] using
    sequentialCofreeDifferenceMatrix_kernel_factor C X n
      (f ≫ (sequentialCofreePrefixIso C X n).hom) hm

/-- A morphism of inverse sequences killed by the difference lifts through the original unit. -/
def sequentialCofreeKernelLift (X : ℕᵒᵖ ⥤ C) {Z : ℕᵒᵖ ⥤ C}
    (f : Z ⟶ (sequentialCofreeFunctor C).obj X)
    (hf : f ≫ sequentialCofreeDifference C X = 0) : Z ⟶ X :=
  NatTrans.ofOpSequence (fun n => f.app (op n) ≫ sequentialCofreeStageRetraction C X n)
    (fun n => by
      have hn := sequentialCofreeDifferenceStage_kernel_factor C X n (f.app (op n))
        (by simpa only [NatTrans.comp_app] using congr_app hf (op n))
      have hn₁ := sequentialCofreeDifferenceStage_kernel_factor C X (n + 1)
        (f.app (op (n + 1)))
        (by simpa only [NatTrans.comp_app] using congr_app hf (op (n + 1)))
      apply (cancel_mono (((sequentialCofreeUnit C).app X).app (op n))).1
      calc
        _ = Z.map (homOfLE (Nat.le_succ n)).op ≫ f.app (op n) := by
          rw [Category.assoc, hn]
        _ = f.app (op (n + 1)) ≫
          ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op :=
          f.naturality _
        _ = (f.app (op (n + 1)) ≫ sequentialCofreeStageRetraction C X (n + 1)) ≫
          (((sequentialCofreeUnit C).app X).app (op (n + 1)) ≫
            ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op) := by
          simpa only [Category.assoc] using
            (congrArg (fun k => k ≫ ((sequentialCofreeFunctor C).obj X).map
              (homOfLE (Nat.le_succ n)).op) hn₁).symm
        _ = _ := by simp only [Category.assoc, ← ((sequentialCofreeUnit C).app X).naturality])

/-- The kernel lift followed by the unit is the given cofree morphism. -/
@[reassoc]
theorem sequentialCofreeKernelLift_unit (X : ℕᵒᵖ ⥤ C) {Z : ℕᵒᵖ ⥤ C}
    (f : Z ⟶ (sequentialCofreeFunctor C).obj X)
    (hf : f ≫ sequentialCofreeDifference C X = 0) :
    sequentialCofreeKernelLift C X f hf ≫ (sequentialCofreeUnit C).app X = f := by
  ext ⟨n⟩
  exact sequentialCofreeDifferenceStage_kernel_factor C X n (f.app (op n))
    (by simpa only [NatTrans.comp_app] using congr_app hf (op n))

/-- The original adjunction unit is the kernel of the functorial cofree difference. -/
def sequentialCofreeUnitIsKernel (X : ℕᵒᵖ ⥤ C) :
    IsLimit (KernelFork.ofι ((sequentialCofreeUnit C).app X)
      (sequentialCofreeUnit_difference C X)) :=
  KernelFork.IsLimit.ofι' ((sequentialCofreeUnit C).app X)
    (sequentialCofreeUnit_difference C X)
    (fun f hf => ⟨sequentialCofreeKernelLift C X f hf, sequentialCofreeKernelLift_unit C X f hf⟩)

/-- The difference is epic in the category of inverse sequences because each component is split
epic. -/
instance sequentialCofreeDifference_epi (X : ℕᵒᵖ ⥤ C) :
    Epi (sequentialCofreeDifference C X) := by
  apply NatTrans.epi_of_epi_app
  rintro ⟨n⟩
  exact (sequentialCofreeDifferenceStageSplitEpi C X n).epi

/-- The unit and the signed difference form the canonical two-term cofree short complex. -/
def sequentialCofreeResolution (X : ℕᵒᵖ ⥤ C) : ShortComplex (ℕᵒᵖ ⥤ C) :=
  ShortComplex.mk ((sequentialCofreeUnit C).app X) (sequentialCofreeDifference C X)
    (sequentialCofreeUnit_difference C X)

/-- The canonical cofree resolution is short exact in the category of inverse sequences. -/
theorem sequentialCofreeResolution_shortExact (X : ℕᵒᵖ ⥤ C) :
    (sequentialCofreeResolution C X).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (sequentialCofreeUnitIsKernel C X)
  mono_f := inferInstanceAs (Mono ((sequentialCofreeUnit C).app X))
  epi_g := inferInstanceAs (Epi (sequentialCofreeDifference C X))

/-- Every morphism of inverse sequences induces a morphism of their canonical cofree resolutions.
-/
def sequentialCofreeResolutionFunctor : (ℕᵒᵖ ⥤ C) ⥤ ShortComplex (ℕᵒᵖ ⥤ C) where
  obj := sequentialCofreeResolution C
  map α :=
    { τ₁ := α
      τ₂ := (sequentialCofreeFunctor C).map α
      τ₃ := (sequentialCofreeSecondFunctor C).map α
      comm₁₂ := (sequentialCofreeUnit C).naturality α
      comm₂₃ := sequentialCofreeDifference_naturality C α }
  map_id X := by ext <;> simp
  map_comp α β := by ext <;> simp

end CategoryTheory.Limits
