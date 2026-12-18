/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwistingConvolutionDefectHomotopy
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic

/-!
# Coefficient convolution defects on native Hom-complex homology

For closed cochains of degrees `m` and `n`, the coefficient convolution
defect is closed in degree `m+n`. Replacing either factor by a boundary
changes its defect by an explicit boundary. The right-factor witness has
phase `(-1)^m`. These witnesses give an integer-bilinear pairing on the
actual homology of the native linear Hom complexes, in every integer degree.

The class maps use the native short-complex kernel and cokernel model and
its canonical homology isomorphism. The coefficient map is an arbitrary
map of complexes; its multiplicativity is not assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomComplex.Cochain MonoidalCategory

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]
  {C A B : CochainComplex (ModuleCat.{v} R) ℤ}
variable [∀ (X Y : GradedObject ℤ (ModuleCat.{v} R)), GradedObject.HasTensor X Y]
  [∀ (X : ModuleCat.{v} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{v} R))
    ((curriedTensor (ModuleCat.{v} R)).obj X)]
  [∀ (X : ModuleCat.{v} R), PreservesColimit (Functor.empty.{0} (ModuleCat.{v} R))
    ((curriedTensor (ModuleCat.{v} R)).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ (ModuleCat.{v} R)),
    GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat.{v} R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat.{v} R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [ComonObj C] [MonObj A] [MonObj B]

private theorem conv_closed {X : CochainComplex (ModuleCat.{v} R) ℤ} [MonObj X]
    {m n : ℤ} (f : HomComplex.Cochain C X m) (g : HomComplex.Cochain C X n)
    (hf : HomComplex.δ m (m + 1) f = 0) (hg : HomComplex.δ n (n + 1) g = 0) :
    HomComplex.δ (m + n) (m + n + 1) (conv f g) = 0 := by
  rw [conv_leibniz]
  simp only [hf, hg, HomComplex.Cochain.tensor_zero_left,
    HomComplex.Cochain.tensor_zero_right, HomComplex.Cochain.comp_zero,
    HomComplex.Cochain.zero_comp, smul_zero, add_zero]

/-- Arbitrary coefficient maps give closed defects on two closed homogeneous inputs. -/
theorem coefficientConvolutionDefect_closed (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (hf : HomComplex.δ m (m + 1) f = 0) (hg : HomComplex.δ n (n + 1) g = 0) :
    HomComplex.δ (m + n) (m + n + 1) (coefficientConvolutionDefect φ f g) = 0 := by
  have hf' : HomComplex.δ m (m + 1) (sourceTargetMap (𝟙 C) φ f) = 0 := by
    simp only [← sourceTargetMap_δ, hf, map_zero]
  have hg' : HomComplex.δ n (n + 1) (sourceTargetMap (𝟙 C) φ g) = 0 := by
    simp only [← sourceTargetMap_δ, hg, map_zero]
  simp only [coefficientConvolutionDefect, HomComplex.δ_sub,
    conv_closed _ _ hf' hg', ← sourceTargetMap_δ, conv_closed f g hf hg, map_zero, sub_self]

private theorem conv_boundary_left {X : CochainComplex (ModuleCat.{v} R) ℤ} [MonObj X]
    {m n : ℤ} (h : HomComplex.Cochain C X m) (g : HomComplex.Cochain C X n)
    (hg : HomComplex.δ n (n + 1) g = 0) :
    HomComplex.δ (m + n) ((m + 1) + n) (conv h g) = conv (HomComplex.δ m (m + 1) h) g := by
  have e := conv_leibniz h g
  rw [show m + n + 1 = (m + 1) + n by omega] at e
  simpa only [conv, hg, HomComplex.Cochain.tensor_zero_right,
    HomComplex.Cochain.comp_zero, HomComplex.Cochain.zero_comp, smul_zero, add_zero] using e

private theorem conv_boundary_right {X : CochainComplex (ModuleCat.{v} R) ℤ} [MonObj X]
    {m n : ℤ} (f : HomComplex.Cochain C X m) (h : HomComplex.Cochain C X n)
    (hf : HomComplex.δ m (m + 1) f = 0) :
    HomComplex.δ (m + n) (m + (n + 1)) (conv f h) =
      m.negOnePow • conv f (HomComplex.δ n (n + 1) h) := by
  have e := conv_leibniz f h
  rw [show m + n + 1 = m + (n + 1) by omega] at e
  simpa only [conv, hf, HomComplex.Cochain.tensor_zero_left,
    HomComplex.Cochain.comp_zero, HomComplex.Cochain.zero_comp, zero_add] using e

/-- A boundary in the first factor has the displayed defect boundary witness. -/
theorem coefficientConvolutionDefect_boundary_left (φ : A ⟶ B) {m n : ℤ}
    (h : HomComplex.Cochain C A m) (g : HomComplex.Cochain C A n)
    (hg : HomComplex.δ n (n + 1) g = 0) :
    HomComplex.δ (m + n) ((m + 1) + n) (coefficientConvolutionDefect φ h g) =
      coefficientConvolutionDefect φ (HomComplex.δ m (m + 1) h) g := by
  have hg' : HomComplex.δ n (n + 1) (sourceTargetMap (𝟙 C) φ g) = 0 := by
    simp only [← sourceTargetMap_δ, hg, map_zero]
  simp only [coefficientConvolutionDefect, HomComplex.δ_sub,
    conv_boundary_left _ _ hg', ← sourceTargetMap_δ, conv_boundary_left h g hg]

/-- A boundary in the second factor has the witness with phase `(-1)^m`. -/
theorem coefficientConvolutionDefect_boundary_right (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cochain C A m) (h : HomComplex.Cochain C A n)
    (hf : HomComplex.δ m (m + 1) f = 0) :
    coefficientConvolutionDefect φ f (HomComplex.δ n (n + 1) h) =
      HomComplex.δ (m + n) (m + (n + 1)) (m.negOnePow • coefficientConvolutionDefect φ f h) := by
  have hf' : HomComplex.δ m (m + 1) (sourceTargetMap (𝟙 C) φ f) = 0 := by
    simp only [← sourceTargetMap_δ, hf, map_zero]
  rcases Int.units_eq_one_or m.negOnePow with hs | hs
  all_goals
    simp only [coefficientConvolutionDefect, hs, Units.neg_smul, one_smul,
      HomComplex.δ_neg, HomComplex.δ_sub, conv_boundary_right _ _ hf',
      ← sourceTargetMap_δ, conv_boundary_right f h hf, hs, map_neg]
  all_goals abel

private abbrev sc (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  (linearHomComplex ℤ C X).sc' (i - 1) i (i + 1)
private abbrev cycles (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  (sc (C := C) X i).g.hom.ker
private abbrev boundaries (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  (sc (C := C) X i).moduleCatToCycles.range
private abbrev model (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :=
  (sc (C := C) X i).moduleCatLeftHomologyData.H
private def modelIso (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (linearHomComplex ℤ C X).homology i ≅ model (C := C) X i :=
  (linearHomComplex ℤ C X).homologyIsoSc' (i - 1) i (i + 1)
    (CochainComplex.prev ℤ i) (CochainComplex.next ℤ i) ≪≫ (sc X i).moduleCatHomologyIso

private def regrade {X : CochainComplex (ModuleCat.{v} R) ℤ} {a b : ℤ} (h : a = b)
    (z : HomComplex.Cochain C X a) : HomComplex.Cochain C X b := h ▸ z
private theorem regrade_delta {X : CochainComplex (ModuleCat.{v} R) ℤ} {a b c d : ℤ}
    (ha : a = c) (hb : b = d) (z : HomComplex.Cochain C X a) :
    regrade hb (HomComplex.δ a b z) = HomComplex.δ c d (regrade ha z) := by
  subst c; subst d; rfl

private def cycleDefect (φ : A ⟶ B) {m n : ℤ}
    (f : cycles (C := C) A m) (g : cycles (C := C) A n) : cycles (C := C) B (m + n) := by
  exact ⟨coefficientConvolutionDefect φ f.1 g.1,
    coefficientConvolutionDefect_closed φ f.1 g.1 f.2 g.2⟩

private theorem class_boundary_left (φ : A ⟶ B) (m n : ℤ)
    (h : HomComplex.Cochain C A (m - 1)) (g : cycles (C := C) A n) :
    (boundaries (C := C) B (m + n)).mkQ
      (cycleDefect φ ((sc A m).moduleCatToCycles h) g) = 0 := by
  apply Submodule.Quotient.mk_eq_zero.mpr
  let z := regrade (show m - 1 + n = m + n - 1 by omega)
    (coefficientConvolutionDefect φ h g.1)
  refine ⟨z, Subtype.ext ?_⟩
  have e := coefficientConvolutionDefect_boundary_left φ h g.1 g.2
  simp only [sub_add_cancel] at e
  exact (regrade_delta (show m - 1 + n = m + n - 1 by omega) rfl
    (coefficientConvolutionDefect φ h g.1)).symm.trans e

private theorem class_boundary_right (φ : A ⟶ B) (m n : ℤ)
    (f : cycles (C := C) A m) (h : HomComplex.Cochain C A (n - 1)) :
    (boundaries (C := C) B (m + n)).mkQ
      (cycleDefect φ f ((sc A n).moduleCatToCycles h)) = 0 := by
  apply Submodule.Quotient.mk_eq_zero.mpr
  let z := regrade (show m + (n - 1) = m + n - 1 by omega)
    (m.negOnePow • coefficientConvolutionDefect φ f.1 h)
  refine ⟨z, Subtype.ext ?_⟩
  have e := coefficientConvolutionDefect_boundary_right φ f.1 h f.2
  simp only [sub_add_cancel] at e
  exact (regrade_delta (show m + (n - 1) = m + n - 1 by omega) rfl
    (m.negOnePow • coefficientConvolutionDefect φ f.1 h)).symm.trans e.symm

private def cyclePairing (φ : A ⟶ B) (m n : ℤ) :
    cycles (C := C) A m →ₗ[ℤ] cycles (C := C) A n →ₗ[ℤ] model (C := C) B (m + n) := by
  exact
    ({ toFun := fun f =>
        ({ toFun := fun g => (boundaries B (m + n)).mkQ (cycleDefect φ f g)
           map_zero' := by
             have h : cycleDefect φ f (0 : cycles (C := C) A n) = 0 :=
               Subtype.ext (coefficientConvolutionDefect_zero_right φ f.1)
             rw [h, map_zero]
           map_add' := fun g h => by
             rw [← map_add]
             apply congrArg (boundaries B (m + n)).mkQ
             exact Subtype.ext (coefficientConvolutionDefect_add_right φ f.1 g.1 h.1) } :
          cycles A n →+ model B (m + n)).toIntLinearMap
       map_zero' := by
         ext g
         have h : cycleDefect φ (0 : cycles (C := C) A m) g = 0 :=
           Subtype.ext (coefficientConvolutionDefect_zero_left φ g.1)
         change (boundaries B (m + n)).mkQ (cycleDefect φ 0 g) = 0
         rw [h, map_zero]
       map_add' := fun f h => by
         ext g
         change (boundaries B (m + n)).mkQ (cycleDefect φ (f + h) g) =
           (boundaries B (m + n)).mkQ (cycleDefect φ f g) +
             (boundaries B (m + n)).mkQ (cycleDefect φ h g)
         rw [← map_add]
         apply congrArg (boundaries B (m + n)).mkQ
         exact Subtype.ext (coefficientConvolutionDefect_add_left φ f.1 h.1 g.1) } :
      cycles A m →+ cycles A n →ₗ[ℤ] model B (m + n)).toIntLinearMap

private def quotientPairing (φ : A ⟶ B) (m n : ℤ) :
    model (C := C) A m →ₗ[ℤ] model (C := C) A n →ₗ[ℤ] model (C := C) B (m + n) := by
  let L : cycles A m →ₗ[ℤ] model A n →ₗ[ℤ] model B (m + n) :=
    ({ toFun := fun f => (boundaries A n).liftQ (cyclePairing φ m n f) (by
         rintro _ ⟨h, rfl⟩; exact class_boundary_right φ m n f h)
       map_zero' := by
         apply LinearMap.ext
         rintro ⟨g⟩
         simp only [Submodule.liftQ_apply, map_zero, LinearMap.zero_apply]
       map_add' := fun f h => by
         apply LinearMap.ext
         rintro ⟨g⟩
         simp only [Submodule.liftQ_apply, map_add, LinearMap.add_apply] } :
      cycles A m →+ model A n →ₗ[ℤ] model B (m + n)).toIntLinearMap
  exact (boundaries A m).liftQ L (by
    rintro _ ⟨h, rfl⟩
    apply LinearMap.ext
    rintro ⟨g⟩
    exact class_boundary_left φ m n h g)

private theorem quotientPairing_apply (φ : A ⟶ B) (m n : ℤ)
    (f : cycles (C := C) A m) (g : cycles (C := C) A n) :
    quotientPairing φ m n ((boundaries A m).mkQ f) ((boundaries A n).mkQ g) =
      (boundaries B (m + n)).mkQ (cycleDefect φ f g) := rfl

private theorem model_hom_inv (X : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)
    (x : model (C := C) X i) : (modelIso X i).hom ((modelIso X i).inv x) = x := by
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
    congrArg (fun f : model (C := C) X i ⟶ model (C := C) X i => f x)
      (modelIso (C := C) X i).inv_hom_id

/-- The original native homology class of a homogeneous Hom-complex cocycle. -/
def homComplexClass {X : CochainComplex (ModuleCat.{v} R) ℤ} {i : ℤ}
    (f : HomComplex.Cocycle C X i) : (linearHomComplex ℤ C X).homology i := by
  exact (modelIso X i).inv ((boundaries X i).mkQ ⟨f.1, f.2⟩)

/-- The integer-bilinear graded defect pairing on actual native Hom-complex homology. -/
def coefficientConvolutionDefectHomology (φ : A ⟶ B) (m n : ℤ) :
    (linearHomComplex ℤ C A).homology m →ₗ[ℤ]
      (linearHomComplex ℤ C A).homology n →ₗ[ℤ] (linearHomComplex ℤ C B).homology (m + n) := by
  exact
    ({ toFun := fun x => (modelIso B (m + n)).inv.hom.comp
        ((quotientPairing φ m n ((modelIso A m).hom x)).comp (modelIso A n).hom.hom)
       map_zero' := by ext y; simp
       map_add' := fun x y => by ext z; simp } :
      (linearHomComplex ℤ C A).homology m →+
        (linearHomComplex ℤ C A).homology n →ₗ[ℤ]
          (linearHomComplex ℤ C B).homology (m + n)).toIntLinearMap

/-- On native cocycle representatives the pairing is the class of the original defect. -/
theorem coefficientConvolutionDefectHomology_apply (φ : A ⟶ B) {m n : ℤ}
    (f : HomComplex.Cocycle C A m) (g : HomComplex.Cocycle C A n) :
    coefficientConvolutionDefectHomology φ m n (homComplexClass f) (homComplexClass g) =
      homComplexClass (HomComplex.Cocycle.mk (coefficientConvolutionDefect φ f.1 g.1)
        (m + n + 1) rfl (coefficientConvolutionDefect_closed φ f.1 g.1 f.2 g.2)) := by
  change (modelIso B (m + n)).inv
      (quotientPairing φ m n ((modelIso A m).hom ((modelIso A m).inv
        ((boundaries A m).mkQ ⟨f.1, f.2⟩))) ((modelIso A n).hom ((modelIso A n).inv
          ((boundaries A n).mkQ ⟨g.1, g.2⟩)))) = _
  rw [model_hom_inv, model_hom_inv, quotientPairing_apply]
  rfl

end CochainComplex
