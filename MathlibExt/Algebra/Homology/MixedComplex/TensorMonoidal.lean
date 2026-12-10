/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.TensorFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Monoidal coherence of native mixed tensor products

The associator and unitors are the original chain-complex isomorphisms.
Their mixed squares are proved on original tensor summands. The faithful
underlying functor then lifts the native pentagon and triangle.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ X : C, ((curriedTensor C).obj X).Additive]
  [∀ X Y : GradedObject ℕ C, GradedObject.HasTensor X Y]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X Y Z W : GradedObject ℕ C, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

@[simp] theorem tensorSign_add (p q : ℕ) : tensorSign (p + q) = tensorSign p * tensorSign q :=
  pow_add _ _ _

@[simp] theorem tensor_units_smul_whiskerRight {X Y : C} (a : ℤˣ) (f : X ⟶ Y) (Z : C) :
    (a • f) ▷ Z = a • (f ▷ Z) :=
  Functor.map_units_smul ((curriedTensor C).flip.obj Z) a f

@[simp] theorem tensor_whiskerLeft_units_smul (X : C) {Y Z : C} (a : ℤˣ) (f : Y ⟶ Z) :
    X ◁ (a • f) = a • (X ◁ f) :=
  Functor.map_units_smul ((curriedTensor C).obj X) a f

section TripleComponents

variable (M N P : MixedComplex C)

/-- The original left-associated triple inclusion. -/
abbrev tensorTripleιLeft (p q r n : ℕ) (h : p + q + r = n) :
    (M.underlying.X p ⊗ N.underlying.X q) ⊗ P.underlying.X r ⟶
      (tensorObj (tensorObj M N) P).underlying.X n :=
  HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C)
    M.underlying N.underlying P.underlying (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q r n h

/-- The original right-associated triple inclusion. -/
abbrev tensorTripleιRight (p q r n : ℕ) (h : p + q + r = n) :
    M.underlying.X p ⊗ (N.underlying.X q ⊗ P.underlying.X r) ⟶
      (tensorObj M (tensorObj N P)).underlying.X n :=
  HomologicalComplex.mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C)
    M.underlying N.underlying P.underlying (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q r n h

theorem tensorTripleιLeft_eq (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιLeft M N P p q r n h =
      (HomologicalComplex.ιTensorObj M.underlying N.underlying p q (p + q) rfl ▷ P.underlying.X r) ≫
        HomologicalComplex.ιTensorObj (tensorObj M N).underlying P.underlying (p + q) r n h :=
  HomologicalComplex.mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C)
    M.underlying N.underlying P.underlying (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) p q r (p + q) n rfl h

theorem tensorTripleιRight_eq (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιRight M N P p q r n h =
      (M.underlying.X p ◁ HomologicalComplex.ιTensorObj N.underlying P.underlying q r (q + r) rfl) ≫
        HomologicalComplex.ιTensorObj M.underlying (tensorObj N P).underlying p (q + r) n (by omega) := by
  apply HomologicalComplex.mapBifunctor₂₃.ι_eq

/-- Flatten the left triple inclusion at any equal intermediate degree.
This keeps the non-definitional Nat reassociation out of operator proofs. -/
theorem tensorTripleιLeft_eq_index (p q r k n : ℕ) (hk : p + q = k) (hn : k + r = n) :
    tensorTripleιLeft M N P p q r n (by omega) =
      (HomologicalComplex.ιTensorObj M.underlying N.underlying p q k hk ▷ P.underlying.X r) ≫
        HomologicalComplex.ιTensorObj (tensorObj M N).underlying P.underlying k r n hn :=
  HomologicalComplex.mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C)
    M.underlying N.underlying P.underlying (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) p q r k n hk hn

/-- Flatten the right triple inclusion at the actual intermediate tensor
degree, including the shifted degrees occurring in B. -/
theorem tensorTripleιRight_eq_index (p q r k n : ℕ) (hk : q + r = k) (hn : p + k = n) :
    tensorTripleιRight M N P p q r n (by omega) =
      (M.underlying.X p ◁ HomologicalComplex.ιTensorObj N.underlying P.underlying q r k hk) ≫
        HomologicalComplex.ιTensorObj M.underlying (tensorObj N P).underlying p k n hn := by
  apply HomologicalComplex.mapBifunctor₂₃.ι_eq

/-- Three genuine operator terms on the left-associated native summands. -/
@[reassoc]
theorem tensorTripleιLeft_B (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιLeft M N P p q r n h ≫ (tensorObj (tensorObj M N) P).B n =
      ((M.B p ▷ N.underlying.X q) ▷ P.underlying.X r) ≫
          tensorTripleιLeft M N P (p + 1) q r (n + 1) (by omega) +
        tensorSign p • (((M.underlying.X p ◁ N.B q) ▷ P.underlying.X r) ≫
          tensorTripleιLeft M N P p (q + 1) r (n + 1) (by omega)) +
        tensorSign (p + q) • (((M.underlying.X p ⊗ N.underlying.X q) ◁ P.B r) ≫
          tensorTripleιLeft M N P p q (r + 1) (n + 1) (by omega)) := by
  rw [tensorTripleιLeft_eq, assoc, tensorObj_B_ι]
  rw [tensorTripleιLeft_eq_index M N P (p + 1) q r (p + q + 1) (n + 1) (by omega) (by omega),
    tensorTripleιLeft_eq_index M N P p (q + 1) r (p + q + 1) (n + 1) (by omega) (by omega),
    tensorTripleιLeft_eq_index M N P p q (r + 1) (p + q) (n + 1) rfl (by omega)]
  simp only [comp_add, Linear.comp_units_smul, ← comp_whiskerRight_assoc,
    tensorObj_B_ι, add_whiskerRight, tensor_units_smul_whiskerRight,
    add_comp, Linear.units_smul_comp, assoc]
  rw [whisker_exchange_assoc]
  abel

/-- The right-associated native summands have the same three coefficients:
`1`, `(-1)^p`, and `(-1)^(p+q)`. -/
@[reassoc]
theorem tensorTripleιRight_B (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιRight M N P p q r n h ≫ (tensorObj M (tensorObj N P)).B n =
      (M.B p ▷ (N.underlying.X q ⊗ P.underlying.X r)) ≫
          tensorTripleιRight M N P (p + 1) q r (n + 1) (by omega) +
        tensorSign p • ((M.underlying.X p ◁ (N.B q ▷ P.underlying.X r)) ≫
          tensorTripleιRight M N P p (q + 1) r (n + 1) (by omega)) +
        tensorSign (p + q) • ((M.underlying.X p ◁ (N.underlying.X q ◁ P.B r)) ≫
          tensorTripleιRight M N P p q (r + 1) (n + 1) (by omega)) := by
  rw [tensorTripleιRight_eq, assoc, tensorObj_B_ι]
  rw [tensorTripleιRight_eq_index M N P (p + 1) q r (q + r) (n + 1) rfl (by omega),
    tensorTripleιRight_eq_index M N P p (q + 1) r (q + r + 1) (n + 1) (by omega) (by omega),
    tensorTripleιRight_eq_index M N P p q (r + 1) (q + r + 1) (n + 1) (by omega) (by omega)]
  simp only [comp_add, Linear.comp_units_smul, ← whiskerLeft_comp_assoc,
    tensorObj_B_ι, whiskerLeft_add, tensor_whiskerLeft_units_smul,
    add_comp, Linear.units_smul_comp, assoc,
    smul_add, smul_smul, tensorSign_add]
  rw [← whisker_exchange_assoc]
  abel

/-- The native associator identifies the actual left and right summands. -/
@[reassoc]
theorem tensorTripleι_associator (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιLeft M N P p q r n h ≫
        (HomologicalComplex.associator M.underlying N.underlying P.underlying).hom.f n =
      (α_ (M.underlying.X p) (N.underlying.X q) (P.underlying.X r)).hom ≫
        tensorTripleιRight M N P p q r n h := by
  apply HomologicalComplex.ι_mapBifunctorAssociatorX_hom

/-- The original native associator commutes with the earned mixed operators. -/
theorem tensorAssociator_comm_B (n : ℕ) :
    (HomologicalComplex.associator M.underlying N.underlying P.underlying).hom.f n ≫
        (tensorObj M (tensorObj N P)).B n =
      (tensorObj (tensorObj M N) P).B n ≫
        (HomologicalComplex.associator M.underlying N.underlying P.underlying).hom.f (n + 1) := by
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  have hpqr : p + q + r = n := h
  rw [tensorTripleι_associator_assoc, tensorTripleιRight_B,
    tensorTripleιLeft_B_assoc]
  simp only [comp_add, add_comp, Linear.comp_units_smul, Linear.units_smul_comp,
    assoc, tensorTripleι_associator]
  rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
    ← associator_naturality_right_assoc]

/-- The mixed associator has exactly the original native chain isomorphism. -/
def tensorAssociator : tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  isoOfUnderlying (HomologicalComplex.associator M.underlying N.underlying P.underlying)
    (tensorAssociator_comm_B M N P)

@[simp] theorem tensorAssociator_hom_underlying :
    (tensorAssociator M N P).hom.underlying =
      (HomologicalComplex.associator M.underlying N.underlying P.underlying).hom := rfl

@[simp] theorem tensorAssociator_inv_underlying :
    (tensorAssociator M N P).inv.underlying =
      (HomologicalComplex.associator M.underlying N.underlying P.underlying).inv := rfl

end TripleComponents

/-- The original native chain tensor unit, with its zero mixed operator. -/
def tensorUnit : MixedComplex C := zeroB (HomologicalComplex.tensorUnit C (ComplexShape.down ℕ))

@[simp] theorem tensorUnit_underlying :
    (tensorUnit (C := C)).underlying = HomologicalComplex.tensorUnit C (ComplexShape.down ℕ) := rfl

@[simp] theorem tensorUnit_B (n : ℕ) : (tensorUnit (C := C)).B n = 0 := rfl

section Unitors

variable (M : MixedComplex C)

/-- The inverse native left unitor is compatible with B on its actual
single-degree tensor summand. -/
theorem tensorLeftUnitor_inv_comm_B (n : ℕ) :
    (HomologicalComplex.leftUnitor M.underlying).inv.f n ≫ (tensorObj tensorUnit M).B n =
      M.B n ≫ (HomologicalComplex.leftUnitor M.underlying).inv.f (n + 1) := by
  change (HomologicalComplex.leftUnitor' M.underlying).inv n ≫ _ =
    M.B n ≫ (HomologicalComplex.leftUnitor' M.underlying).inv (n + 1)
  rw [HomologicalComplex.leftUnitor'_inv, HomologicalComplex.leftUnitor'_inv,
    assoc, assoc, tensorObj_B_ι]
  simp only [tensorUnit_B, zero_whiskerRight, zero_comp, comp_zero, zero_add,
    tensorSign_zero, one_smul]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The inverse native right unitor is compatible with B without any
coefficient flatness or category-exactness hypothesis. -/
theorem tensorRightUnitor_inv_comm_B (n : ℕ) :
    (HomologicalComplex.rightUnitor M.underlying).inv.f n ≫ (tensorObj M tensorUnit).B n =
      M.B n ≫ (HomologicalComplex.rightUnitor M.underlying).inv.f (n + 1) := by
  change (HomologicalComplex.rightUnitor' M.underlying).inv n ≫ _ =
    M.B n ≫ (HomologicalComplex.rightUnitor' M.underlying).inv (n + 1)
  rw [HomologicalComplex.rightUnitor'_inv, HomologicalComplex.rightUnitor'_inv,
    assoc, assoc, tensorObj_B_ι]
  simp only [tensorUnit_B, whiskerLeft_zero, zero_comp, comp_zero, smul_zero, add_zero]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The left mixed unitor retains the original native chain unitor. -/
def tensorLeftUnitor : tensorObj tensorUnit M ≅ M :=
  (isoOfUnderlying (HomologicalComplex.leftUnitor M.underlying).symm
    (tensorLeftUnitor_inv_comm_B M)).symm

/-- The right mixed unitor retains the original native chain unitor. -/
def tensorRightUnitor : tensorObj M tensorUnit ≅ M :=
  (isoOfUnderlying (HomologicalComplex.rightUnitor M.underlying).symm
    (tensorRightUnitor_inv_comm_B M)).symm

@[simp] theorem tensorLeftUnitor_hom_underlying :
    (tensorLeftUnitor M).hom.underlying = (HomologicalComplex.leftUnitor M.underlying).hom := rfl

@[simp] theorem tensorLeftUnitor_inv_underlying :
    (tensorLeftUnitor M).inv.underlying = (HomologicalComplex.leftUnitor M.underlying).inv := rfl

@[simp] theorem tensorRightUnitor_hom_underlying :
    (tensorRightUnitor M).hom.underlying = (HomologicalComplex.rightUnitor M.underlying).hom := rfl

@[simp] theorem tensorRightUnitor_inv_underlying :
    (tensorRightUnitor M).inv.underlying = (HomologicalComplex.rightUnitor M.underlying).inv := rfl

end Unitors

noncomputable instance tensorMonoidalCategoryStruct : MonoidalCategoryStruct (MixedComplex C) where
  tensorObj := tensorObj
  whiskerLeft M _ _ g := tensorHom (𝟙 M) g
  whiskerRight f N := tensorHom f (𝟙 N)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := tensorAssociator
  leftUnitor := tensorLeftUnitor
  rightUnitor := tensorRightUnitor

/-- The underlying functor identifies every earned mixed structural map
with its native chain-complex structural map. -/
def tensorInducingFunctorData : Monoidal.InducingFunctorData (underlyingFunctor C) where
  μIso M N := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq M N N' g := by simp
  whiskerRight_eq f N := by simp
  tensorHom_eq f g := by simp
  associator_eq M N P := by simp
  leftUnitor_eq M := by simp
  rightUnitor_eq M := by simp

/-- The monoidal laws are reflected by the faithful underlying functor,
after the mixed associator and unitors have been constructed. -/
noncomputable instance monoidalCategory : MonoidalCategory (MixedComplex C) :=
  Monoidal.induced (underlyingFunctor C) (tensorInducingFunctorData (C := C))

/-- Strong monoidal forgetting with identity native tensor comparisons. -/
def underlyingFunctorMonoidal : (underlyingFunctor C).CoreMonoidal :=
  Monoidal.fromInducedCoreMonoidal (underlyingFunctor C) (tensorInducingFunctorData (C := C))

noncomputable instance instUnderlyingFunctorMonoidal : (underlyingFunctor C).Monoidal :=
  (underlyingFunctorMonoidal (C := C)).toMonoidal

end MixedComplex
