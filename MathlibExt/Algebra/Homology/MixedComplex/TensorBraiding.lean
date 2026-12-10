/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.TensorMonoidal
public import MathlibExt.Algebra.Homology.ChainComplex.TensorBraidingSigns
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Algebra.Homology.BifunctorFlip

/-!
# Signed interchange of native mixed tensor products

The underlying isomorphism is obtained from the native total-complex flip
and the ambient-category braiding. Its summand is `(-1)^(p*q)` times the
original braiding. Compatibility with B is earned from the two Koszul
sign equations; no mixed comparison or compatibility is a caller input.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex

namespace ChainComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ X : C, ((curriedTensor C).obj X).Additive]

/-- The ambient braiding is an isomorphism of the original flipped tensor
bicomplexes, before any totalization or mixed operator is considered. -/
private def tensorFlipBicomplexIso (K L : ChainComplex C ℕ) :
    ((((curriedTensor C).flip.mapBifunctorHomologicalComplex (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)).obj L).obj K) ≅
      ((((curriedTensor C).mapBifunctorHomologicalComplex (ComplexShape.down ℕ)
        (ComplexShape.down ℕ)).obj L).obj K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => HomologicalComplex.Hom.isoOfComponents
      (fun q => β_ (K.X q) (L.X p)) (fun i j hij => by
        change (β_ (K.X i) (L.X p)).hom ≫ (L.X p ◁ K.d i j) =
          (K.d i j ▷ L.X p) ≫ (β_ (K.X j) (L.X p)).hom
        exact (BraidedCategory.braiding_naturality_left (K.d i j) (L.X p)).symm))
    (fun i j hij => by
      ext q
      change (β_ (K.X q) (L.X i)).hom ≫ (L.d i j ▷ K.X q) =
        (K.X q ◁ L.d i j) ≫ (β_ (K.X q) (L.X j)).hom
      exact (BraidedCategory.braiding_naturality_right (K.X q) (L.d i j)).symm)

variable (K L : ChainComplex C ℕ)
  [HomologicalComplex.HasTensor K L] [HomologicalComplex.HasTensor L K]

/-- Signed native chain tensor interchange. The total-complex flip supplies
the Koszul sign, and the original category supplies the braiding. -/
def tensorBraiding : HomologicalComplex.tensorObj K L ≅ HomologicalComplex.tensorObj L K :=
  (HomologicalComplex.mapBifunctorFlipIso K L (curriedTensor C) (ComplexShape.down ℕ)).symm ≪≫
    HomologicalComplex₂.total.mapIso (tensorFlipBicomplexIso K L) (ComplexShape.down ℕ)

/-- The signed interchange is characterized on every original tensor summand. -/
@[reassoc]
theorem ι_tensorBraiding (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫ (tensorBraiding K L).hom.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q • ((β_ (K.X p) (L.X q)).hom ≫
        HomologicalComplex.ιTensorObj L K q p n (by omega)) := by
  simp only [tensorBraiding, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
    Category.assoc, HomologicalComplex.ι_mapBifunctorFlipIso_inv_assoc,
    Linear.units_smul_comp, HomologicalComplex₂.total.mapIso_hom,
    HomologicalComplex₂.ιTotal_map, HomologicalComplex.ComplexShape.σ_down_ℕ]
  rfl

end ChainComplex

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ X : C, ((curriedTensor C).obj X).Additive]

variable (M N : MixedComplex C)
  [HomologicalComplex.HasTensor M.underlying N.underlying]
  [HomologicalComplex.HasTensor N.underlying M.underlying]

section Braiding

variable [BraidedCategory C]

theorem tensorSwapSign_B_left (p q : ℕ) :
    ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q * tensorSign q =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p + 1) q := by
  exact (ChainComplex.tensorSwapSign_succ_left p q).symm

theorem tensorSwapSign_B_right (p q : ℕ) :
    tensorSign p * ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p (q + 1) =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q := by
  rw [ChainComplex.tensorSwapSign_succ_right]
  change tensorSign p * (ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q * tensorSign p) = _
  rw [mul_left_comm, ← mul_assoc, tensorSign_mul_self, one_mul]

/-- The actual signed native chain interchange commutes with the original
mixed operators, by the two shift equations for the integral Koszul sign. -/
theorem tensorBraiding_comm_B (n : ℕ) :
    (ChainComplex.tensorBraiding M.underlying N.underlying).hom.f n ≫ (tensorObj N M).B n =
      (tensorObj M N).B n ≫ (ChainComplex.tensorBraiding M.underlying N.underlying).hom.f (n + 1) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [ChainComplex.ι_tensorBraiding_assoc, tensorObj_B_ι, tensorObj_B_ι_assoc]
  simp only [comp_add, add_comp, Linear.units_smul_comp, Linear.comp_units_smul,
    smul_add, smul_smul, Category.assoc, ChainComplex.ι_tensorBraiding]
  rw [tensorSwapSign_B_left, tensorSwapSign_B_right]
  rw [← BraidedCategory.braiding_naturality_left_assoc,
    ← BraidedCategory.braiding_naturality_right_assoc]
  abel

/-- Constructed signed interchange on the existing native mixed type. -/
def tensorBraiding : tensorObj M N ≅ tensorObj N M :=
  isoOfUnderlying (ChainComplex.tensorBraiding M.underlying N.underlying)
    (tensorBraiding_comm_B M N)

@[simp] theorem tensorBraiding_hom_underlying :
    (tensorBraiding M N).hom.underlying =
      (ChainComplex.tensorBraiding M.underlying N.underlying).hom := rfl

@[simp] theorem tensorBraiding_inv_underlying :
    (tensorBraiding M N).inv.underlying =
      (ChainComplex.tensorBraiding M.underlying N.underlying).inv := rfl

/-- The mixed signed interchange retains the actual native component formula. -/
@[reassoc]
theorem tensorBraiding_ι (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h ≫
        (tensorBraiding M N).hom.underlying.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q • ((β_ (M.underlying.X p) (N.underlying.X q)).hom ≫
        HomologicalComplex.ιTensorObj N.underlying M.underlying q p n (by omega)) :=
  ChainComplex.ι_tensorBraiding M.underlying N.underlying p q n h

section Naturality

variable {M N} {M' N' : MixedComplex C}
  [HomologicalComplex.HasTensor M'.underlying N'.underlying]
  [HomologicalComplex.HasTensor N'.underlying M'.underlying]

/-- Naturality is inherited from the actual ambient braiding and the native
tensor maps, rather than supplied as mixed comparison data. -/
@[reassoc]
theorem tensorBraiding_naturality (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f g ≫ (tensorBraiding M' N').hom =
      (tensorBraiding M N).hom ≫ tensorHom g f := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_underlying, tensorHom_underlying, tensorBraiding_hom_underlying,
    HomologicalComplex.comp_f, Category.assoc, nativeTensorHom_ι_assoc,
    ChainComplex.ι_tensorBraiding, ChainComplex.ι_tensorBraiding_assoc,
    Linear.units_smul_comp, Linear.comp_units_smul, nativeTensorHom_ι]
  rw [BraidedCategory.braiding_naturality_assoc]

end Naturality

end Braiding

section Symmetry

variable [SymmetricCategory C]

/-- In a symmetric category the two constructed signed swaps cancel,
including the Koszul sign at every positive bidegree. -/
theorem tensorBraiding_symmetry :
    (tensorBraiding M N).hom ≫ (tensorBraiding N M).hom = 𝟙 (tensorObj M N) := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [comp_underlying, tensorBraiding_hom_underlying, HomologicalComplex.comp_f,
    id_underlying, HomologicalComplex.id_f, Category.assoc,
    ChainComplex.ι_tensorBraiding, ChainComplex.ι_tensorBraiding_assoc,
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
    ComplexShape.σ_symm, Int.units_mul_self, one_smul]
  rw [SymmetricCategory.symmetry_assoc]
  simp

end Symmetry

section TensorStructure

variable [∀ X Y : GradedObject ℕ C, GradedObject.HasTensor X Y]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X Y Z W : GradedObject ℕ C, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

variable (P : MixedComplex C)

section BraidedStructure

variable [BraidedCategory C]

/-- Interchanging the first factor with a right-associated tensor is read
on the actual original triple summands. -/
@[reassoc]
theorem tensorBraiding_triple_right (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιRight M N P p q r n h ≫
        (tensorBraiding M (tensorObj N P)).hom.underlying.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p (q + r) •
        ((β_ (M.underlying.X p) (N.underlying.X q ⊗ P.underlying.X r)).hom ≫
          tensorTripleιLeft N P M q r p n (by omega)) := by
  rw [tensorTripleιRight_eq_index M N P p q r (q + r) n rfl (by omega),
    Category.assoc, tensorBraiding_ι]
  rw [Linear.comp_units_smul, ← BraidedCategory.braiding_naturality_right_assoc]
  rw [tensorTripleιLeft_eq_index N P M q r p (q + r) n rfl (by omega)]

/-- Interchanging a left-associated tensor with the last factor keeps the
same native braiding and total Koszul sign. -/
@[reassoc]
theorem tensorBraiding_triple_left (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιLeft M N P p q r n h ≫
        (tensorBraiding (tensorObj M N) P).hom.underlying.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p + q) r •
        ((β_ (M.underlying.X p ⊗ N.underlying.X q) (P.underlying.X r)).hom ≫
          tensorTripleιRight P M N r p q n (by omega)) := by
  rw [tensorTripleιLeft_eq_index M N P p q r (p + q) n rfl h,
    Category.assoc, tensorBraiding_ι]
  rw [Linear.comp_units_smul, ← BraidedCategory.braiding_naturality_left_assoc]
  rw [tensorTripleιRight_eq_index P M N r p q (p + q) n rfl (by omega)]

/-- Tensoring a signed interchange on the right acts on the original
triple source by its two-factor sign and base-category braiding. -/
@[reassoc]
theorem tensorBraiding_whiskerRight_triple (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιLeft M N P p q r n h ≫
        (tensorHom (tensorBraiding M N).hom (𝟙 P)).underlying.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q •
        (((β_ (M.underlying.X p) (N.underlying.X q)).hom ▷ P.underlying.X r) ≫
          tensorTripleιLeft N M P q p r n (by omega)) := by
  rw [tensorTripleιLeft_eq_index M N P p q r (p + q) n rfl h,
    Category.assoc, tensorHom_ι]
  simp only [id_underlying, HomologicalComplex.id_f, CategoryTheory.MonoidalCategory.tensorHom_id,
    ← comp_whiskerRight_assoc, tensorBraiding_ι, tensor_units_smul_whiskerRight,
    comp_whiskerRight, Category.assoc]
  rw [tensorTripleιLeft_eq_index N M P q p r (p + q) n (by omega) h]

/-- Tensoring a signed interchange on the left has the independent
second/third-factor sign on every original triple source. -/
@[reassoc]
theorem tensorBraiding_whiskerLeft_triple (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιRight M N P p q r n h ≫
        (tensorHom (𝟙 M) (tensorBraiding N P).hom).underlying.f n =
      ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) q r •
        ((M.underlying.X p ◁ (β_ (N.underlying.X q) (P.underlying.X r)).hom) ≫
          tensorTripleιRight M P N p r q n (by omega)) := by
  rw [tensorTripleιRight_eq_index M N P p q r (q + r) n rfl (by omega),
    Category.assoc, tensorHom_ι]
  simp only [id_underlying, HomologicalComplex.id_f, id_tensorHom,
    ← whiskerLeft_comp_assoc, tensorBraiding_ι, tensor_whiskerLeft_units_smul,
    whiskerLeft_comp, Category.assoc]
  rw [tensorTripleιRight_eq_index M P N p r q (q + r) n (by omega) (by omega)]

/-- The inverse native associator retains the original right triple
inclusions, with only the ambient inverse associator in front. -/
@[reassoc]
theorem tensorTripleι_associator_inv (p q r n : ℕ) (h : p + q + r = n) :
    tensorTripleιRight M N P p q r n h ≫ (tensorAssociator M N P).inv.underlying.f n =
      (α_ (M.underlying.X p) (N.underlying.X q) (P.underlying.X r)).inv ≫
        tensorTripleιLeft M N P p q r n h := by
  have hs := tensorTripleι_associator M N P p q r n h
  have hi : (tensorAssociator M N P).hom.underlying.f n ≫
      (tensorAssociator M N P).inv.underlying.f n = 𝟙 _ := by
    simpa only [comp_underlying, HomologicalComplex.comp_f, id_underlying,
      HomologicalComplex.id_f] using congrArg (fun f => f.underlying.f n)
        (tensorAssociator M N P).hom_inv_id
  have hc := congrArg (fun f =>
    (α_ (M.underlying.X p) (N.underlying.X q) (P.underlying.X r)).inv ≫
      f ≫ (tensorAssociator M N P).inv.underlying.f n) hs
  simpa only [tensorAssociator_hom_underlying, Category.assoc, hi, Category.comp_id,
    Iso.inv_hom_id_assoc] using hc.symm

/-- The forward mixed hexagon comes from the native category hexagon and
the genuine identity (-1)^(p*(q+r))=(-1)^(p*q)(-1)^(p*r). -/
theorem tensorBraiding_hexagon_forward :
    (tensorAssociator M N P).hom ≫ (tensorBraiding M (tensorObj N P)).hom ≫
        (tensorAssociator N P M).hom =
      tensorHom (tensorBraiding M N).hom (𝟙 P) ≫ (tensorAssociator N M P).hom ≫
        tensorHom (𝟙 N) (tensorBraiding M P).hom := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  simp only [comp_underlying, HomologicalComplex.comp_f, Category.assoc,
    tensorAssociator_hom_underlying, tensorTripleι_associator_assoc,
    tensorBraiding_triple_right_assoc, tensorBraiding_whiskerRight_triple_assoc,
    tensorBraiding_whiskerLeft_triple, Linear.units_smul_comp, Linear.comp_units_smul,
    smul_smul, ChainComplex.tensorSwapSign_add_right]
  rw [BraidedCategory.hexagon_forward_assoc]

/-- The reverse mixed hexagon uses the other bilinear Koszul sign identity
and the original native reverse hexagon. -/
theorem tensorBraiding_hexagon_reverse :
    (tensorAssociator M N P).inv ≫ (tensorBraiding (tensorObj M N) P).hom ≫
        (tensorAssociator P M N).inv =
      tensorHom (𝟙 M) (tensorBraiding N P).hom ≫ (tensorAssociator M P N).inv ≫
        tensorHom (tensorBraiding M P).hom (𝟙 N) := by
  apply MixedComplex.hom_ext
  ext n
  apply HomologicalComplex.mapBifunctor₂₃.hom_ext (c₁₂ := ComplexShape.down ℕ)
  intro p q r h
  simp only [comp_underlying, HomologicalComplex.comp_f, Category.assoc,
    tensorTripleι_associator_inv_assoc, tensorBraiding_triple_left_assoc,
    tensorBraiding_whiskerLeft_triple_assoc, tensorBraiding_whiskerRight_triple,
    Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
    ChainComplex.tensorSwapSign_add_left]
  rw [mul_comm (ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p r) (ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) q r),
    BraidedCategory.hexagon_reverse_assoc]

/-- The constructed signed interchange is the braiding on the already
constructed native mixed monoidal category. -/
noncomputable instance instBraidedCategoryMixedComplex : BraidedCategory (MixedComplex C) where
  braiding := tensorBraiding
  braiding_naturality_left f N := by
    simpa only [Category.comp_id, Category.id_comp] using tensorBraiding_naturality f (𝟙 N)
  braiding_naturality_right M N N' g := by
    simpa only [Category.comp_id, Category.id_comp] using tensorBraiding_naturality (𝟙 M) g
  hexagon_forward := tensorBraiding_hexagon_forward
  hexagon_reverse := tensorBraiding_hexagon_reverse

end BraidedStructure

noncomputable instance instSymmetricCategoryMixedComplex [SymmetricCategory C] :
    SymmetricCategory (MixedComplex C) where
  toBraidedCategory := instBraidedCategoryMixedComplex
  symmetry := tensorBraiding_symmetry

end TensorStructure

end MixedComplex
