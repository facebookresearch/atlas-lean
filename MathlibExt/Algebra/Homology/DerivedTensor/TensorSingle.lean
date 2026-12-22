/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The differential comparison is adapted from Mathlib/Algebra/Homology/Monoidal.lean:
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under the Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Joël Riou, Kim Morrison.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.KFlat
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Single

/-!
# Tensoring an integer cochain complex with a module in degree zero

For any coefficient module N, tensoring K with N[0] is naturally isomorphic to the
coefficientwise tensor complex K ⊗ N. The comparison retains the displayed factor order.
Its inverse inserts the summand in bidegree (j,0); every summand with second degree nonzero
is zero. The only differential is d_K ⊗ id_N, since all differentials of N[0] are zero.

No flatness or projectivity of K or N is required for this actual complex isomorphism.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Tensor the coefficient module with every term of the actual integer cochain complex,
keeping the complex in the first tensor factor. -/
abbrev coefficientCochainFunctor (N : ModuleCat.{u} R) : Complex R ⥤ Complex R :=
  ((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The degree-j projection out of a tensor summand; only the actual summand with second
degree zero survives. The index identification is forced by a+b=j. -/
private def tensorSingleComponent (K : Complex R) (N : ModuleCat.{u} R)
    (j a b : ℤ) (hab : a + b = j) :
    K.X a ⊗ ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).X b ⟶
      K.X j ⊗ N :=
  if hb : b = 0 then
    (K.X a ◁ (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N b hb).hom) ≫
      eqToHom (congrArg (fun n => K.X n ⊗ N)
        (by simpa only [hb, add_zero] using hab))
  else 0

private def tensorSingleDegreeHom (K : Complex R) (N : ModuleCat.{u} R) (j : ℤ) :
    (K ⊗ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).X j ⟶
      K.X j ⊗ N :=
  HomologicalComplex.mapBifunctorDesc
    (fun a b h => tensorSingleComponent K N j a b h)

private def tensorSingleDegreeInv (K : Complex R) (N : ModuleCat.{u} R) (j : ℤ) :
    K.X j ⊗ N ⟶
      (K ⊗ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).X j :=
  (K.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv) ≫
    HomologicalComplex.ιTensorObj K
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
      j 0 j (add_zero j)

private lemma tensorSingleComponent_zero (K : Complex R) (N : ModuleCat.{u} R) (j : ℤ) :
    tensorSingleComponent K N j j 0 (add_zero j) =
      K.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom := by
  simp [tensorSingleComponent, HomologicalComplex.singleObjXSelf]

private def tensorSingleDegreeIso (K : Complex R) (N : ModuleCat.{u} R) (j : ℤ) :
    (K ⊗ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).X j ≅
      K.X j ⊗ N where
  hom := tensorSingleDegreeHom K N j
  inv := tensorSingleDegreeInv K N j
  hom_inv_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro a b hab
    by_cases hb : b = 0
    · subst b
      have ha : a = j := by simpa only [add_zero] using hab
      subst a
      simp only [tensorSingleDegreeHom, Category.assoc,
        HomologicalComplex.ι_mapBifunctorDesc, tensorSingleComponent_zero,
        tensorSingleDegreeInv, ← whiskerLeft_comp_assoc,
        Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
    · have hz : IsZero
          (((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).X b) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N b hb
      have hd : IsZero (K.X a ⊗
          ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).X b) :=
        (tensorLeft (K.X a)).map_isZero hz
      exact hd.eq_of_src _ _
  inv_hom_id := by
    simp only [tensorSingleDegreeInv, tensorSingleDegreeHom, Category.assoc,
      HomologicalComplex.ι_mapBifunctorDesc, tensorSingleComponent_zero,
      ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

private lemma tensorSingle_d₂ (K : Complex R) (N : ModuleCat.{u} R)
    (a b j : ℤ) :
    HomologicalComplex.mapBifunctor.d₂ K
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
      (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) a b j = 0 := by
  by_cases h₁ : (ComplexShape.up ℤ).Rel b ((ComplexShape.up ℤ).next b)
  · by_cases h₂ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (a, (ComplexShape.up ℤ).next b) = j
    · rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ h₁ _ h₂,
        HomologicalComplex.single_obj_d, Functor.map_zero, Category.zero_comp, smul_zero]
    · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero' _ _ _ _ _ h₁ _ h₂]
  · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h₁]

private lemma tensorSingleDegreeInv_comm (K : Complex R) (N : ModuleCat.{u} R) (i j : ℤ) :
    tensorSingleDegreeInv K N i ≫
        (K ⊗ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N).d i j =
      ((coefficientCochainFunctor N).obj K).d i j ≫ tensorSingleDegreeInv K N j := by
  by_cases hij : (ComplexShape.up ℤ).Rel i j
  · simp only [tensorSingleDegreeInv, Category.assoc, HomologicalComplex.mapBifunctor.d_eq,
      Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂, tensorSingle_d₂,
      Category.comp_zero, add_zero]
    rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hij _ _ (by simp)]
    dsimp
    simp only [one_smul]
    change (K.X i ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv) ≫
        ((K.d i j ▷ _) ≫ _) = (K.d i j ▷ N) ≫
          ((K.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv) ≫ _)
    exact whisker_exchange_assoc _ _ _
  · simp only [HomologicalComplex.shape _ _ _ hij, Category.comp_zero, Category.zero_comp]

/-- The actual tensor total K ⊗ N[0] is isomorphic to the coefficientwise tensor complex.
The isomorphism is built from its actual degreewise summand maps and differential equations. -/
def tensorSingleIso (K : Complex R) (N : ModuleCat.{u} R) :
    K ⊗ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N ≅
      (coefficientCochainFunctor N).obj K :=
  (HomologicalComplex.Hom.isoOfComponents (fun j => (tensorSingleDegreeIso K N j).symm)
    (fun i j _ => tensorSingleDegreeInv_comm K N i j)).symm

/-- The inverse comparison inserts precisely the summand in bidegree (j,0). -/
theorem tensorSingleIso_inv_f (K : Complex R) (N : ModuleCat.{u} R) (j : ℤ) :
    (tensorSingleIso K N).inv.f j =
      (K.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv) ≫
        HomologicalComplex.ιTensorObj K
          ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
          j 0 j (add_zero j) := rfl

/-- The forward comparison on the actual summand (j,0) is the coefficient identification. -/
theorem ιTensorObj_zero_comp_tensorSingleIso_hom
    (K : Complex R) (N : ModuleCat.{u} R) (j : ℤ) :
    HomologicalComplex.ιTensorObj K
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
        j 0 j (add_zero j) ≫ (tensorSingleIso K N).hom.f j =
      K.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom := by
  simpa only [tensorSingleComponent_zero] using
    (HomologicalComplex.ι_mapBifunctorDesc
      (fun a b h => tensorSingleComponent K N j a b h) j 0 (add_zero j))

/-- Every tensor summand with second degree nonzero is zero under the comparison. -/
theorem ιTensorObj_nonzero_comp_tensorSingleIso_hom
    (K : Complex R) (N : ModuleCat.{u} R) (a b j : ℤ) (hab : a + b = j) (hb : b ≠ 0) :
    HomologicalComplex.ιTensorObj K
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N)
        a b j hab ≫ (tensorSingleIso K N).hom.f j = 0 := by
  have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N b hb
  exact ((tensorLeft (K.X a)).map_isZero hz).eq_of_src _ _

/-- A coefficient map induces the actual coefficientwise map of integer cochain complexes. -/
def coefficientCochainMap {N N' : ModuleCat.{u} R} (g : N ⟶ N') (K : Complex R) :
    (coefficientCochainFunctor N).obj K ⟶ (coefficientCochainFunctor N').obj K :=
  (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map g)
    (ComplexShape.up ℤ)).app K

/-- Vary coefficients in the second tensor factor of an actual homological complex.
The differential is the coefficientwise tensor of the original differential. -/
def coefficientComplexFamily {I : Type*} (c : ComplexShape I)
    (K : HomologicalComplex (ModuleCat.{u} R) c) :
    ModuleCat.{u} R ⥤ HomologicalComplex (ModuleCat.{u} R) c where
  obj N := (((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c).obj K
  map g := (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map g) c).app K
  map_id N := by
    ext i
    change K.X i ◁ 𝟙 N = 𝟙 _
    exact whiskerLeft_id _ _
  map_comp g h := by
    ext i
    change K.X i ◁ (g ≫ h) = (K.X i ◁ g) ≫ (K.X i ◁ h)
    exact whiskerLeft_comp _ _ _

private lemma singleDegreeZeroInv_naturality {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv ≫
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g).f 0 =
      g ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N').inv := by
  simpa only [Functor.id_map, Functor.comp_map] using
    ((HomologicalComplex.singleCompEvalIsoSelf (V := ModuleCat.{u} R)
      (ComplexShape.up ℤ) 0).inv.naturality g).symm

/-- The insertion comparison respects both an actual cochain map and an actual coefficient map. -/
theorem tensorSingleIso_inv_naturality {K K' : Complex R} (f : K ⟶ K')
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((coefficientCochainFunctor N).map f ≫ coefficientCochainMap g K') ≫
        (tensorSingleIso K' N').inv =
      (tensorSingleIso K N).inv ≫
        (f ⊗ₘ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g) := by
  apply HomologicalComplex.Hom.ext
  funext j
  simp only [HomologicalComplex.comp_f, tensorSingleIso_inv_f, Category.assoc]
  rw [HomologicalComplex.ι_mapBifunctorMap]
  change (f.f j ▷ N) ≫ (K'.X j ◁ g) ≫
      (K'.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N').inv) ≫ _ =
    (K.X j ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv) ≫
      (f.f j ▷ _) ≫ (K'.X j ◁
        ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g).f 0) ≫ _
  rw [← whiskerLeft_comp_assoc, ← singleDegreeZeroInv_naturality,
    whiskerLeft_comp, ← whisker_exchange_assoc]

/-- The forward actual complex comparison respects both tensor arguments. -/
theorem tensorSingleIso_hom_naturality {K K' : Complex R} (f : K ⟶ K')
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    (f ⊗ₘ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g) ≫
        (tensorSingleIso K' N').hom =
      (tensorSingleIso K N).hom ≫
        ((coefficientCochainFunctor N).map f ≫ coefficientCochainMap g K') := by
  apply (cancel_epi (tensorSingleIso K N).inv).1
  calc
    _ = ((tensorSingleIso K N).inv ≫
        (f ⊗ₘ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).map g)) ≫
          (tensorSingleIso K' N').hom := (Category.assoc _ _ _).symm
    _ = (((coefficientCochainFunctor N).map f ≫ coefficientCochainMap g K') ≫
        (tensorSingleIso K' N').inv) ≫ (tensorSingleIso K' N').hom := by
          rw [← tensorSingleIso_inv_naturality]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Category.comp_id]

/-- The actual tensor-with-single comparisons form a natural isomorphism in coefficient
modules; their maps are the actual tensor maps and coefficientwise maps. -/
def tensorSingleNatIso (K : Complex R) :
    HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0 ⋙
        (curriedTensor (Complex R)).obj K ≅ coefficientComplexFamily (ComplexShape.up ℤ) K :=
  NatIso.ofComponents (fun N => tensorSingleIso K N)
    (fun {N N'} g => by
      simpa only [Functor.map_id, Category.id_comp, id_tensorHom] using
        tensorSingleIso_hom_naturality (𝟙 K) g)

end ModuleCat.DerivedTensor
