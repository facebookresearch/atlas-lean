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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.CohomologyFiltration
public import MathlibExt.Algebra.Homology.FilteredDGPairing.ImageNaturality
public import MathlibExt.Algebra.Homology.FilteredDGPairing.Naturality
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Ordered and natural cohomology image filtrations

The maps between two cuts of a cochain filtration induce the ordered
inclusions between their images in total cohomology. These inclusions
form a diagram, and a map of cochain filtrations acts naturally on it.

The product constructed from a filtered DG pairing commutes with
increasing both cuts and with compatible maps of the three filtrations.
The latter compatibility is obtained from the original DG coefficient
square, rather than supplied on cohomology image objects.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.FilteredDGImages

namespace HomologicalComplex.DGCochainPairing.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The cohomology map between two actual ordered cochain pieces. -/
abbrev cohomologyStep (J : EInt ⥤ CochainComplex C ℤ) (n a b : ℤ) (hab : a ≤ b) :
    (J.obj (a : EInt)).homology n ⟶ (J.obj (b : EInt)).homology n :=
  HomologicalComplex.homologyMap
    (J.map (homOfLE (show (a : EInt) ≤ (b : EInt) by simpa using hab))) n

/-- The ordered cohomology step factors the original map to total cohomology. -/
@[reassoc]
theorem cohomologyStep_toTotal (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) :
    cohomologyStep J n a b hab ≫ cohomologyToTotal J n b =
      cohomologyToTotal J n a := by
  dsimp only [cohomologyStep, cohomologyToTotal]
  rw [← HomologicalComplex.homologyMap_comp, ← J.map_comp]
  apply congrArg (fun f : (a : EInt) ⟶ ⊤ => HomologicalComplex.homologyMap (J.map f) n)
  exact Subsingleton.elim _ _

/-- The canonical ordered inclusion of the two cohomology images. -/
def cohomologyImageStep (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) : cohomologyImage J n a ⟶ cohomologyImage J n b :=
  imageMap (cohomologyToTotal J n a) (cohomologyToTotal J n b)
    (cohomologyStep J n a b hab) (𝟙 _) (by
      simpa only [Category.comp_id] using (cohomologyStep_toTotal J n a b hab).symm)

/-- Ordered image inclusions retain their common inclusion into total cohomology. -/
@[reassoc (attr := simp)]
theorem cohomologyImageStep_inclusion (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) :
    cohomologyImageStep J n a b hab ≫ Abelian.image.ι (cohomologyToTotal J n b) =
      Abelian.image.ι (cohomologyToTotal J n a) := by
  simp only [cohomologyImageStep, imageMap_inclusion, Category.comp_id]

/-- Ordered image inclusions act on the original finite cohomology classes. -/
@[reassoc]
theorem cohomologyImageStep_representatives (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) :
    Abelian.factorThruImage (cohomologyToTotal J n a) ≫ cohomologyImageStep J n a b hab =
      cohomologyStep J n a b hab ≫ Abelian.factorThruImage (cohomologyToTotal J n b) :=
  imageMap_representatives _ _ _ _ _

/-- Every ordered image map is a monomorphism. -/
instance cohomologyImageStep_mono (J : EInt ⥤ CochainComplex C ℤ)
    (n a b : ℤ) (hab : a ≤ b) : Mono (cohomologyImageStep J n a b hab) := by
  have : Mono (cohomologyImageStep J n a b hab ≫
      Abelian.image.ι (cohomologyToTotal J n b)) := by
    rw [cohomologyImageStep_inclusion]
    infer_instance
  exact mono_of_mono _ (Abelian.image.ι (cohomologyToTotal J n b))

/-- Repeating one cut gives the identity image inclusion. -/
@[simp]
theorem cohomologyImageStep_self (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) :
    cohomologyImageStep J n a a le_rfl = 𝟙 _ := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J n a))).1
  simp only [cohomologyImageStep_inclusion, Category.id_comp]

/-- Three ordered cuts give the composite of their actual image inclusions. -/
@[reassoc]
theorem cohomologyImageStep_comp (J : EInt ⥤ CochainComplex C ℤ)
    (n a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    cohomologyImageStep J n a b hab ≫ cohomologyImageStep J n b c hbc =
      cohomologyImageStep J n a c (hab.trans hbc) := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J n c))).1
  simp only [Category.assoc, cohomologyImageStep_inclusion]

/-- The cohomology images with their canonical ordered inclusions form a diagram. -/
def cohomologyImageFunctor (J : EInt ⥤ CochainComplex C ℤ) (n : ℤ) : ℤ ⥤ C where
  obj a := cohomologyImage J n a
  map {a b} f := cohomologyImageStep J n a b (leOfHom f)
  map_id a := cohomologyImageStep_self J n a
  map_comp {a b c} f g := (cohomologyImageStep_comp J n a b c _ _).symm

/-- The cohomology filtration as subobjects of the fixed total cohomology object. -/
def cohomologyImageSubobject (J : EInt ⥤ CochainComplex C ℤ) (n a : ℤ) :
    Subobject ((J.obj ⊤).homology n) :=
  imageSubobject (cohomologyToTotal J n a)

/-- The subobjects increase with the cochain filtration cuts. -/
theorem cohomologyImageSubobject_monotone (J : EInt ⥤ CochainComplex C ℤ) (n : ℤ) :
    Monotone (cohomologyImageSubobject J n) := by
  intro a b hab
  dsimp only [cohomologyImageSubobject]
  rw [← cohomologyStep_toTotal J n a b hab]
  exact imageSubobject_comp_le _ _

/-- A map of cochain filtrations gives the original square into total cohomology. -/
@[reassoc]
theorem cohomologyToTotal_naturality {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) :
    cohomologyToTotal J n a ≫ HomologicalComplex.homologyMap (η.app ⊤) n =
      HomologicalComplex.homologyMap (η.app (a : EInt)) n ≫ cohomologyToTotal J' n a := by
  dsimp only [cohomologyToTotal]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap f n) (η.naturality _)

/-- The action of a filtered cochain map on an actual cohomology image. -/
def cohomologyImageMap {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) : cohomologyImage J n a ⟶ cohomologyImage J' n a :=
  imageMap (cohomologyToTotal J n a) (cohomologyToTotal J' n a)
    (HomologicalComplex.homologyMap (η.app (a : EInt)) n)
    (HomologicalComplex.homologyMap (η.app ⊤) n) (cohomologyToTotal_naturality η n a)

/-- The image action retains the original total cohomology map. -/
@[reassoc (attr := simp)]
theorem cohomologyImageMap_inclusion {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) :
    cohomologyImageMap η n a ≫ Abelian.image.ι (cohomologyToTotal J' n a) =
      Abelian.image.ι (cohomologyToTotal J n a) ≫ HomologicalComplex.homologyMap (η.app ⊤) n :=
  imageMap_inclusion _ _ _ _ _

/-- Original finite cohomology classes compute the image action. -/
@[reassoc]
theorem cohomologyImageMap_representatives {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a : ℤ) :
    Abelian.factorThruImage (cohomologyToTotal J n a) ≫ cohomologyImageMap η n a =
      HomologicalComplex.homologyMap (η.app (a : EInt)) n ≫
        Abelian.factorThruImage (cohomologyToTotal J' n a) :=
  imageMap_representatives _ _ _ _ _

/-- A filtered cochain map commutes with all the ordered image inclusions. -/
@[reassoc]
theorem cohomologyImageMap_ordered {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n a b : ℤ) (hab : a ≤ b) :
    cohomologyImageStep J n a b hab ≫ cohomologyImageMap η n b =
      cohomologyImageMap η n a ≫ cohomologyImageStep J' n a b hab := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal J' n b))).1
  simp only [Category.assoc, cohomologyImageMap_inclusion,
    cohomologyImageStep_inclusion_assoc, cohomologyImageStep_inclusion]

/-- The image action is a natural transformation of the actual image diagrams. -/
def cohomologyImageNatTrans {J J' : EInt ⥤ CochainComplex C ℤ}
    (η : J ⟶ J') (n : ℤ) : cohomologyImageFunctor J n ⟶ cohomologyImageFunctor J' n where
  app a := cohomologyImageMap η n a
  naturality {a b} f := cohomologyImageMap_ordered η n a b (leOfHom f)

section Products

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight X)]
  {F G H F' G' H' : EInt ⥤ CochainComplex C ℤ}
  (D : Filtered F G H) (D' : Filtered F' G' H')
  [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]
  [HomologicalComplex.HasTensor (F'.obj ⊤) (G'.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F'.obj (a : EInt)) (G'.obj (b : EInt))]

/-- Increasing the two input cuts gives the corresponding output image inclusion. -/
@[reassoc]
theorem cohomologyImageProduct_ordered
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (a b a' b' n m k : ℤ) (haa' : a ≤ a') (hbb' : b ≤ b') (hnm : n + m = k) :
    (cohomologyImageStep F n a a' haa' ⊗ₘ cohomologyImageStep G m b b' hbb') ≫
        D.cohomologyImageProduct hH a' b' n m k hnm =
      D.cohomologyImageProduct hH a b n m k hnm ≫
        cohomologyImageStep H k (a + b) (a' + b') (add_le_add haa' hbb') := by
  apply (cancel_mono (Abelian.image.ι (cohomologyToTotal H k (a' + b')))).1
  simp only [Category.assoc, cohomologyImageProduct_inclusion,
    tensorHom_comp_tensorHom_assoc, cohomologyImageStep_inclusion,
    cohomologyImageProduct_inclusion_assoc]

variable {D D'}

/-- The original DG coefficient square commutes with the constructed image products. -/
@[reassoc]
theorem Compatible.cohomologyImageProduct
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} (hD : D.Compatible D' α β γ)
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (hH' : ∀ {i j : EInt} (f : i ⟶ j), Mono (H'.map f))
    (a b n m k : ℤ) (hnm : n + m = k) :
    (cohomologyImageMap α n a ⊗ₘ cohomologyImageMap β m b) ≫
        D'.cohomologyImageProduct hH' a b n m k hnm =
      D.cohomologyImageProduct hH a b n m k hnm ≫ cohomologyImageMap γ k (a + b) :=
  imageProduct_naturality
    (cohomologyToTotal F n a) (cohomologyToTotal G m b) (cohomologyToTotal H k (a + b))
    (cohomologyToTotal F' n a) (cohomologyToTotal G' m b) (cohomologyToTotal H' k (a + b))
    (D.total.homologyProductAt n m k hnm)
    ((D.finiteDGPairing hH a b).homologyProductAt n m k hnm)
    (D'.total.homologyProductAt n m k hnm)
    ((D'.finiteDGPairing hH' a b).homologyProductAt n m k hnm)
    (D.finite_total_cohomology_product hH a b n m k hnm)
    (D'.finite_total_cohomology_product hH' a b n m k hnm)
    (HomologicalComplex.homologyMap (α.app (a : EInt)) n)
    (HomologicalComplex.homologyMap (β.app (b : EInt)) m)
    (HomologicalComplex.homologyMap (γ.app ((a + b : ℤ) : EInt)) k)
    (HomologicalComplex.homologyMap (α.app ⊤) n)
    (HomologicalComplex.homologyMap (β.app ⊤) m)
    (HomologicalComplex.homologyMap (γ.app ⊤) k)
    (cohomologyToTotal_naturality α n a) (cohomologyToTotal_naturality β m b)
    (cohomologyToTotal_naturality γ k (a + b))
    (Degreewise.Compatible.homologyProductAt hD n m k hnm)

end Products
end HomologicalComplex.DGCochainPairing.Filtered
