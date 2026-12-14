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

public import MathlibExt.Algebra.Homology.Embedding.StupidTruncMap
public import MathlibExt.CategoryTheory.Limits.Shapes.CoproductRetract
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.TotalComplex
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeZeroSource
public import MathlibExt.Algebra.Homology.SpectralObject.PageCore
public import Mathlib.Order.WithBotTop
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Product-total tails of an integer bicomplex

The second-coordinate quotient of a chain bicomplex retains the original
degrees above a cutoff. Taking its total complex in the opposite category
gives the corresponding product-total tail, with its actual inclusion into
the original product total. Each tail total is derived from the original
supplied diagonal coproducts, using their actual componentwise retracts;
no additional global product or coproduct instance is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The native embedding of chain degrees at or above the integer cutoff. -/
abbrev quotientBelowEmbedding (a : ℤ) :
    (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  (ComplexShape.embeddingUpIntGE a).op

theorem quotientBelowEmbedding_mem (a i : ℤ) (hi : a ≤ i) :
    (quotientBelowEmbedding a).f (i - a).toNat = i := by
  dsimp [quotientBelowEmbedding, ComplexShape.embeddingUpIntGE,
    ComplexShape.Embedding.op]
  omega

/-- The quotient complex supported in chain degrees at or above `a`. -/
abbrev quotientBelowFunctor (a : ℤ) : ChainComplex C ℤ ⥤ ChainComplex C ℤ :=
  (quotientBelowEmbedding a).stupidTruncFunctor C

instance quotientBelowFunctor_preservesZeroMorphisms (a : ℤ) :
    (quotientBelowFunctor (C := C) a).PreservesZeroMorphisms := by
  change ((quotientBelowEmbedding a).restrictionFunctor C ⋙
    (quotientBelowEmbedding a).extendFunctor C).PreservesZeroMorphisms
  infer_instance

instance quotientBelowFunctor_additive (a : ℤ) :
    (quotientBelowFunctor (C := C) a).Additive := by
  change ((quotientBelowEmbedding a).restrictionFunctor C ⋙
    (quotientBelowEmbedding a).extendFunctor C).Additive
  infer_instance

/-- Native coordinates of a surviving degree of the quotient complex. -/
abbrev quotientBelowXIso (K : ChainComplex C ℤ) (a i : ℤ) (hi : a ≤ i) :
    ((quotientBelowFunctor (C := C) a).obj K).X i ≅ K.X i :=
  K.stupidTruncXIso (quotientBelowEmbedding a) (quotientBelowEmbedding_mem a i hi)

theorem isZero_quotientBelow_X (K : ChainComplex C ℤ) (a i : ℤ) (hi : i < a) :
    IsZero (((quotientBelowFunctor (C := C) a).obj K).X i) := by
  apply K.isZero_stupidTrunc_X (quotientBelowEmbedding a) i
  intro j hj
  dsimp [quotientBelowEmbedding, ComplexShape.embeddingUpIntGE,
    ComplexShape.Embedding.op] at hj
  omega

/-- Projection from a smaller cutoff onto a larger cutoff. -/
def quotientBelowMap (K : ChainComplex C ℤ) {a b : ℤ} (h : a ≤ b) :
    (quotientBelowFunctor (C := C) a).obj K ⟶
      (quotientBelowFunctor (C := C) b).obj K where
  f i := if hi : b ≤ i then
    (quotientBelowXIso K a i (h.trans hi)).hom ≫ (quotientBelowXIso K b i hi).inv
    else 0
  comm' i j hij := by
    by_cases hj : b ≤ j
    · have hi : b ≤ i := by
        change j + 1 = i at hij
        omega
      dsimp only
      rw [dif_pos hi, dif_pos hj]
      rw [stupidTrunc_d_eq K (quotientBelowEmbedding a)
        (quotientBelowEmbedding_mem a i (h.trans hi))
        (quotientBelowEmbedding_mem a j (h.trans hj))]
      rw [stupidTrunc_d_eq K (quotientBelowEmbedding b)
        (quotientBelowEmbedding_mem b i hi)
        (quotientBelowEmbedding_mem b j hj)]
      simp only [quotientBelowXIso, Category.assoc, Iso.inv_hom_id_assoc]
    · exact (isZero_quotientBelow_X K b j (by omega)).eq_of_tgt _ _

@[simp]
theorem quotientBelowMap_f (K : ChainComplex C ℤ) {a b i : ℤ}
    (h : a ≤ b) (hi : b ≤ i) :
    (quotientBelowMap K h).f i =
      (quotientBelowXIso K a i (h.trans hi)).hom ≫
        (quotientBelowXIso K b i hi).inv := by
  simp only [quotientBelowMap, dif_pos hi]

@[simp]
theorem quotientBelowMap_refl (K : ChainComplex C ℤ) (a : ℤ) :
    quotientBelowMap K (le_refl a) = 𝟙 _ := by
  ext i
  by_cases hi : a ≤ i
  · simp only [quotientBelowMap, dif_pos hi, HomologicalComplex.id_f, Iso.hom_inv_id]
  · exact (isZero_quotientBelow_X K a i (by omega)).eq_of_src _ _

@[reassoc]
theorem quotientBelowMap_comp (K : ChainComplex C ℤ) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    quotientBelowMap K hab ≫ quotientBelowMap K hbc =
      quotientBelowMap K (hab.trans hbc) := by
  ext i
  by_cases hi : c ≤ i
  · simp only [quotientBelowMap, dif_pos hi, dif_pos (hbc.trans hi),
      HomologicalComplex.comp_f, Category.assoc, Iso.inv_hom_id_assoc]
  · exact (isZero_quotientBelow_X K c i (by omega)).eq_of_tgt _ _

@[reassoc]
theorem quotientBelowMap_naturality {K L : ChainComplex C ℤ} (f : K ⟶ L)
    {a b : ℤ} (h : a ≤ b) :
    (quotientBelowFunctor (C := C) a).map f ≫ quotientBelowMap L h =
      quotientBelowMap K h ≫ (quotientBelowFunctor (C := C) b).map f := by
  ext i
  by_cases hi : b ≤ i
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      quotientBelowMap_f L h hi, quotientBelowMap_f K h hi,
      stupidTruncMap_f_eq f (quotientBelowEmbedding_mem a i (h.trans hi)),
      stupidTruncMap_f_eq f (quotientBelowEmbedding_mem b i hi)]
    simp only [quotientBelowXIso, Category.assoc, Iso.inv_hom_id_assoc]
  · exact (isZero_quotientBelow_X L b i (by omega)).eq_of_tgt _ _

/-- The natural projection between the two native integer quotient functors. -/
def quotientBelowNatTrans {a b : ℤ} (h : a ≤ b) :
    quotientBelowFunctor (C := C) a ⟶ quotientBelowFunctor (C := C) b where
  app K := quotientBelowMap K h
  naturality f := quotientBelowMap_naturality f h

theorem quotientBelowProjection_f (K : ChainComplex C ℤ) (a i : ℤ) (hi : a ≤ i) :
    (K.πStupidTrunc (quotientBelowEmbedding a)).f i =
      (quotientBelowXIso K a i hi).inv := by
  rw [πStupidTrunc_f]
  simpa [quotientBelowXIso, stupidTruncXIso] using
    K.πStupidTruncf_eq' (quotientBelowEmbedding a) (quotientBelowEmbedding_mem a i hi)

@[reassoc]
theorem quotientBelowProjection_comp (K : ChainComplex C ℤ) {a b : ℤ}
    (h : a ≤ b) :
    K.πStupidTrunc (quotientBelowEmbedding a) ≫ quotientBelowMap K h =
      K.πStupidTrunc (quotientBelowEmbedding b) := by
  ext i
  by_cases hi : b ≤ i
  · rw [HomologicalComplex.comp_f, quotientBelowMap_f K h hi,
      quotientBelowProjection_f K a i (h.trans hi), quotientBelowProjection_f K b i hi]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact (isZero_quotientBelow_X K b i (by omega)).eq_of_tgt _ _

end HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))

/-- Keep the second, resolution coordinate at or above the given cutoff. -/
abbrev secondQuotient (a : ℤ) :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  ((quotientBelowFunctor (C := C) a).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj K

/-- The actual bicomplex projection between two second-coordinate quotients. -/
def secondQuotientMap {a b : ℤ} (h : a ≤ b) :
    K.secondQuotient a ⟶ K.secondQuotient b :=
  ((quotientBelowNatTrans (C := C) h).mapHomologicalComplex
    (ComplexShape.down ℤ)).app K

@[simp]
theorem secondQuotientMap_refl (a : ℤ) :
    K.secondQuotientMap (le_refl a) = 𝟙 _ := by
  ext i j
  exact congrArg (fun f => f.f j) (quotientBelowMap_refl (K.X i) a)

@[reassoc]
theorem secondQuotientMap_comp {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    K.secondQuotientMap hab ≫ K.secondQuotientMap hbc =
      K.secondQuotientMap (hab.trans hbc) := by
  ext i j
  exact congrArg (fun f => f.f j) (quotientBelowMap_comp (K.X i) hab hbc)

/-- The native degreewise projection onto the second-coordinate quotient. -/
def secondQuotientProjection (a : ℤ) : K ⟶ K.secondQuotient a :=
  (((quotientBelowEmbedding a).πStupidTruncNatTrans C).mapHomologicalComplex
    (ComplexShape.down ℤ)).app K

@[reassoc]
theorem secondQuotientProjection_comp {a b : ℤ} (h : a ≤ b) :
    K.secondQuotientProjection a ≫ K.secondQuotientMap h =
      K.secondQuotientProjection b := by
  ext i j
  exact congrArg (fun f => f.f j) (quotientBelowProjection_comp (K.X i) h)

section PartialTotals

variable [HasCokernels C] [K.HasTotal (ComplexShape.down ℤ)]

/-- Every second-coordinate quotient has an actual total, derived from the
original supplied diagonal coproducts and the native componentwise quotient
retractions. No global coproduct class is required. -/
theorem secondQuotient_hasTotal (a : ℤ) :
    (K.secondQuotient a).HasTotal (ComplexShape.down ℤ) := by
  intro n
  let π := ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
    (ComplexShape.down ℤ)
  let X := K.toGradedObject.mapObjFun π n
  let Y := (K.secondQuotient a).toGradedObject.mapObjFun π n
  haveI : HasCoproduct X := (show K.HasTotal (ComplexShape.down ℤ) from inferInstance) n
  let f (i : π ⁻¹' {n}) : X i ⟶ Y i :=
    ((K.secondQuotientProjection a).f i.val.1).f i.val.2
  let g (i : π ⁻¹' {n}) : Y i ⟶ X i :=
    if hi : a ≤ i.val.2 then (quotientBelowXIso (K.X i.val.1) a i.val.2 hi).hom else 0
  change HasCoproduct Y
  apply hasCoproduct_of_componentwise_retract f g
  intro i
  by_cases hi : a ≤ i.val.2
  · dsimp only [f, g]
    rw [dif_pos hi]
    change (quotientBelowXIso (K.X i.val.1) a i.val.2 hi).hom ≫
      ((K.X i.val.1).πStupidTrunc (quotientBelowEmbedding a)).f i.val.2 = 𝟙 _
    rw [quotientBelowProjection_f (K.X i.val.1) a i.val.2 hi]
    exact (quotientBelowXIso (K.X i.val.1) a i.val.2 hi).hom_inv_id
  · exact (isZero_quotientBelow_X (K.X i.val.1) a i.val.2 (by omega)).eq_of_src _ _

end PartialTotals

section TotalCoordinates

variable [HasCokernels C] [K.HasTotal (ComplexShape.down ℤ)]

local instance (a : ℤ) : (K.secondQuotient a).HasTotal (ComplexShape.down ℤ) :=
  K.secondQuotient_hasTotal a

/-- A surviving original bicomplex entry included in its quotient total. -/
def secondQuotientιTotal (a q p n : ℤ) (hp : a ≤ p)
    (h : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (q, p) = n) :
    (K.X q).X p ⟶ ((K.secondQuotient a).total (ComplexShape.down ℤ)).X n :=
  (quotientBelowXIso (K.X q) a p hp).inv ≫
    (K.secondQuotient a).ιTotal (ComplexShape.down ℤ) q p n h

/-- Quotient-total maps retain each surviving original diagonal coordinate. -/
@[reassoc]
theorem secondQuotientιTotal_map {a b : ℤ} (hab : a ≤ b)
    (q p n : ℤ) (hp : b ≤ p)
    (h : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (q, p) = n) :
    K.secondQuotientιTotal a q p n (hab.trans hp) h ≫
        (total.map (K.secondQuotientMap hab) (ComplexShape.down ℤ)).f n =
      K.secondQuotientιTotal b q p n hp h := by
  dsimp only [secondQuotientιTotal]
  rw [Category.assoc, ιTotal_map]
  change (quotientBelowXIso (K.X q) a p (hab.trans hp)).inv ≫
    ((quotientBelowMap (K.X q) hab).f p ≫
      (K.secondQuotient b).ιTotal (ComplexShape.down ℤ) q p n h) = _
  rw [quotientBelowMap_f (K.X q) hab hp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The original total projection is the native surviving-coordinate inclusion. -/
@[reassoc]
theorem ιTotal_secondQuotientProjection (a q p n : ℤ) (hp : a ≤ p)
    (h : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (q, p) = n) :
    K.ιTotal (ComplexShape.down ℤ) q p n h ≫
        (total.map (K.secondQuotientProjection a) (ComplexShape.down ℤ)).f n =
      K.secondQuotientιTotal a q p n hp h := by
  rw [ιTotal_map]
  change ((K.X q).πStupidTrunc (quotientBelowEmbedding a)).f p ≫
    (K.secondQuotient a).ιTotal (ComplexShape.down ℤ) q p n h = _
  rw [quotientBelowProjection_f (K.X q) a p hp]
  rfl

/-- Original diagonal entries strictly below the cutoff are killed. -/
@[reassoc]
theorem ιTotal_secondQuotientProjection_eq_zero (a q p n : ℤ) (hp : p < a)
    (h : ComplexShape.π (ComplexShape.down ℤ) (ComplexShape.down ℤ)
      (ComplexShape.down ℤ) (q, p) = n) :
    K.ιTotal (ComplexShape.down ℤ) q p n h ≫
        (total.map (K.secondQuotientProjection a) (ComplexShape.down ℤ)).f n = 0 := by
  rw [ιTotal_map]
  have hzero : ((K.secondQuotientProjection a).f q).f p = 0 :=
    (isZero_quotientBelow_X (K.X q) a p hp).eq_of_tgt _ _
  rw [hzero, zero_comp]

end TotalCoordinates

end HomologicalComplex₂

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
variable (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

local instance (a : ℤ) : (K.secondQuotient a).HasTotal (ComplexShape.down ℤ) :=
  K.secondQuotient_hasTotal a

/-- The product-total tail supported in second coordinate at or above `a`. -/
def productTotalTail (a : ℤ) : CochainComplex D ℤ :=
  ((K.secondQuotient a).total (ComplexShape.down ℤ)).unop

/-- The actual inclusion of a product-total tail into a larger tail. -/
def productTotalTailMap {a b : ℤ} (h : a ≤ b) :
    K.productTotalTail b ⟶ K.productTotalTail a :=
  (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (K.secondQuotientMap h) (ComplexShape.down ℤ)).op

@[simp]
theorem productTotalTailMap_refl (a : ℤ) :
    K.productTotalTailMap (le_refl a) = 𝟙 _ := by
  simp [productTotalTailMap]

@[reassoc]
theorem productTotalTailMap_comp {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    K.productTotalTailMap hbc ≫ K.productTotalTailMap hab =
      K.productTotalTailMap (hab.trans hbc) := by
  dsimp only [productTotalTailMap]
  rw [← Functor.map_comp, ← op_comp, ← total.map_comp,
    K.secondQuotientMap_comp hab hbc]

/-- The actual product-total tails, indexed in the order of their inclusions. -/
def productTotalTailIntFiltration : ℤ ⥤ CochainComplex D ℤ where
  obj i := K.productTotalTail (-i)
  map f := K.productTotalTailMap (neg_le_neg (leOfHom f))
  map_id i := K.productTotalTailMap_refl (-i)
  map_comp f g :=
    (K.productTotalTailMap_comp (neg_le_neg (leOfHom g))
      (neg_le_neg (leOfHom f))).symm

/-- The original product total, using the native total in the opposite category. -/
abbrev productTotal : CochainComplex D ℤ :=
  (K.total (ComplexShape.down ℤ)).unop

/-- The tail-to-total map is the opposite of the actual bicomplex quotient projection. -/
def productTotalTailToTotal (a : ℤ) : K.productTotalTail a ⟶ K.productTotal :=
  (HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (K.secondQuotientProjection a) (ComplexShape.down ℤ)).op

@[reassoc]
theorem productTotalTailMap_comp_toTotal {a b : ℤ} (h : a ≤ b) :
    K.productTotalTailMap h ≫ K.productTotalTailToTotal a =
      K.productTotalTailToTotal b := by
  dsimp only [productTotalTailMap, productTotalTailToTotal]
  rw [← Functor.map_comp, ← op_comp, ← total.map_comp,
    K.secondQuotientProjection_comp h]

/-- The actual decreasing cohomology filtration induced by the product tails. -/
def productTotalTailHomologyFiltration (n p : ℤ) : Subobject (K.productTotal.homology n) :=
  imageSubobject (HomologicalComplex.homologyMap (K.productTotalTailToTotal p) n)

/-- The tail factorization makes the induced cohomology filtration decreasing. -/
theorem productTotalTailHomologyFiltration_antitone (n : ℤ) :
    Antitone (K.productTotalTailHomologyFiltration n) := by
  intro p p' h
  dsimp only [productTotalTailHomologyFiltration]
  rw [← K.productTotalTailMap_comp_toTotal h, HomologicalComplex.homologyMap_comp]
  exact imageSubobject_comp_le _ _

/-- The actual cohomology associated graded, in total degree `n` and filtration degree `p`. -/
abbrev productTotalTailHomologyGraded (n p : ℤ) : D :=
  cokernel (Subobject.ofLE _ _
    (K.productTotalTailHomologyFiltration_antitone n (show p ≤ p + 1 by omega)))

/-- The integer tail inclusions into the original product total. -/
def productTotalTailIntToTotal :
    K.productTotalTailIntFiltration ⟶ (Functor.const ℤ).obj K.productTotal where
  app i := K.productTotalTailToTotal (-i)
  naturality f := by
    simpa using K.productTotalTailMap_comp_toTotal (neg_le_neg (leOfHom f))

/-- At the lower extended endpoint the filtration is zero; at the upper
endpoint it is the original product total. -/
def productTotalTailEIntObj : EInt → CochainComplex D ℤ :=
  WithBotTop.rec 0 K.productTotalTailIntFiltration.obj K.productTotal

def productTotalTailEIntMap {x y : EInt} (f : x ⟶ y) :
    K.productTotalTailEIntObj x ⟶ K.productTotalTailEIntObj y := by
  induction x using WithBotTop.rec with
  | bot =>
      induction y using WithBotTop.rec with
      | bot => exact 𝟙 _
      | coe _ => exact 0
      | top => exact 0
  | coe a =>
      induction y using WithBotTop.rec with
      | bot => exact 0
      | coe b =>
          exact K.productTotalTailIntFiltration.map (homOfLE (by simpa using leOfHom f))
      | top => exact K.productTotalTailIntToTotal.app a
  | top =>
      induction y using WithBotTop.rec with
      | bot => exact 0
      | coe _ => exact 0
      | top => exact 𝟙 _

@[simp]
theorem productTotalTailEIntMap_id (x : EInt) :
    K.productTotalTailEIntMap (𝟙 x) = 𝟙 _ := by
  induction x using WithBotTop.rec <;>
    simp [productTotalTailEIntMap, productTotalTailEIntObj]

@[reassoc]
theorem productTotalTailEIntMap_comp {x y z : EInt} (f : x ⟶ y) (g : y ⟶ z) :
    K.productTotalTailEIntMap (f ≫ g) =
      K.productTotalTailEIntMap f ≫ K.productTotalTailEIntMap g := by
  have hf := leOfHom f
  have hg := leOfHom g
  induction x using WithBotTop.rec <;>
    induction y using WithBotTop.rec <;>
    induction z using WithBotTop.rec <;>
    dsimp [productTotalTailEIntMap, productTotalTailEIntObj] at *
  all_goals try cat_disch
  case coe.coe.coe a b c =>
    simpa using K.productTotalTailIntFiltration.map_comp
      (homOfLE (show a ≤ b by simpa using hf))
      (homOfLE (show b ≤ c by simpa using hg))
  case coe.coe.top a b =>
    simpa using (K.productTotalTailIntToTotal.naturality
      (homOfLE (show a ≤ b by simpa using hf))).symm

/-- The actual decreasing product-tail filtration, including both endpoints. -/
def productTotalTailEIntFiltration : EInt ⥤ CochainComplex D ℤ where
  obj := K.productTotalTailEIntObj
  map f := K.productTotalTailEIntMap f
  map_id x := K.productTotalTailEIntMap_id x
  map_comp f g := K.productTotalTailEIntMap_comp f g

/-- The mapping-cone spectral object of the actual product-total tail filtration. -/
def productTotalTailHomotopySpectralObject :
    CategoryTheory.Triangulated.SpectralObject
      (HomotopyCategory D (ComplexShape.up ℤ)) EInt :=
  (HomotopyCategory.spectralObjectMappingCone D).precomp K.productTotalTailEIntFiltration

/-- The product-tail spectral object after applying actual cochain homology. -/
def productTotalTailSpectralObject : CategoryTheory.Abelian.SpectralObject D EInt :=
  K.productTotalTailHomotopySpectralObject.mapHomologicalFunctor
    (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) 0)

/-- The genuine integer spectral sequence of the product-total tail filtration. -/
abbrev productTotalTailSpectralSequence := K.productTotalTailSpectralObject.skeletalSpectralSequence

/-- Its interval objects are the actual mapping-cone cohomology objects. -/
def productTotalTailSpectralObjectHObjIso (n : ℤ) {i j : EInt} (h : i ≤ j) :
    ((K.productTotalTailSpectralObject.H n).obj
        (CategoryTheory.ComposableArrows.mk₁ (homOfLE h))) ≅
      (CochainComplex.mappingCone
        (K.productTotalTailEIntFiltration.map (homOfLE h))).homology n := by
  change ((HomotopyCategory.quotient D (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n).obj
      (CochainComplex.mappingCone
        (K.productTotalTailEIntFiltration.map (homOfLE h)))) ≅ _
  exact (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) n).app _

/-- The full endpoint interval is the actual original mapped total
cohomology, through its zero-source cone and the native complex duality.
This earns the original hyper-derived abutment without a comparison premise. -/
def productTotalTailSpectralObjectAbutmentIso (n : ℤ) :
    ((K.productTotalTailSpectralObject.H n).obj
      (CategoryTheory.ComposableArrows.mk₁
        (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≅
      Opposite.unop ((K.total (ComplexShape.down ℤ)).homology n) :=
  K.productTotalTailSpectralObjectHObjIso n
      (show (⊥ : EInt) ≤ ⊤ from bot_le) ≪≫
    CochainComplex.mappingConeZeroSourceHomologyIso
      (0 : (0 : CochainComplex D ℤ) ⟶ K.productTotal) (isZero_zero _) n ≪≫
    (K.total (ComplexShape.down ℤ)).homologyUnop n

/-- The original total class enters the full endpoint interval through
the actual mapping-cone inclusion. -/
def productTotalTailAbutmentClass (n : ℤ) :
    K.productTotal.homology n ⟶
      (K.productTotalTailSpectralObject.H n).obj
        (CategoryTheory.ComposableArrows.mk₁
          (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) :=
  HomologicalComplex.homologyMap
      (CochainComplex.mappingCone.inr (0 : (0 : CochainComplex D ℤ) ⟶ K.productTotal)) n ≫
    (K.productTotalTailSpectralObjectHObjIso n
      (show (⊥ : EInt) ≤ ⊤ from bot_le)).inv

/-- The full-interval comparison retains the actual total homology
class and the original native unop homology normalization. -/
@[reassoc]
theorem productTotalTailAbutmentClass_abutmentIso (n : ℤ) :
    K.productTotalTailAbutmentClass n ≫
        (K.productTotalTailSpectralObjectAbutmentIso n).hom =
      ((K.total (ComplexShape.down ℤ)).homologyUnop n).hom := by
  simp only [productTotalTailAbutmentClass, productTotalTailSpectralObjectAbutmentIso,
    Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc,
    CochainComplex.homologyMap_inr_comp_mappingConeZeroSourceHomologyIso_hom_assoc,
    Category.id_comp]

/-- For a nonnegative resolution half-plane, every nonpositive cutoff is the
whole original product total. No bound on the complex coordinate is needed. -/
theorem isIso_productTotalTailToTotal_of_nonpositive
    (hK : ∀ q p : ℤ, p < 0 → IsZero ((K.X q).X p))
    (a : ℤ) (ha : a ≤ 0) : IsIso (K.productTotalTailToTotal a) := by
  haveI (q : ℤ) : (K.X q).IsStrictlySupported (quotientBelowEmbedding a) := by
    refine ⟨fun p hp => hK q p ?_⟩
    have hpa : p < a := by
      by_contra h
      exact hp (p - a).toNat (quotientBelowEmbedding_mem a p (by omega))
    omega
  haveI (q : ℤ) : IsIso ((K.secondQuotientProjection a).f q) := by
    change IsIso ((K.X q).πStupidTrunc (quotientBelowEmbedding a))
    infer_instance
  haveI : IsIso (K.secondQuotientProjection a) :=
    HomologicalComplex.Hom.isIso_of_components _
  haveI : IsIso (total.map (K.secondQuotientProjection a) (ComplexShape.down ℤ)) :=
    (total.mapIso (asIso (K.secondQuotientProjection a))
      (ComplexShape.down ℤ)).isIso_hom
  change IsIso ((HomologicalComplex.unopFunctor D (ComplexShape.down ℤ)).map
    (total.map (K.secondQuotientProjection a) (ComplexShape.down ℤ)).op)
  infer_instance

end HomologicalComplex₂

end
