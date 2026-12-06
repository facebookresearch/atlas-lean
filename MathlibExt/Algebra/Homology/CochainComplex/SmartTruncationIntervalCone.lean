/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationFiltration
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import MathlibExt.Algebra.Homology.HomotopyCofiber

/-!
# Native relative cones of smart-truncation intervals

For every pair of integer cuts `a ≤ b`, the actual transition between smart
truncations defines a native mapping cone. Ambient maps induce its arrow maps
through the strict transition square already proved in the filtration module.

The cone object and map use the native homotopy-cofiber constructors. In
particular, the lower-summand differential has its native negative sign and
the upper off-diagonal component is the actual smart-truncation transition.
The binary-biproduct hypothesis occurs only in this relative-cone packaging;
the ambient source remains an arbitrary unbounded cochain complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [CategoryWithHomology C] [HasBinaryBiproducts C]
  {K L M : CochainComplex C ℤ}

local notation "c" => ComplexShape.up ℤ

/-- The predecessor witness used by the native homotopy-cofiber arrow functor. -/
def smartIntervalPredecessor : ∀ j : ℤ, ∃ i : ℤ, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

/-- The native arrow corresponding to an actual smart-truncation interval. -/
def smartTruncLEIntervalArrow (K : CochainComplex C ℤ) {a b : ℤ} (hab : a ≤ b) :
    Arrow (CochainComplex C ℤ) :=
  Arrow.mk (K.smartTruncLETransition hab)

/-- An ambient map gives an actual commuting square of interval arrows. -/
def smartTruncLEIntervalArrowMap (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    smartTruncLEIntervalArrow K hab ⟶ smartTruncLEIntervalArrow L hab :=
  Arrow.homMk (truncLEMap f a) (truncLEMap f b)
    (smartTruncLETransition_naturality f hab)

/-- The lower endpoint of the interval square is the canonical truncated map. -/
@[simp]
theorem smartTruncLEIntervalArrowMap_left (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    (smartTruncLEIntervalArrowMap f hab).left = truncLEMap f a := rfl

/-- The upper endpoint of the interval square is the canonical truncated map. -/
@[simp]
theorem smartTruncLEIntervalArrowMap_right (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    (smartTruncLEIntervalArrowMap f hab).right = truncLEMap f b := rfl

/-- The interval square acts strictly on identity maps. -/
@[simp]
theorem smartTruncLEIntervalArrowMap_id (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) :
    smartTruncLEIntervalArrowMap (𝟙 K) hab = 𝟙 (smartTruncLEIntervalArrow K hab) := by
  apply Arrow.hom_ext _ _
  · exact HomologicalComplex.truncLEMap_id K (ComplexShape.embeddingUpIntLE a)
  · exact HomologicalComplex.truncLEMap_id K (ComplexShape.embeddingUpIntLE b)

/-- The interval square acts strictly on composite ambient maps. -/
@[reassoc]
theorem smartTruncLEIntervalArrowMap_comp (f : K ⟶ L) (g : L ⟶ M)
    {a b : ℤ} (hab : a ≤ b) :
    smartTruncLEIntervalArrowMap (f ≫ g) hab =
      smartTruncLEIntervalArrowMap f hab ≫ smartTruncLEIntervalArrowMap g hab := by
  apply Arrow.hom_ext _ _
  · exact HomologicalComplex.truncLEMap_comp f g (ComplexShape.embeddingUpIntLE a)
  · exact HomologicalComplex.truncLEMap_comp f g (ComplexShape.embeddingUpIntLE b)

/-- The relative object is literally the native cone of the actual transition. -/
def smartTruncLEIntervalCone (K : CochainComplex C ℤ) {a b : ℤ} (hab : a ≤ b) :
    CochainComplex C ℤ :=
  mappingCone (K.smartTruncLETransition hab)

/-- The relative map is the native homotopy-cofiber arrow map of the earned square. -/
def smartTruncLEIntervalConeMap (f : K ⟶ L) {a b : ℤ} (hab : a ≤ b) :
    smartTruncLEIntervalCone K hab ⟶ smartTruncLEIntervalCone L hab :=
  HomologicalComplex.homotopyCofiber.mapArrowHom
    (K.smartTruncLETransition hab) (L.smartTruncLETransition hab)
    smartIntervalPredecessor (smartTruncLEIntervalArrowMap f hab)

/-- The native relative map preserves identity ambient maps. -/
@[simp]
theorem smartTruncLEIntervalConeMap_id (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) :
    smartTruncLEIntervalConeMap (𝟙 K) hab = 𝟙 (smartTruncLEIntervalCone K hab) := by
  let H : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ :=
    HomologicalComplex.homotopyCofiberFunctor smartIntervalPredecessor
  change H.map (smartTruncLEIntervalArrowMap (𝟙 K) hab) =
    𝟙 (H.obj (smartTruncLEIntervalArrow K hab))
  rw [smartTruncLEIntervalArrowMap_id]
  exact H.map_id _

/-- The native relative maps preserve composite ambient maps. -/
@[reassoc]
theorem smartTruncLEIntervalConeMap_comp (f : K ⟶ L) (g : L ⟶ M)
    {a b : ℤ} (hab : a ≤ b) :
    smartTruncLEIntervalConeMap (f ≫ g) hab =
      smartTruncLEIntervalConeMap f hab ≫ smartTruncLEIntervalConeMap g hab := by
  let H : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ :=
    HomologicalComplex.homotopyCofiberFunctor smartIntervalPredecessor
  change H.map (smartTruncLEIntervalArrowMap (f ≫ g) hab) =
    H.map (smartTruncLEIntervalArrowMap f hab) ≫ H.map (smartTruncLEIntervalArrowMap g hab)
  rw [smartTruncLEIntervalArrowMap_comp, Functor.map_comp]

/-- Native interval cones form a functor of the ambient unbounded complex. -/
def smartTruncLEIntervalConeFunctor {a b : ℤ} (hab : a ≤ b) :
    CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj K := smartTruncLEIntervalCone K hab
  map f := smartTruncLEIntervalConeMap f hab
  map_id K := smartTruncLEIntervalConeMap_id K hab
  map_comp f g := smartTruncLEIntervalConeMap_comp f g hab

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasBinaryBiproducts D] [CategoryWithHomology D]
  (P : C ⥤ D) [P.Additive]

/-- Additive coefficients commute with the native cone of the actual
smart-truncation transition. The target is the cone of the mapped transition;
no commutation of coefficients with smart truncation is assumed. -/
def smartTruncLEIntervalConeCoefficientIso (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) :
    (P.mapHomologicalComplex c).obj (smartTruncLEIntervalCone K hab) ≅
      mappingCone ((P.mapHomologicalComplex c).map (K.smartTruncLETransition hab)) :=
  mappingCone.mapHomologicalComplexIso (K.smartTruncLETransition hab) P

/-- The degreewise coefficient comparison is the actual native cone chart. -/
def smartTruncLEIntervalConeCoefficientXIso (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) (n : ℤ) :
    P.obj ((smartTruncLEIntervalCone K hab).X n) ≅
      (mappingCone ((P.mapHomologicalComplex c).map
        (K.smartTruncLETransition hab))).X n :=
  mappingCone.mapHomologicalComplexXIso (K.smartTruncLETransition hab) P n

/-- Each forward comparison component retains the native degreewise chart. -/
theorem smartTruncLEIntervalConeCoefficientIso_hom_f (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) (n : ℤ) :
    (smartTruncLEIntervalConeCoefficientIso P K hab).hom.f n =
      (smartTruncLEIntervalConeCoefficientXIso P K hab n).hom := rfl

/-- The upper-summand map is retained under the earned additive coefficient
comparison, with its actual interval transition as the source arrow. -/
theorem smartTruncLEIntervalConeCoefficientIso_inr (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) :
    (P.mapHomologicalComplex c).map (mappingCone.inr (K.smartTruncLETransition hab)) ≫
        (smartTruncLEIntervalConeCoefficientIso P K hab).hom =
      mappingCone.inr ((P.mapHomologicalComplex c).map (K.smartTruncLETransition hab)) :=
  mappingCone.map_inr (K.smartTruncLETransition hab) P

/-- Fixed-degree homology comparison is obtained from the constructed native
coefficient cone isomorphism. It is an output, with no abutment hypothesis. -/
def smartTruncLEIntervalConeCoefficientHomologyIso (K : CochainComplex C ℤ)
    {a b : ℤ} (hab : a ≤ b) (n : ℤ) :
    ((P.mapHomologicalComplex c).obj (smartTruncLEIntervalCone K hab)).homology n ≅
      (mappingCone ((P.mapHomologicalComplex c).map
        (K.smartTruncLETransition hab))).homology n :=
  HomologicalComplex.homologyMapIso (smartTruncLEIntervalConeCoefficientIso P K hab) n

end CochainComplex
