/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SmartFirstColumnCapTotal
public import MathlibExt.Algebra.Homology.Embedding.TruncGEComparison
public import Mathlib.Algebra.Homology.Opposite
meta import Lean.Elab.Tactic.Omega

/-!
# Comparisons of smart original-column caps

For q ≤ r the smart cap at r maps onto the cap at q. The comparison
is obtained from the native row truncation comparison and factors the
original bicomplex and total projections. After taking the opposite it
gives a monomorphism from the cap at q to the cap at r, with the same
inclusion into the original total. Identity, composition and bicomplex
naturality preserve those quotient and inclusion maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Increasing the cap enlarges the range of its integer embedding. -/
theorem smartFirstColumnEmbedding_range_mono {q r : ℤ} (hqr : q ≤ r) :
    Set.range (smartFirstColumnEmbedding q).f ⊆
      Set.range (smartFirstColumnEmbedding r).f := by
  intro i hi
  by_contra h
  have hri : r < i := (ComplexShape.notMem_range_embeddingUpIntLE_iff r i).1 (by
    intro n hn
    exact h ⟨n, hn⟩)
  obtain ⟨n, hn⟩ := hi
  change q - (n : ℤ) = i at hn
  omega

/-- The smart-cap functor is the native row truncation conjugated by the flip functor. -/
def smartFirstColumnCapFunctor (q : ℤ) :
    HomologicalComplex₂ C (.down ℤ) (.down ℤ) ⥤
      HomologicalComplex₂ C (.down ℤ) (.down ℤ) :=
  flipFunctor C (.down ℤ) (.down ℤ) ⋙
    ((smartFirstColumnEmbedding q).truncGEFunctor C).mapHomologicalComplex (.down ℤ) ⋙
      flipFunctor C (.down ℤ) (.down ℤ)

variable (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ))

/-- The quotient comparison is the native nested truncation map on every row. -/
def smartFirstColumnComparison {q r : ℤ} (hqr : q ≤ r) :
    smartFirstColumnCap M r ⟶ smartFirstColumnCap M q :=
  (flipFunctor C (.down ℤ) (.down ℤ)).map
    ((NatTrans.mapHomologicalComplex
      (truncGEComparisonNatTrans (smartFirstColumnEmbedding q) (smartFirstColumnEmbedding r)
        (smartFirstColumnEmbedding_range_mono hqr)) (.down ℤ)).app M.flip)

/-- The cap comparison factors the original projection. -/
@[reassoc]
theorem smartFirstColumnProjection_comparison {q r : ℤ} (hqr : q ≤ r) :
    smartFirstColumnProjection M r ≫ smartFirstColumnComparison M hqr =
      smartFirstColumnProjection M q := by
  ext i k
  change (πTruncGE (M.flip.X k) (smartFirstColumnEmbedding r)).f i ≫
      (truncGEComparison (smartFirstColumnEmbedding q) (smartFirstColumnEmbedding r)
        (M.flip.X k) (smartFirstColumnEmbedding_range_mono hqr)).f i =
      (πTruncGE (M.flip.X k) (smartFirstColumnEmbedding q)).f i
  exact HomologicalComplex.congr_hom
    (πTruncGE_truncGEComparison (smartFirstColumnEmbedding q) (smartFirstColumnEmbedding r)
      (M.flip.X k) (smartFirstColumnEmbedding_range_mono hqr)) i

/-- Each cell of the cap comparison is epi by its quotient-projection square. -/
theorem smartFirstColumnComparison_cell_epi {q r : ℤ} (hqr : q ≤ r) (i k : ℤ) :
    Epi (((smartFirstColumnComparison M hqr).f i).f k) := by
  constructor
  intro T f g h
  haveI := smartFirstColumnProjection_cell_epi M q i k
  apply (cancel_epi (((smartFirstColumnProjection M q).f i).f k)).1
  have h' := congrArg (fun m => ((smartFirstColumnProjection M r).f i).f k ≫ m) h
  have hw : ((smartFirstColumnProjection M r).f i).f k ≫
      ((smartFirstColumnComparison M hqr).f i).f k =
      ((smartFirstColumnProjection M q).f i).f k :=
    HomologicalComplex.congr_hom
      (HomologicalComplex.congr_hom (smartFirstColumnProjection_comparison M hqr) i) k
  simpa only [← Category.assoc, hw] using h'

/-- The original cap projection is epi as a morphism of bicomplexes. -/
instance smartFirstColumnProjection_epi (q : ℤ) : Epi (smartFirstColumnProjection M q) :=
  HomologicalComplex.epi_of_epi_f _ (fun i =>
    HomologicalComplex.epi_of_epi_f _ (smartFirstColumnProjection_cell_epi M q i))

/-- Smart-cap comparisons are epimorphisms of the original bicomplexes. -/
instance smartFirstColumnComparison_epi {q r : ℤ} (hqr : q ≤ r) :
    Epi (smartFirstColumnComparison M hqr) :=
  HomologicalComplex.epi_of_epi_f _ (fun i =>
    HomologicalComplex.epi_of_epi_f _ (smartFirstColumnComparison_cell_epi M hqr i))

/-- Comparing a cap with itself gives its identity morphism. -/
theorem smartFirstColumnComparison_id (q : ℤ) :
    smartFirstColumnComparison M (q := q) (r := q) le_rfl = 𝟙 _ := by
  apply (cancel_epi (smartFirstColumnProjection M q)).1
  rw [smartFirstColumnProjection_comparison, Category.comp_id]

/-- Direct comparison equals comparison through any intermediate integer cap. -/
theorem smartFirstColumnComparison_comp {q r s : ℤ} (hqr : q ≤ r) (hrs : r ≤ s) :
    smartFirstColumnComparison M hrs ≫ smartFirstColumnComparison M hqr =
      smartFirstColumnComparison M (le_trans hqr hrs) := by
  apply (cancel_epi (smartFirstColumnProjection M s)).1
  rw [← Category.assoc, smartFirstColumnProjection_comparison,
    smartFirstColumnProjection_comparison, smartFirstColumnProjection_comparison]

variable {M} {N : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}

/-- Original bicomplex morphisms commute with the cap projections. -/
@[reassoc]
theorem smartFirstColumnProjection_naturality (f : M ⟶ N) (q : ℤ) :
    smartFirstColumnProjection M q ≫ (smartFirstColumnCapFunctor q).map f =
      f ≫ smartFirstColumnProjection N q := by
  ext i k
  change (πTruncGE (M.flip.X k) (smartFirstColumnEmbedding q)).f i ≫
      (truncGEMap (((flipFunctor C (.down ℤ) (.down ℤ)).map f).f k)
        (smartFirstColumnEmbedding q)).f i =
      (((flipFunctor C (.down ℤ) (.down ℤ)).map f).f k).f i ≫
        (πTruncGE (N.flip.X k) (smartFirstColumnEmbedding q)).f i
  exact HomologicalComplex.congr_hom
    (πTruncGE_naturality (((flipFunctor C (.down ℤ) (.down ℤ)).map f).f k)
      (smartFirstColumnEmbedding q)) i

/-- Quotient comparisons are natural in every original bicomplex morphism. -/
@[reassoc]
theorem smartFirstColumnComparison_naturality (f : M ⟶ N) {q r : ℤ} (hqr : q ≤ r) :
    (smartFirstColumnCapFunctor r).map f ≫ smartFirstColumnComparison N hqr =
      smartFirstColumnComparison M hqr ≫ (smartFirstColumnCapFunctor q).map f := by
  ext i k
  change (truncGEMap (((flipFunctor C (.down ℤ) (.down ℤ)).map f).f k)
      (smartFirstColumnEmbedding r)).f i ≫
      (truncGEComparison (smartFirstColumnEmbedding q) (smartFirstColumnEmbedding r)
        (N.flip.X k) (smartFirstColumnEmbedding_range_mono hqr)).f i =
      (truncGEComparison (smartFirstColumnEmbedding q) (smartFirstColumnEmbedding r)
        (M.flip.X k) (smartFirstColumnEmbedding_range_mono hqr)).f i ≫
      (truncGEMap (((flipFunctor C (.down ℤ) (.down ℤ)).map f).f k)
        (smartFirstColumnEmbedding q)).f i
  exact HomologicalComplex.congr_hom
    (truncGEComparison_naturality (smartFirstColumnEmbedding q) (smartFirstColumnEmbedding r)
      (((flipFunctor C (.down ℤ) (.down ℤ)).map f).f k)
      (smartFirstColumnEmbedding_range_mono hqr)) i

/-- The same quotient comparisons form a natural transformation of cap functors. -/
def smartFirstColumnComparisonNatTrans {q r : ℤ} (hqr : q ≤ r) :
    smartFirstColumnCapFunctor (C := C) r ⟶ smartFirstColumnCapFunctor q where
  app M := smartFirstColumnComparison M hqr
  naturality f := smartFirstColumnComparison_naturality f hqr

section ActualTotals

variable [HasColimits C] (M) [M.HasTotal (.down ℤ)]

/-- The total comparison is the total map of the bicomplex quotient. -/
def smartFirstColumnTotalComparison {q r : ℤ} (hqr : q ≤ r) :
    (smartFirstColumnCap M r).total (.down ℤ) ⟶
      (smartFirstColumnCap M q).total (.down ℤ) :=
  total.map (smartFirstColumnComparison M hqr) (.down ℤ)

/-- The total comparison factors the original total projection. -/
@[reassoc]
theorem smartFirstColumnTotalProjection_comparison {q r : ℤ} (hqr : q ≤ r) :
    smartFirstColumnTotalProjection M r ≫ smartFirstColumnTotalComparison M hqr =
      smartFirstColumnTotalProjection M q := by
  dsimp only [smartFirstColumnTotalProjection, smartFirstColumnTotalComparison]
  rw [← total.map_comp, smartFirstColumnProjection_comparison]

/-- Each total component of the cap comparison is epi. -/
theorem smartFirstColumnTotalComparison_component_epi {q r : ℤ} (hqr : q ≤ r) (n : ℤ) :
    Epi ((smartFirstColumnTotalComparison M hqr).f n) :=
  totalMapComponent_epi_of_epi_components (.down ℤ) (smartFirstColumnComparison M hqr)
    (smartFirstColumnComparison_cell_epi M hqr) n

/-- The total comparison is epi on every coproduct component. -/
instance smartFirstColumnTotalComparison_epi {q r : ℤ} (hqr : q ≤ r) :
    Epi (smartFirstColumnTotalComparison M hqr) :=
  totalMap_epi_of_epi_components (.down ℤ) (smartFirstColumnComparison M hqr)
    (smartFirstColumnComparison_cell_epi M hqr)

/-- Identity of caps is retained by the total map. -/
theorem smartFirstColumnTotalComparison_id (q : ℤ) :
    smartFirstColumnTotalComparison M (q := q) (r := q) le_rfl = 𝟙 _ := by
  dsimp only [smartFirstColumnTotalComparison]
  rw [smartFirstColumnComparison_id, total.map_id]

/-- Integer cap composition is retained by the total map. -/
theorem smartFirstColumnTotalComparison_comp {q r s : ℤ} (hqr : q ≤ r) (hrs : r ≤ s) :
    smartFirstColumnTotalComparison M hrs ≫ smartFirstColumnTotalComparison M hqr =
      smartFirstColumnTotalComparison M (le_trans hqr hrs) := by
  dsimp only [smartFirstColumnTotalComparison]
  rw [← total.map_comp, smartFirstColumnComparison_comp]

/-- The comparison keeps the original coproduct-coordinate inclusions. -/
@[reassoc]
theorem smartFirstColumnTotalComparison_ι {q r : ℤ} (hqr : q ≤ r) (i k n : ℤ)
    (hik : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (i, k) = n) :
    (smartFirstColumnCap M r).ιTotal (.down ℤ) i k n hik ≫
        (smartFirstColumnTotalComparison M hqr).f n =
      ((smartFirstColumnComparison M hqr).f i).f k ≫
        (smartFirstColumnCap M q).ιTotal (.down ℤ) i k n hik :=
  HomologicalComplex₂.ιTotal_map (smartFirstColumnComparison M hqr) (.down ℤ) i k n hik

/-- Taking the opposite turns the quotient comparison into an increasing cap inclusion. -/
def smartFirstColumnTotalOppositeInclusion {q r : ℤ} (hqr : q ≤ r) :
    ((smartFirstColumnCap M q).total (.down ℤ)).op ⟶
      ((smartFirstColumnCap M r).total (.down ℤ)).op :=
  (HomologicalComplex.opFunctor C (.down ℤ)).map
    (Quiver.Hom.op (smartFirstColumnTotalComparison M hqr))

/-- The increasing inclusion is mono because the total comparison is cellwise epi. -/
instance smartFirstColumnTotalOppositeInclusion_mono {q r : ℤ} (hqr : q ≤ r) :
    Mono (smartFirstColumnTotalOppositeInclusion M hqr) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (Quiver.Hom.op ((smartFirstColumnTotalComparison M hqr).f n))
  haveI := smartFirstColumnTotalComparison_component_epi M hqr n
  infer_instance

/-- Every increasing cap inclusion has the same inclusion into the original opposite total. -/
@[reassoc]
theorem smartFirstColumnTotalOppositeInclusion_projection {q r : ℤ} (hqr : q ≤ r) :
    smartFirstColumnTotalOppositeInclusion M hqr ≫
        (HomologicalComplex.opFunctor C (.down ℤ)).map
          (Quiver.Hom.op (smartFirstColumnTotalProjection M r)) =
      (HomologicalComplex.opFunctor C (.down ℤ)).map
        (Quiver.Hom.op (smartFirstColumnTotalProjection M q)) := by
  dsimp only [smartFirstColumnTotalOppositeInclusion]
  rw [← Functor.map_comp]
  exact congrArg
    (fun f => (HomologicalComplex.opFunctor C (.down ℤ)).map (Quiver.Hom.op f))
    (smartFirstColumnTotalProjection_comparison M hqr)

end ActualTotals

end HomologicalComplex₂
