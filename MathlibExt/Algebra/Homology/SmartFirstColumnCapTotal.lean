/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalMapEpimorphism
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
meta import Lean.Elab.Tactic.Omega

/-!
# Smart original-column caps and the opposite product total

Smart truncation is applied to the original-column direction of each row.
Its projection is epi on every cell. The total projection is an epimorphism
with components determined by the coproduct inclusions. Passing to the
opposite category gives an inclusion into the original product total.
The caps and total inclusions use the original bicomplex and its native
row truncation maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native smart-cap embedding keeps the original integer columns at most q. -/
abbrev smartFirstColumnEmbedding (q : ℤ) : (.up ℕ).Embedding (.down ℤ) :=
  (ComplexShape.embeddingUpIntLE q).op

/-- The smart-cap functor preserves zero morphisms. -/
instance smartFirstColumnCap_preservesZero (q : ℤ) :
    Functor.PreservesZeroMorphisms ((smartFirstColumnEmbedding q).truncGEFunctor C) where
  map_zero K L := by
    apply (cancel_epi (HomologicalComplex.πTruncGE K (smartFirstColumnEmbedding q))).1
    have h := ((smartFirstColumnEmbedding q).πTruncGENatTrans C).naturality (0 : K ⟶ L)
    change (0 : K ⟶ L) ≫ HomologicalComplex.πTruncGE L (smartFirstColumnEmbedding q) =
      HomologicalComplex.πTruncGE K (smartFirstColumnEmbedding q) ≫
        ((smartFirstColumnEmbedding q).truncGEFunctor C).map (0 : K ⟶ L) at h
    simpa only [zero_comp, comp_zero] using h.symm

variable (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ))

/-- The smart cap is the native truncation of the original-column rows. -/
def smartFirstColumnCap (q : ℤ) : HomologicalComplex₂ C (.down ℤ) (.down ℤ) :=
  ((((smartFirstColumnEmbedding q).truncGEFunctor C).mapHomologicalComplex (.down ℤ)).obj
    M.flip).flip

/-- The original native row projections give the bicomplex projection. -/
def smartFirstColumnProjection (q : ℤ) : M ⟶ smartFirstColumnCap M q :=
  (HomologicalComplex₂.flipFunctor C (.down ℤ) (.down ℤ)).map
    ((NatTrans.mapHomologicalComplex
      ((smartFirstColumnEmbedding q).πTruncGENatTrans C) (.down ℤ)).app M.flip)

/-- Every cell of the original smart-cap projection is epi. -/
theorem smartFirstColumnProjection_cell_epi (q i r : ℤ) :
    Epi (((smartFirstColumnProjection M q).f i).f r) := by
  change Epi ((HomologicalComplex.πTruncGE (M.flip.X r) (smartFirstColumnEmbedding q)).f i)
  infer_instance

/-- The cap vanishes in integer columns strictly above its cutoff. -/
theorem smartFirstColumnCap_isZero_above (q i r : ℤ) (hqi : q < i) :
    IsZero (((smartFirstColumnCap M q).X i).X r) := by
  change IsZero (((M.flip.X r).truncGE (smartFirstColumnEmbedding q)).X i)
  exact isZero_X_of_isStrictlySupported _ (smartFirstColumnEmbedding q) i (by
    intro n h
    change q - (n : ℤ) = i at h
    omega)

section ActualTotals

variable [HasColimits C]

/-- The cap total exists by ordinary source-category coproducts. -/
instance smartFirstColumnCap_hasTotal (q : ℤ) : (smartFirstColumnCap M q).HasTotal (.down ℤ) := by
  intro n
  infer_instance

variable [M.HasTotal (.down ℤ)]

/-- This is the total map of the original smart-cap projection with the given original total. -/
def smartFirstColumnTotalProjection (q : ℤ) :
    M.total (.down ℤ) ⟶ (smartFirstColumnCap M q).total (.down ℤ) :=
  total.map (smartFirstColumnProjection M q) (.down ℤ)

/-- Each total component projection is epi. -/
theorem smartFirstColumnTotalProjection_component_epi (q n : ℤ) :
    Epi ((smartFirstColumnTotalProjection M q).f n) :=
  totalMapComponent_epi_of_epi_components (.down ℤ) (smartFirstColumnProjection M q)
    (smartFirstColumnProjection_cell_epi M q) n

/-- The smart-cap total projection is epi. -/
instance smartFirstColumnTotalProjection_epi (q : ℤ) :
    Epi (smartFirstColumnTotalProjection M q) :=
  totalMap_epi_of_epi_components (.down ℤ) (smartFirstColumnProjection M q)
    (smartFirstColumnProjection_cell_epi M q)

/-- The total projection retains every original total coordinate inclusion. -/
@[reassoc]
theorem smartFirstColumnTotalProjection_ι (q i r n : ℤ)
    (hir : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (i, r) = n) :
    M.ιTotal (.down ℤ) i r n hir ≫ (smartFirstColumnTotalProjection M q).f n =
      ((smartFirstColumnProjection M q).f i).f r ≫
        (smartFirstColumnCap M q).ιTotal (.down ℤ) i r n hir :=
  HomologicalComplex₂.ιTotal_map (smartFirstColumnProjection M q) (.down ℤ) i r n hir

end ActualTotals

end HomologicalComplex₂
