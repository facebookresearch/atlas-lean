/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceProjection
public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenDerivedEnrichedComposition
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedEnrichedChoiceCoherence

/-!
# Enriched derived composition with a produced monoidal weak projection

The source tensor criteria and original parameter Q construct the monoidal
localization and its full lax projection. The original tensor/cotensor data
construct full Hom class compatibility by adjunction lifting and the model
factorizations. These producers then supply the exact inputs for the chosen
derived enriched composition and coherent replacement-change constructions.

No target monoidal structure, lax projection, SM7 result, derived Hom Iso,
composition or coherence dictionary is a supplied field. A native instance
must earn the source tensor criteria and pointset tensor/cotensor data from
its actual model and original scalar maps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory MonoidalCategory

namespace HomotopicalAlgebra.ProducedDerivedEnrichedComposition

variable {V : Type uV} [Category.{vV} V] [ModelCategory V] [MonoidalCategory V]
  [DerivedTensorSource.TensorCriteria V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  (qv : CofibrantReplacementData (C := V))
  (qc : CofibrantReplacementData (C := C))
  (rc : FibrantReplacementData (C := C))
  (d : EnrichedHomClassesFromAdjunctions.PointsetData (V := V) (C := C))

/-- All target monoidal and Hom compatibility structures are produced before composition. -/
@[instance_reducible]
def enrichment :
    letI : MonoidalCategory (weakEquivalences V).Localization :=
      DerivedTensorSource.MonoidalHo.monoidalCategory qv
    EnrichedCategory (weakEquivalences V).Localization (weakEquivalences C).Localization := by
  let : MonoidalCategory (weakEquivalences V).Localization :=
    DerivedTensorSource.MonoidalHo.monoidalCategory qv
  let : (weakEquivalences V).Q.LaxMonoidal :=
    DerivedTensorSource.MonoidalHo.projectionLaxMonoidal qv
  exact ChosenDerivedEnrichedComposition.fromPointset qc rc d

/-- Every original Q/R pair gets the coherent enrichment with the same produced scalar structure. -/
@[instance_reducible]
def choiceEnrichment (q₀ : CofibrantReplacementData (C := C))
    (r₀ : FibrantReplacementData (C := C)) :
    letI : MonoidalCategory (weakEquivalences V).Localization :=
      DerivedTensorSource.MonoidalHo.monoidalCategory qv
    EnrichedCategory (weakEquivalences V).Localization (weakEquivalences C).Localization := by
  let : MonoidalCategory (weakEquivalences V).Localization :=
    DerivedTensorSource.MonoidalHo.monoidalCategory qv
  let : (weakEquivalences V).Q.LaxMonoidal :=
    DerivedTensorSource.MonoidalHo.projectionLaxMonoidal qv
  exact DerivedEnrichedChoiceCoherence.enrichment q₀ r₀ qc rc
    (EnrichedHomClassesFromAdjunctions.compatibility d)

end HomotopicalAlgebra.ProducedDerivedEnrichedComposition
