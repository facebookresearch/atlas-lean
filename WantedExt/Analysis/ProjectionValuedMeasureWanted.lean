/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

@[expose] public section

namespace WantedExt.Analysis.ProjectionValuedMeasureWanted

open scoped BigOperators

universe u v

/-- **Projection-valued measures on a complex Hilbert space.** The desired data is a predicate
on maps from measurable sets to bounded operators, together with its exact characterization.
Such a map is a normalized projection-valued measure precisely when every value is an orthogonal
projection, the empty set maps to zero, the whole space maps to the identity, intersections map
to operator products, and every disjoint measurable sequence is countably additive after
application to each vector. The partial sums converge in the Hilbert norm, so this is strong
operator countable additivity. `IsStarProjection` uses the bounded operator's adjoint as its star.

The Hilbert space may be nonseparable or zero, and the measurable space may be empty. This
specifies which maps are projection-valued measures without asserting that such a map exists.

Source: John B. Conway, *A Course in Functional Analysis*, second edition, Graduate Texts in
Mathematics 96, Springer, 1990, Chapter IX, §1, Definition 1.1 and Lemma 1.9. -/
public def_wanted projection_valued_measure
    (X : Type u) [MeasurableSpace X]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    { isPVM : ({s : Set X // MeasurableSet s} → H →L[ℂ] H) → Prop //
      ∀ P, isPVM P ↔
        (∀ E, IsStarProjection (P E)) ∧
        P ⟨∅, MeasurableSet.empty⟩ = 0 ∧
        P ⟨Set.univ, MeasurableSet.univ⟩ = 1 ∧
        (∀ E F, P ⟨E.val ∩ F.val, E.property.inter F.property⟩ = P E * P F) ∧
        (∀ (E : ℕ → {s : Set X // MeasurableSet s}),
          Pairwise (fun m n => Disjoint (E m).val (E n).val) →
          ∀ x : H,
            Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, P (E n) x)
              Filter.atTop
              (nhds (P ⟨⋃ n, (E n).val, MeasurableSet.iUnion (fun n => (E n).property)⟩ x))) }

end WantedExt.Analysis.ProjectionValuedMeasureWanted
