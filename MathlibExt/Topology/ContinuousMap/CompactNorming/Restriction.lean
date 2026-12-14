/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Shadow
import Mathlib.Tactic

/-!
# Recovering the sup metric by restriction
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

lemma forget_cont : Continuous (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Y) → C(X, Y)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_eval

/-- **Restriction to a set meeting every functional fiber preserves the sup distance.**
If each source point has the same Stone–Čech image as a point of the set, restricting two
bounded continuous maps into a metric space preserves their distance exactly. Compactness
of the set is not needed for this isometry.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem restrict_isometry {K : Set X} (h : Covers K) :
    Isometry (fun f : X →ᵇ Y => f.domRestrict K) := by
  apply Isometry.of_dist_eq; intro f g; apply le_antisymm
  · exact ((lipschitz_compContinuous ((ContinuousMap.id X).restrict K)).dist_le_mul f g).trans_eq
      (one_mul _)
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr; intro x
    obtain ⟨y,hy,e⟩ := h x
    rw [← fiber_value f.continuous e,← fiber_value g.continuous e]
    exact dist_coe_le_dist (f := f.domRestrict K) (g := g.domRestrict K) ⟨y,hy⟩

/-- **One compact functional cover gives compact-open control for every metric target.**
If a compact subset meets every Stone–Čech fiber over the source, the forgetful map from
bounded continuous maps with the sup metric to all continuous maps with the compact-open
topology is a topological embedding, for every metric target. This compares topologies on
the same bounded maps.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem embedding_of_cover {K : Set X} (ck : IsCompact K) (h : Covers K) :
    IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Y) → C(X, Y)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let read : C(X, Y) → (K →ᵇ Y) := fun f => isometryEquivBoundedOfCompact K Y (f.restrict K)
  have c : Continuous read := (isometryEquivBoundedOfCompact K Y).continuous.comp
    (continuous_restrict K)
  exact IsEmbedding.of_comp forget_cont c (restrict_isometry (Y := Y) h).isEmbedding

end ContinuousMap.CompactNorming
