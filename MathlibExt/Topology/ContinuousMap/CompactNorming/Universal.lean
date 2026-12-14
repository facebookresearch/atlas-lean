/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Interval
import Mathlib.Tactic

/-!
# A single test target for the compact-open sup topology
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

universe u v
variable {X : Type u} [TopologicalSpace X]

lemma metric_transfer {Y : Type v} [MetricSpace Y]
    (h : IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ I) → C(X, I))) :
    IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Y) → C(X, Y)) := by
  obtain ⟨K,ck,im⟩ := (interval_test X).1.mp h
  exact embedding_of_cover ck ((shadow_full ck).mpr im)

/-- **Compactness of a completely regular space is detected by the sup topology on interval maps.**
On a completely regular source the canonical map from sup-metric bounded interval
maps to compact-open interval maps is a topological embedding if and only if the source is
compact. No separate Hausdorff assumption is needed.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem regular_iff (X : Type*) [TopologicalSpace X] [CompletelyRegularSpace X] :
    IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ I) → C(X, I)) ↔
      CompactSpace X := by
  rw [(interval_test X).1]; constructor
  · rintro ⟨K,_,h⟩; apply isCompact_univ_iff.mp; apply isInducing_stoneCechUnit.isCompact_iff.mpr
    have all : stoneCechUnit '' (univ : Set X) = univ :=
      eq_univ_of_univ_subset (h ▸ image_mono (subset_univ K))
    rw [all]; exact isCompact_univ
  · intro h; exact ⟨univ,isCompact_univ,(shadow_full isCompact_univ).mp fun x => ⟨x,trivial,rfl⟩⟩

end ContinuousMap.CompactNorming
