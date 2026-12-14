/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Universal
public import MathlibExt.Topology.ContinuousMap.CompactNorming.Escape
import Mathlib.Tactic

/-!
# Which metric targets can detect failure
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [MetricSpace Y]

private def along (γ : C(I, Y)) (f : C(X, I)) : X →ᵇ Y := (mkOfCompact γ).compContinuous f

/-- **Any path with distinct endpoints tests the compact-open sup topology.**
For a metric target containing a path between distinct points, agreement between the sup and
induced compact-open topologies on bounded continuous maps is equivalent to the existence of
one compact set covering all Stone–Čech fibers over the source. The path need not be injective.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem path_target (γ : C(I, Y)) (ne : γ 0 ≠ γ 1) :
    IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Y) → C(X, Y)) ↔
      ∃ K : Set X, IsCompact K ∧ Covers K := by
  refine ⟨fun h => ?_,fun ⟨_,ck,hit⟩ => embedding_of_cover ck hit⟩
  by_contra fail; obtain ⟨f,hf,lim⟩ := escape_net fail
  let z : X →ᵇ Y := along γ (const X 0)
  have c : Continuous (fun v : C(X, I) => γ.comp v) := continuous_postcomp γ
  have supLim : Tendsto (fun K => along γ (f K)) atTop (𝓝 z) :=
    h.isInducing.tendsto_nhds_iff.mpr ((c.tendsto _).comp lim)
  have smalls : ∀ᶠ K in atTop, dist (along γ (f K)) z < dist (γ 1) (γ 0) :=
    supLim (ball_mem_nhds z (dist_pos.mpr ne.symm))
  obtain ⟨K,small⟩ := smalls.exists
  obtain ⟨x,hx⟩ := (hf K).2.1
  have step := dist_coe_le_dist (f := along γ (f K)) (g := z) x
  change dist (γ (f K x)) (γ 0) ≤ _ at step; rw [hx] at step
  exact not_lt_of_ge step small

/-- **The unit interval tests agreement of the two topologies for all metric targets.**
For a fixed source, the sup topology is the induced compact-open topology for every metric
target if and only if it is so for the unit interval. A compact set witnessing the interval
criterion works for all metric targets, including spaces with no nonconstant paths.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem universal_test : (∀ (Z : Type v) [MetricSpace Z], IsEmbedding
    (BoundedContinuousFunction.toContinuousMap : (X →ᵇ Z) → C(X, Z))) ↔
    IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ I) → C(X, I)) := by
  refine ⟨fun h => ?_,fun h _ _ => metric_transfer h⟩
  let γ : C(I, ULift.{v} I) := ⟨ULift.up,continuous_uliftUp⟩
  have ne : γ 0 ≠ γ 1 := fun e => zero_ne_one (congrArg ULift.down e)
  obtain ⟨K,ck,hit⟩ := (path_target (X := X) γ ne).mp (h _)
  exact embedding_of_cover ck hit

end ContinuousMap.CompactNorming
