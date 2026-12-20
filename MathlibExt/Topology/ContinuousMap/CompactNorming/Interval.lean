/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Restriction
import Mathlib.Tactic

/-!
# The unit interval detects compact norming sets
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

variable {X : Type*} [TopologicalSpace X]

lemma interval_bound (y z : I) : dist y z ≤ 1 := Real.dist_le_of_mem_Icc_01 y.property z.property

/-- The equivalence between continuous maps `X → [0, 1]` and bounded continuous maps
`X →ᵇ [0, 1]`: a continuous map is viewed as a bounded one with bound 1, and a bounded one is
sent to its underlying continuous map. -/
@[expose]
def pack (X : Type*) [TopologicalSpace X] : C(X, I) ≃ (X →ᵇ I) where
  toFun f := mkOfBound f 1 fun x y => interval_bound (f x) (f y)
  invFun := BoundedContinuousFunction.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl

lemma packed_zero_dist {f : C(X, I)} {x : X} (fx : f x = 1) :
    dist (pack X f) (pack X (const X 0)) = 1 := by
  apply le_antisymm ((BoundedContinuousFunction.dist_le zero_le_one).mpr fun _ => interval_bound ..)
  have h := dist_coe_le_dist (f := pack X f) (g := pack X (const X 0)) x
  change dist (f x) (0 : I) ≤ _ at h; rw [fx] at h
  exact h.trans_eq' (by norm_num [Subtype.dist_eq])

lemma test_at_zero (h : ContinuousAt (pack X) (const X 0)) :
    ∃ K : Set X, IsCompact K ∧ Covers K := by
  have small := h (ball_mem_nhds (pack X (const X 0)) zero_lt_one)
  obtain ⟨⟨K,U⟩,⟨ck,hU⟩,sub⟩ := (((𝓝 (0 : I)).basis_sets).nhds_continuousMapConst
    (X := X)).mem_iff.mp small
  refine ⟨K,ck,(shadow_test ck).1.mpr ?_⟩; intro f hz x fx
  have hit : MapsTo f K U := fun y hy => (hz y hy) ▸ mem_of_mem_nhds hU
  have d : dist (pack X f) (pack X (const X 0)) < 1 := sub hit
  rw [packed_zero_dist fx] at d; exact lt_irrefl _ d

/-- **Compact-open control of the sup metric is detected by one compact Stone–Čech image.**
For any space, the sup distance on its continuous interval-valued maps gives
the compact-open topology exactly when some compact subset maps onto its Stone–Čech
compactification. Continuity from compact-open to sup at the single constant zero map
already suffices.

Source: Derived in connection with the counterexample posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. -/
theorem interval_test (X : Type*) [TopologicalSpace X] :
    (IsEmbedding (BoundedContinuousFunction.toContinuousMap : (X →ᵇ I) → C(X, I)) ↔
      ∃ K : Set X, IsCompact K ∧ stoneCechUnit '' K = univ) ∧
    (ContinuousAt (pack X) (const X 0) ↔ ∃ K : Set X, IsCompact K ∧ Covers K) := by
  have back {K : Set X} (ck : IsCompact K) (h : Covers K) : Continuous (pack X) :=
    (embedding_of_cover (Y := I) ck h).isInducing.continuous_iff.mpr continuous_id
  constructor
  · constructor
    · intro h; have c : Continuous (pack X) := h.isInducing.continuous_iff.mpr continuous_id
      obtain ⟨K,ck,hit⟩ := test_at_zero c.continuousAt; exact ⟨K,ck,(shadow_full ck).mp hit⟩
    · rintro ⟨K,ck,im⟩; exact embedding_of_cover ck ((shadow_full ck).mpr im)
  · exact ⟨test_at_zero,fun ⟨_,ck,h⟩ => (back ck h).continuousAt⟩

end ContinuousMap.CompactNorming
