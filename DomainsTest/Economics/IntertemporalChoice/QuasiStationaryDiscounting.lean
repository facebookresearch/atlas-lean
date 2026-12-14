/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Economics.IntertemporalChoice.QuasiStationaryDiscounting
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

namespace MathlibExt.Economics.IntertemporalChoice

open MathlibExt.DiscountedSum Filter
open scoped Topology

private lemma summable_tail_converges_and_value {B : Type*} (u v : B → ℝ) (δ : ℝ)
    (x : ℕ → B) (h : Summable fun n : ℕ => δ ^ n * v (x (n + 1))) :
    TailConverges v δ x ∧
      streamValue u v δ x = u (x 0) + δ * discountedValue δ (fun n => v (x (n + 1))) := by
  have hlim : Tendsto (truncatedValue δ fun n => v (x (n + 1))) atTop
      (𝓝 (discountedValue δ fun n => v (x (n + 1)))) := h.hasSum.tendsto_sum_nat
  exact ⟨⟨_, hlim⟩, by rw [streamValue, hlim.limUnder_eq]⟩

private abbrev C := Set.Icc (0 : ℝ) 1

private def zero : C := ⟨0, by simp⟩
private def one : C := ⟨1, by simp⟩

private def allStreams : StreamDomain C where
  streams := Set.univ
  truncate_mem _ _ _ := Set.mem_univ _
  prepend_mem _ _ _ := Set.mem_univ _

private def u (c : C) : ℝ := -c.val
private def v (c : C) : ℝ := c.val

private noncomputable def ranks (x y : allStreams.streams) : Prop :=
  streamValue u v (1 / 2) y ≤ streamValue u v (1 / 2) x

private lemma ranks_represented : Represents allStreams ranks u v (1 / 2) := by
  refine ⟨continuous_subtype_val.neg, continuous_subtype_val, ⟨zero, one, ?_⟩,
    ⟨zero, one, ?_⟩, by norm_num, by norm_num, ?_, fun _ _ => Iff.rfl⟩
  · norm_num [u, zero, one]
  · norm_num [v, zero, one]
  · intro x
    refine (summable_tail_converges_and_value u v (1 / 2) x.val ?_).1
    apply summable_discounted (by norm_num) (by norm_num) (M := 1)
    intro n
    exact (abs_of_nonneg (x.val (n + 1)).property.1).trans_le (x.val (n + 1)).property.2

private lemma constant_value (c : C) : streamValue u v (1 / 2) (allStreams.constant c) = 0 := by
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  rw [(summable_tail_converges_and_value u v (1 / 2) (allStreams.constant c).val
    (hgeo.mul_right c.val).summable).2]
  change -c.val + (1 / 2 : ℝ) * (∑' n : ℕ, (1 / 2 : ℝ) ^ n * c.val) = 0
  rw [(hgeo.mul_right c.val).tsum_eq]
  ring

private def firstOnly : allStreams.streams := allStreams.prepend one (allStreams.constant zero)

private lemma firstOnly_value : streamValue u v (1 / 2) firstOnly = -1 := by
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * v (firstOnly.val (n + 1)) := by
    change Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * 0)
    simp
  rw [(summable_tail_converges_and_value u v (1 / 2) firstOnly.val hs).2]
  change -(1 : ℝ) + (1 / 2 : ℝ) * (∑' n : ℕ, (1 / 2 : ℝ) ^ n * 0) = -1
  simp

-- Even with a connected prize interval and bounded streams, a representation can fail Axiom 5.
example : IsConnected (Set.Icc (0 : ℝ) 1) ∧ TopologicalSpace.SeparableSpace C ∧
    Represents allStreams ranks u v (1 / 2) ∧ ¬ SatisfiesAxioms allStreams ranks := by
  refine ⟨isConnected_Icc (by norm_num), inferInstance, ranks_represented, ?_⟩
  intro h
  obtain ⟨c, hc, _⟩ := h.constantEquivalence firstOnly
  change streamValue u v (1 / 2) (allStreams.constant c) ≤ streamValue u v (1 / 2) firstOnly at hc
  rw [constant_value, firstOnly_value] at hc
  norm_num at hc

end MathlibExt.Economics.IntertemporalChoice
