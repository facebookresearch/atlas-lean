/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.ReindexedClusterValues
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! # Mixed multiplicities, omitted indices, and preservation of sequence limits -/

open Set Function Filter Topology

namespace ReindexedClusterValuesTest

-- Lebl I v6.3, §7.3, Ex. 7.3.5, p. 277. Injectivity suffices without monotonicity.
example {X : Type*} [MetricSpace X] (u : ℕ → X) (x : X) (p : ℕ → ℕ) (hp : Injective p)
    (hu : Tendsto u atTop (𝓝 x)) : Tendsto (u ∘ p) atTop (𝓝 x) := hu.comp hp.nat_tendsto_atTop

-- Every index occurs once on the left; every right index repeats the exceptional index zero.
private def repeatZero : ℕ ⊕ ℕ → ℕ := Sum.elim id (fun _ ↦ 0)

private theorem repeats : {b | (repeatZero ⁻¹' {b}).Infinite} = ({0} : Set ℕ) := by
  ext b
  constructor
  · intro h
    by_contra hb
    have hs : repeatZero ⁻¹' {b} ⊆ {Sum.inl b} := by
      rintro (n | n) hn
      · exact congrArg Sum.inl (show n = b from hn)
      · exact (hb (show 0 = b from hn).symm).elim
    exact h ((finite_singleton _).subset hs)
  · rintro rfl
    exact infinite_of_injective_forall_mem (f := (Sum.inr : ℕ → ℕ ⊕ ℕ)) Sum.inr_injective
      (fun _ ↦ rfl)

private theorem visits : range repeatZero = univ := eq_univ_of_forall fun n ↦ ⟨Sum.inl n, rfl⟩

-- The ordinary sequence 1/(n+1) tends to zero. Repeating index zero adds precisely one
-- additional cluster value; all other indices remain visited, without any repetitions.
example : {y | MapClusterPt y cofinite ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ repeatZero)} =
    {(0 : ℝ), 1} := by
  let u (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 (y : ℝ) : MapClusterPt y atTop u ↔ y = 0 := by
    constructor
    · intro h
      obtain ⟨v, hv, htop⟩ := h.exists_seq_tendsto
      exact tendsto_nhds_unique hv (hu.comp htop)
    · rintro rfl; exact hu.mapClusterPt
  ext y
  change MapClusterPt y cofinite (u ∘ repeatZero) ↔ y ∈ _
  rw [mapClusterPt_comp_cofinite_iff, repeats, visits, principal_univ, inf_top_eq,
    Nat.cofinite_eq_atTop, h0]
  simp [u]

-- In particular, surjectivity cannot replace finite fibers in a universal limit test.
example : ¬ ∀ u : ℕ → Bool, Tendsto (u ∘ repeatZero) cofinite (𝓝 true) ↔
    Tendsto u cofinite (𝓝 true) := by
  intro h
  have hz : (repeatZero ⁻¹' {0}).Infinite := by
    change 0 ∈ {b | (repeatZero ⁻¹' {b}).Infinite}
    rw [repeats]
    rfl
  exact hz (((cofinite_reindex_boolean_tests_iff repeatZero).mp h).2 0)

-- Conversely an injection that misses infinitely many indices preserves but does not reflect
-- all limits. For the even-index map the omitted odd indices form an infinite subset.
example : ¬ ∀ u : ℕ → Bool, Tendsto (u ∘ (fun n : ℕ ↦ 2 * n)) cofinite (𝓝 true) ↔
    Tendsto u cofinite (𝓝 true) := by
  intro h
  have hi : (range (fun n : ℕ ↦ 2 * n))ᶜ.Infinite :=
    infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
      (fun a b he ↦ by change 2 * a + 1 = 2 * b + 1 at he; omega)
      (fun n ⟨m, hm⟩ ↦ by change 2 * m = 2 * n + 1 at hm; omega)
  exact hi (((cofinite_reindex_boolean_tests_iff _).mp h).1)

-- Deleting just the first term preserves the equivalence in both directions.
example (u : ℕ → Bool) :
    Tendsto (u ∘ Nat.succ) cofinite (𝓝 true) ↔ Tendsto u cofinite (𝓝 true) := by
  apply (cofinite_reindex_boolean_tests_iff _).2 _ u
  constructor
  · have he : (range Nat.succ)ᶜ = ({0} : Set ℕ) := by ext n; simp [Nat.range_succ]
    rw [he]
    exact finite_singleton _
  · intro b
    exact (finite_singleton b).preimage Nat.succ_injective.injOn

end ReindexedClusterValuesTest
