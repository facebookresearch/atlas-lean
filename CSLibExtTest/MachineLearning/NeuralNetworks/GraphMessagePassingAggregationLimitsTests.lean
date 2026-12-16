/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingAggregationLimits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for mean, max, and ReLU aggregation limits -/

set_option autoImplicit false

namespace CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingAggregationLimitsTests

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

/-- A 3-vertex path, for the common-equitable lifting tests. -/
private def pathG3 : SimpleGraph (Fin 3) where
  Adj v w := (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- A 3-vertex triangle, for the common-equitable lifting tests. -/
private def triH3 : SimpleGraph (Fin 3) where
  Adj v w := v ≠ w
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance : DecidableRel pathG3.Adj := fun v w => by
  change Decidable ((v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ w = 2) ∨
    (v = 2 ∧ w = 1))
  infer_instance

private instance : DecidableRel triH3.Adj := fun v w => by
  change Decidable (v ≠ w)
  infer_instance

-- Mean aggregation of the empty multiset is zero.
example : meanAgg (fun x : ℕ => (x : ℝ)) 0 = 0 := by
  simp [meanAgg]

-- Coordinatewise max of the empty multiset is zero.
example : vecMax (fun (x : ℕ) (_ : Unit) => (x : ℝ)) 0 () = 0 := by
  simp [vecMax]

-- ReLU-sum aggregation of the empty multiset is zero.
example : reluSumAgg (0 : ℝ →ₗ[ℝ] (Unit → ℝ)) 0 = 0 := by
  simp [reluSumAgg]

-- Positive scaling preserves the distribution of a two-element multiset.
example : SameDistribution ({0, 1} : Multiset ℕ) (2 • ({0, 1} : Multiset ℕ)) :=
  sameDistribution_nsmul _ two_pos

-- Same distribution gives equal normalized counts at element zero.
example : (({0} : Multiset ℕ).count 0 : ℚ) / (({0} : Multiset ℕ).card : ℚ) =
    (({0, 0} : Multiset ℕ).count 0 : ℚ) / (({0, 0} : Multiset ℕ).card : ℚ) := by
  have h : SameDistribution ({0} : Multiset ℕ) ({0, 0} : Multiset ℕ) :=
    sameDistribution_nsmul _ two_pos
  exact (sameDistribution_iff_count_div _ _).mp h 0

-- Empty and singleton multisets differ in distribution. This would catch a
-- distribution check that ignores emptiness.
example : ¬ SameDistribution (0 : Multiset (Fin 2)) ({0} : Multiset (Fin 2)) := by
  intro h
  have hzero := h.1.mp rfl
  have hcard := congrArg Multiset.card hzero
  simp at hcard

-- Empty and singleton multisets differ in support. This would catch a support
-- check that ignores emptiness.
example : ¬ SameSupport (0 : Multiset (Fin 2)) ({0} : Multiset (Fin 2)) := by
  intro h
  have hmem : (0 : Fin 2) ∈ (0 : Multiset (Fin 2)) := (h 0).mpr (by decide)
  simp at hmem

-- The scalar encoder equalizes means on a same-distribution pair.
example : ∃ f : Fin 2 → ℝ,
    meanAgg f {0} = meanAgg f ({0, 0} : Multiset (Fin 2)) := by
  obtain ⟨f, hf⟩ := exists_meanAgg_eq_iff_sameDistribution (X := Fin 2)
  exact ⟨f, (hf _ _).mpr (sameDistribution_nsmul _ two_pos)⟩

-- Separating direction of the scalar mean encoder theorem on empty versus
-- singleton: the witness encoder gives different means. This would catch a mean
-- encoder that identifies them.
example : ∃ f : Fin 2 → ℝ,
    meanAgg f 0 ≠ meanAgg f ({0} : Multiset (Fin 2)) := by
  obtain ⟨f, hf⟩ := exists_meanAgg_eq_iff_sameDistribution (X := Fin 2)
  refine ⟨f, fun heq => ?_⟩
  have hns : ¬ SameDistribution (0 : Multiset (Fin 2)) ({0} : Multiset (Fin 2)) := by
    intro h
    have hzero := h.1.mp rfl
    have hcard := congrArg Multiset.card hzero
    simp at hcard
  exact hns ((hf _ _).mp heq)

-- The vector encoder separates singletons with distinct elements.
example : ∃ f : Fin 2 → Fin 1 → ℝ, meanAgg f {0} ≠ meanAgg f {1} := by
  obtain ⟨f, hf⟩ := exists_vec_meanAgg_eq_iff_sameDistribution (X := Fin 2) 1
  refine ⟨f, fun heq => ?_⟩
  have hns : ¬ SameDistribution ({0} : Multiset (Fin 2)) ({1} : Multiset (Fin 2)) := by
    intro h
    have hcard := h.2
    simp only [Multiset.card_singleton, one_smul, Multiset.singleton_inj] at hcard
    exact absurd hcard (by decide)
  exact hns ((hf _ _).mp heq)

-- Two of each of two colors versus three of each: counts 4 and 6 are in ratio
-- 2:3 rather than by integer scaling, yet the pair has the same distribution, so
-- the identity-feature means and maxes agree. This would catch mean aggregation
-- that only respects integer multiplicity scaling.
example : meanAgg (fun x : ℕ => (x : ℝ)) {0, 0, 1, 1} =
    meanAgg (fun x : ℕ => (x : ℝ)) {0, 0, 0, 1, 1, 1} ∧
    vecMax (fun (x : ℕ) (_ : Unit) => (x : ℝ)) {0, 0, 1, 1} =
    vecMax (fun (x : ℕ) (_ : Unit) => (x : ℝ)) {0, 0, 0, 1, 1, 1} := by
  have hdist : SameDistribution ({0, 0, 1, 1} : Multiset ℕ)
      ({0, 0, 0, 1, 1, 1} : Multiset ℕ) := by
    constructor
    · simp
    · decide
  exact ⟨meanAgg_eq_of_sameDistribution _ hdist,
    vecMax_eq_of_sameSupport _ hdist.sameSupport⟩

-- Neither 2:3 multiset is an integer scaling of the other. This justifies the
-- previous example: it is not covered by `sameDistribution_nsmul`.
example : (¬ ∃ k : ℕ, ({0, 0, 0, 1, 1, 1} : Multiset ℕ) = k • ({0, 0, 1, 1} : Multiset ℕ)) ∧
    (¬ ∃ k : ℕ, ({0, 0, 1, 1} : Multiset ℕ) = k • ({0, 0, 0, 1, 1, 1} : Multiset ℕ)) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have hcard := congrArg Multiset.card hk
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
      Multiset.card_nsmul] at hcard
    omega
  · intro h
    obtain ⟨k, hk⟩ := h
    have hcard := congrArg Multiset.card hk
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
      Multiset.card_nsmul] at hcard
    omega

-- `{0, 1}` versus `{0, 0, 1}`: different distributions, since the normalized
-- count at `0` is `1 / 2` versus `2 / 3`. This would catch a normalized-count
-- computation that drops multiplicities.
example : ¬ SameDistribution ({0, 1} : Multiset ℕ) ({0, 0, 1} : Multiset ℕ) := by
  intro h
  have h0 := (sameDistribution_iff_count_div _ _).mp h 0
  have hc1 : Multiset.count 0 ({0, 1} : Multiset ℕ) = 1 := by decide
  have hk1 : ({0, 1} : Multiset ℕ).card = 2 := by decide
  have hc2 : Multiset.count 0 ({0, 0, 1} : Multiset ℕ) = 2 := by decide
  have hk2 : ({0, 0, 1} : Multiset ℕ).card = 3 := by decide
  rw [hc1, hk1, hc2, hk2] at h0
  norm_num at h0

-- On `{0, 1}` versus `{0, 0, 1}` the maxes agree (same support) while the
-- identity-feature means differ (`1 / 2` versus `1 / 3`). This would catch max
-- depending on multiplicities or mean ignoring them.
example : vecMax (fun (x : ℕ) (_ : Unit) => (x : ℝ)) {0, 1} =
    vecMax (fun (x : ℕ) (_ : Unit) => (x : ℝ)) {0, 0, 1} ∧
    meanAgg (fun x : ℕ => (x : ℝ)) {0, 1} ≠
    meanAgg (fun x : ℕ => (x : ℝ)) {0, 0, 1} := by
  have hsupp : SameSupport ({0, 1} : Multiset ℕ) ({0, 0, 1} : Multiset ℕ) := by
    intro x
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    tauto
  refine ⟨vecMax_eq_of_sameSupport _ hsupp, ?_⟩
  simp only [meanAgg, smul_eq_mul, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    Multiset.card_cons, Multiset.card_singleton]
  norm_num

-- Max aggregation agrees on an explicit same-support pair.
example :
    vecMax (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) {0, 1} =
      vecMax (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) {0, 0, 1, 1} := by
  have hsupp : SameSupport ({0, 1} : Multiset (Fin 2))
      ({0, 0, 1, 1} : Multiset (Fin 2)) := by
    intro x
    fin_cases x <;> decide
  exact vecMax_eq_of_sameSupport _ hsupp

-- The coordinatewise max over `{0, 1}` is attained and equals `1`, using both
-- halves of `vecMax_isGreatest` (membership and the upper bound). This would
-- catch a max that is not attained or that ignores members.
example : vecMax (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) {0, 1} () = 1 := by
  have hne : ({0, 1} : Multiset (Fin 2)) ≠ 0 := by decide
  have hg := vecMax_isGreatest (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) hne ()
  obtain ⟨hmem, hle⟩ := hg
  have hub : (1 : ℝ) ≤ vecMax (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) {0, 1} () := by
    apply hle
    refine ⟨1, ?_, by simp⟩
    change (1 : Fin 2) ∈ ({0, 1} : Multiset (Fin 2))
    decide
  obtain ⟨z, _, hzeq⟩ := hmem
  fin_cases z
  · have hzeq0 : (0 : ℝ) =
        vecMax (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) {0, 1} () := by
      simpa using hzeq
    rw [← hzeq0] at hub
    norm_num at hub
  · have hzeq1 : (1 : ℝ) =
        vecMax (fun (x : Fin 2) (_ : Unit) => (x.val : ℝ)) {0, 1} () := by
      simpa using hzeq
    exact hzeq1.symm

-- Separating direction of the sequence-max encoder theorem on empty versus
-- singleton: the witness encoder gives different maxes. This would catch a max
-- encoder that identifies them.
example : ∃ f : Fin 2 → ℕ → ℝ,
    vecMax f 0 ≠ vecMax f ({0} : Multiset (Fin 2)) := by
  obtain ⟨f, hf⟩ := exists_vecMax_eq_iff_sameSupport (X := Fin 2)
  refine ⟨f, fun heq => ?_⟩
  have hns : ¬ SameSupport (0 : Multiset (Fin 2)) ({0} : Multiset (Fin 2)) := by
    intro h
    have hmem : (0 : Fin 2) ∈ (0 : Multiset (Fin 2)) := (h 0).mpr (by decide)
    simp at hmem
  exact hns ((hf _ _).mp heq)

-- Over the infinite type `ℕ`, every one-dimensional max encoder confuses some
-- pair with different supports. This would catch a finite-dimensional max
-- encoder claimed complete on infinite types.
example : ∀ f : ℕ → Fin 1 → ℝ, ∃ X₁ X₂ : Multiset ℕ,
    vecMax f X₁ = vecMax f X₂ ∧ ¬ SameSupport X₁ X₂ := by
  intro f
  by_contra hcon
  have hall : ∀ X₁ X₂ : Multiset ℕ,
      vecMax f X₁ = vecMax f X₂ → SameSupport X₁ X₂ := by
    intro X₁ X₂ heq
    by_contra hns
    exact hcon ⟨X₁, X₂, heq, hns⟩
  exact not_exists_fin_vecMax_eq_iff_sameSupport (X := ℕ) 1
    ⟨f, fun X₁ X₂ => ⟨hall X₁ X₂, vecMax_eq_of_sameSupport f⟩⟩

-- Explicit distinct positive multisets in input dimension one collide for every
-- finite output width and bias-free linear map followed by ReLU and sum.
example : ∃ X₁ X₂ : Multiset (Fin 1 → ℝ),
    X₁ ≠ X₂ ∧
    (∀ x ∈ X₁, ∀ j : Fin 1, 0 < x j) ∧
    (∀ x ∈ X₂, ∀ j : Fin 1, 0 < x j) ∧
    ∀ (n : ℕ) (W : (Fin 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      reluSumAgg W X₁ = reluSumAgg W X₂ := by
  let u : Fin 1 → ℝ := fun _ => 1
  refine ⟨u ::ₘ {u}, {((2 : ℝ) • u)}, ?_, ?_, ?_, ?_⟩
  · intro h
    have hcard := congrArg Multiset.card h
    simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
    omega
  · intro x hx j
    simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
    rcases hx with rfl
    show (0 : ℝ) < u j
    simp [u]
  · intro x hx j
    simp only [Multiset.mem_singleton] at hx
    rw [hx]
    show (0 : ℝ) < (((2 : ℝ) • u) j)
    rw [Pi.smul_apply, smul_eq_mul]
    simp [u]
  · intro n W
    have h1mem : ∀ x ∈ (u ::ₘ {u} : Multiset (Fin 1 → ℝ)),
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
      rcases hx with rfl
      exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
    have h2mem : ∀ x ∈ ({((2 : ℝ) • u)} : Multiset (Fin 1 → ℝ)),
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [Multiset.mem_singleton] at hx
      rw [hx]
      exact ⟨2, zero_le_two, rfl⟩
    have h1 := reluSumAgg_eq_vecRelu_sum W u _ h1mem
    have h2 := reluSumAgg_eq_vecRelu_sum W u _ h2mem
    have hsum : (u ::ₘ {u} : Multiset (Fin 1 → ℝ)).sum =
        ({((2 : ℝ) • u)} : Multiset (Fin 1 → ℝ)).sum := by
      rw [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_singleton, two_smul]
    rw [h1, h2, hsum]

-- The same collision in dimension zero, where positivity is vacuous.
example : ∃ X₁ X₂ : Multiset (Fin 0 → ℝ),
    X₁ ≠ X₂ ∧
    (∀ x ∈ X₁, ∀ j : Fin 0, 0 < x j) ∧
    (∀ x ∈ X₂, ∀ j : Fin 0, 0 < x j) ∧
    ∀ (n : ℕ) (W : (Fin 0 → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      reluSumAgg W X₁ = reluSumAgg W X₂ := by
  let u : Fin 0 → ℝ := fun _ => 1
  refine ⟨u ::ₘ {u}, {((2 : ℝ) • u)}, ?_, ?_, ?_, ?_⟩
  · intro h
    have hcard := congrArg Multiset.card h
    simp only [Multiset.card_cons, Multiset.card_singleton] at hcard
    omega
  · intro _ _ j
    exact absurd j.2 (by omega)
  · intro _ _ j
    exact absurd j.2 (by omega)
  · intro n W
    have h1mem : ∀ x ∈ (u ::ₘ {u} : Multiset (Fin 0 → ℝ)),
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hx
      rcases hx with rfl
      exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
    have h2mem : ∀ x ∈ ({((2 : ℝ) • u)} : Multiset (Fin 0 → ℝ)),
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u := by
      intro x hx
      simp only [Multiset.mem_singleton] at hx
      rw [hx]
      exact ⟨2, zero_le_two, rfl⟩
    have h1 := reluSumAgg_eq_vecRelu_sum W u _ h1mem
    have h2 := reluSumAgg_eq_vecRelu_sum W u _ h2mem
    have hsum : (u ::ₘ {u} : Multiset (Fin 0 → ℝ)).sum =
        ({((2 : ℝ) • u)} : Multiset (Fin 0 → ℝ)).sum := by
      rw [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_singleton, two_smul]
    rw [h1, h2, hsum]

-- The abstract ReLU-sum collision at dimension one, specialized to the identity
-- map: distinct positive multisets with equal ReLU-sum aggregates. This would
-- catch a collision statement that only holds for degenerate maps.
example : ∃ X₁ X₂ : Multiset (Fin 1 → ℝ), X₁ ≠ X₂ ∧
    (∀ x ∈ X₁, ∀ j : Fin 1, 0 < x j) ∧
    (∀ x ∈ X₂, ∀ j : Fin 1, 0 < x j) ∧
    reluSumAgg (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) X₁ =
      reluSumAgg (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) X₂ := by
  obtain ⟨X₁, X₂, hne, hpos₁, hpos₂, hconf⟩ := exists_ne_multisets_reluSumAgg_eq 1
  exact ⟨X₁, X₂, hne, hpos₁, hpos₂, hconf 1 LinearMap.id⟩

-- The abstract ReLU-sum collision at dimension zero, where positivity is vacuous
-- and the zero map is the boundary case. This would catch a collision statement
-- that forgets dimension zero.
example : ∃ X₁ X₂ : Multiset (Fin 0 → ℝ), X₁ ≠ X₂ ∧
    (∀ x ∈ X₁, ∀ j : Fin 0, 0 < x j) ∧
    (∀ x ∈ X₂, ∀ j : Fin 0, 0 < x j) ∧
    reluSumAgg (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) X₁ =
      reluSumAgg (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) X₂ := by
  obtain ⟨X₁, X₂, hne, hpos₁, hpos₂, hconf⟩ := exists_ne_multisets_reluSumAgg_eq 0
  exact ⟨X₁, X₂, hne, hpos₁, hpos₂, hconf 1 0⟩

-- A concrete mean layer is distribution invariant.
example : IsDistributionInvariant
    (meanLayer (fun x : ℕ => (x : ℝ)) (fun n r => (n : ℝ) + r)) :=
  isDistributionInvariant_meanLayer _ _

-- A concrete max layer is support invariant.
example : IsSupportInvariant
    (maxLayer (fun (x : ℕ) (_ : Unit) => (x : ℝ)) (fun n _ => n)) :=
  isSupportInvariant_maxLayer _ _

-- Support invariance implies distribution invariance on the same layer.
example : IsDistributionInvariant
    (maxLayer (fun (x : ℕ) (_ : Unit) => (x : ℝ)) (fun n _ => n)) :=
  (isSupportInvariant_maxLayer _ _).isDistributionInvariant

-- The 3-path and the 3-triangle with constant colorings are commonly
-- distribution-equitable, so a concrete depth-1 mean network gives both graphs
-- equal embeddings; the proof supplies the vertex-multiset and neighborhood
-- hypotheses to the lifting lemma.
example : graphEmbedding pathG3
    (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b => a + b))
    ((fun n : ℕ => (n : ℝ)) ∘ fun _ : Fin 3 => 0) 1 Multiset.sum =
    graphEmbedding triH3
    (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b => a + b))
    ((fun n : ℕ => (n : ℝ)) ∘ fun _ : Fin 3 => 0) 1 Multiset.sum := by
  refine graphEmbedding_eq_of_isCommonDistributionEquitable _ _ _ _ ?hinv _ _ _
    (fun _ => ()) (fun _ => ()) ?h _
  · intro k _
    exact isDistributionInvariant_meanLayer _ _
  · refine ⟨rfl, ?_, ?_⟩
    · intro v w _
      rfl
    · intro v w _
      fin_cases v <;> fin_cases w <;> refine ⟨?_, by decide⟩ <;> constructor <;> decide

-- The 3-path and the 3-triangle with constant colorings are commonly
-- support-equitable, so a concrete depth-1 max network with message-using
-- combine gives both graphs equal embeddings; the proof supplies the
-- vertex-multiset and neighborhood hypotheses to the lifting lemma.
example : graphEmbedding pathG3
    (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
    ((fun n : ℕ => (n : ℝ)) ∘ fun _ : Fin 3 => 0) 1 Multiset.sum =
    graphEmbedding triH3
    (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
    ((fun n : ℕ => (n : ℝ)) ∘ fun _ : Fin 3 => 0) 1 Multiset.sum := by
  refine graphEmbedding_eq_of_isCommonSupportEquitable _ _ _ _ ?hinv _ _ _
    (fun _ => ()) (fun _ => ()) ?h _
  · intro k _
    exact isSupportInvariant_maxLayer _ _
  · refine ⟨rfl, ?_, ?_⟩
    · intro v w _
      rfl
    · intro v w _
      fin_cases v <;> fin_cases w <;> intro x <;> cases x <;> constructor <;> decide

-- 1-WL distinguishes the produced ReLU pair at round one, yet one concrete
-- bias-free ReLU-sum network (identity map, message-using combine into the
-- scalar real `ℝ`, sum readout) gives equal depth-1 embeddings: an interface
-- specialization of the abstract collision theorem.
example : ∃ (G H : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj)
    (_ : DecidableRel H.Adj) (iG iH : Fin 6 → Fin 1 → ℝ),
    wlDistinguishesAt G H iG iH 1 ∧
      (let F : ℕ → Type := fun k => match k with
        | 0 => Fin 1 → ℝ | _ + 1 => ℝ;
      let layers : (k : ℕ) → Layer (F k) (F (k + 1)) := fun k =>
        match k with
        | 0 => reluSumLayer (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
            ((fun x m => x 0 + m 0) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
        | k + 1 => (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b => a + b)) k;
      graphEmbedding G layers iG 1 (Multiset.sum : Multiset ℝ → ℝ) =
        graphEmbedding H layers iH 1 (Multiset.sum : Multiset ℝ → ℝ)) := by
  obtain ⟨G, H, hG, hH, iG, iH, hwl, hconf⟩ :=
    exists_wlDistinguishesAt_reluSumLayer_graphEmbedding_eq.{0} 1
  refine ⟨G, H, hG, hH, iG, iH, hwl, ?_⟩
  exact hconf 1 LinearMap.id (fun x m => x 0 + m 0)
    (fun _ => meanLayer (fun x : ℝ => x) (fun a b => a + b)) Multiset.sum

-- On the 3-path with features 1, 2 and 3, the same concrete ReLU-sum network
-- (identity map, message-using combine, sum readout) gives embedding 14 from
-- vertex updates 3, 6 and 5. A message-dropping combine gives 6, and a
-- constant-zero readout gives 0, instead.
example : (let F : ℕ → Type := fun k => match k with
      | 0 => Fin 1 → ℝ | _ + 1 => ℝ;
    let layers : (k : ℕ) → Layer (F k) (F (k + 1)) := fun k =>
      match k with
      | 0 => reluSumLayer (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
          ((fun x m => x 0 + m 0) : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      | k + 1 => (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b => a + b)) k;
    graphEmbedding pathG3 layers (fun v _ => (v.val : ℝ) + 1) 1
      (Multiset.sum : Multiset ℝ → ℝ)) = 14 := by
  have hn0 : pathG3.neighborFinset 0 = {1} := by decide
  have hn1 : pathG3.neighborFinset 1 = {0, 2} := by decide
  have hn2 : pathG3.neighborFinset 2 = {1} := by decide
  have huniv : (Finset.univ.val : Multiset (Fin 3)) = {0, 1, 2} := by decide
  simp only [graphEmbedding, huniv, nodeFeatures, Layer.step, neighborFeatures,
    hn0, hn1, hn2, reluSumLayer, reluSumAgg, vecRelu, LinearMap.id_apply,
    Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Finset.singleton_val, Finset.insert_val,
    Multiset.insert_eq_cons]
  norm_num [vecRelu]

-- The same ReLU boundary check in dimension zero, where the zero map is forced
-- and positivity is vacuous, with a message-using combine and observing readout.
-- This would catch a graph-collision statement that forgets dimension zero.
example : ∃ (G H : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj)
    (_ : DecidableRel H.Adj) (iG iH : Fin 6 → Fin 0 → ℝ),
    wlDistinguishesAt G H iG iH 1 ∧
      (let F : ℕ → Type := fun k => match k with
        | 0 => Fin 0 → ℝ | _ + 1 => ℝ;
      let layers : (k : ℕ) → Layer (F k) (F (k + 1)) := fun k =>
        match k with
        | 0 => reluSumLayer (0 : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
            ((fun _ m => m 0) : (Fin 0 → ℝ) → (Fin 1 → ℝ) → ℝ)
        | k + 1 => (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b => a + b)) k;
      graphEmbedding G layers iG 1 (Multiset.sum : Multiset ℝ → ℝ) =
        graphEmbedding H layers iH 1 (Multiset.sum : Multiset ℝ → ℝ)) := by
  obtain ⟨G, H, hG, hH, iG, iH, hwl, hconf⟩ :=
    exists_wlDistinguishesAt_reluSumLayer_graphEmbedding_eq.{0} 0
  refine ⟨G, H, hG, hH, iG, iH, hwl, ?_⟩
  exact hconf 1 0 (fun _ m => m 0)
    (fun _ => meanLayer (fun x : ℝ => x) (fun a b => a + b)) Multiset.sum

-- WL-distinguished graphs confused by a concrete mean network at depth one.
-- This would catch mean aggregation that sees past the distribution.
example : ∃ (G H : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
    (iG iH : Fin 4 → ℕ),
    wlDistinguishesAt G H iG iH 2 ∧
    graphEmbedding G (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b : ℝ => a + b))
        ((fun n : ℕ => (n : ℝ)) ∘ iG) 1 Multiset.sum =
      graphEmbedding H (fun _ : ℕ => meanLayer (fun x : ℝ => x) (fun a b : ℝ => a + b))
        ((fun n : ℕ => (n : ℝ)) ∘ iH) 1 Multiset.sum := by
  obtain ⟨G, H, hG, hH, iG, iH, hwl, hconf⟩ :=
    exists_wlDistinguishesAt_isDistributionInvariant_graphEmbedding_eq
  refine ⟨G, H, hG, hH, iG, iH, hwl 2 (by norm_num), ?_⟩
  exact hconf _ (fun _ => isDistributionInvariant_meanLayer _ _) _ 1 _

-- On the produced 4-vertex pair: 1-WL distinguishes at round two; some
-- distribution-invariant depth-1 network separates (existential witness); and
-- one concrete message-using max network with sum readout gives equal
-- embeddings, specializing the abstract collision theorem.
example : ∃ (G H : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
    (iG iH : Fin 4 → ℕ),
    wlDistinguishesAt G H iG iH 2 ∧
    (∃ (F : ℕ → Type) (layers : (k : ℕ) → Layer (F k) (F (k + 1))) (φ0 : ℕ → F 0)
      (O : Type) (readout : Multiset (F 1) → O),
      (∀ k : ℕ, IsDistributionInvariant (layers k)) ∧
      graphEmbedding G layers (φ0 ∘ iG) 1 readout ≠
        graphEmbedding H layers (φ0 ∘ iH) 1 readout) ∧
    graphEmbedding G
        (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
        ((fun n : ℕ => (n : ℝ)) ∘ iG) 1 Multiset.sum =
      graphEmbedding H
        (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
        ((fun n : ℕ => (n : ℝ)) ∘ iH) 1 Multiset.sum := by
  obtain ⟨G, H, hG, hH, iG, iH, hwl, hsep, hconf⟩ :=
    exists_distributionInvariant_separates_isSupportInvariant_graphEmbedding_eq
  refine ⟨G, H, hG, hH, iG, iH, hwl 2 (by norm_num), hsep, ?_⟩
  exact hconf _ (fun _ => isSupportInvariant_maxLayer _ _) _ 1 _

-- On the 3-path with features 0, 1 and 2, the same concrete max network
-- (identity features, message-using combine, sum readout) gives embedding 7
-- from vertex updates 1, 3 and 3. A message-dropping combine gives 3, and a
-- constant-zero readout gives 0, instead.
example : graphEmbedding pathG3
    (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
    (fun v => (v.val : ℝ)) 1 Multiset.sum = 7 := by
  have hn0 : pathG3.neighborFinset 0 = {1} := by decide
  have hn1 : pathG3.neighborFinset 1 = {0, 2} := by decide
  have hn2 : pathG3.neighborFinset 2 = {1} := by decide
  have huniv : (Finset.univ.val : Multiset (Fin 3)) = {0, 1, 2} := by decide
  have m0 : vecMax (fun (x : ℝ) (_ : Unit) => x) {(1 : ℝ)} () = 1 := by
    simp [vecMax]
  have m1 : vecMax (fun (x : ℝ) (_ : Unit) => x) {(0 : ℝ), 2} () = 2 := by
    have hne : ({(0 : ℝ), 2} : Multiset ℝ) ≠ 0 := by
      intro h
      have hcard := congrArg Multiset.card h
      simp at hcard
    have hg := vecMax_isGreatest (fun (x : ℝ) (_ : Unit) => x) hne ()
    obtain ⟨hmem, hle⟩ := hg
    have hub : (2 : ℝ) ≤ vecMax (fun (x : ℝ) (_ : Unit) => x) {(0 : ℝ), 2} () := by
      apply hle
      refine ⟨2, ?_, by simp⟩
      change (2 : ℝ) ∈ ({(0 : ℝ), 2} : Multiset ℝ)
      simp
    obtain ⟨z, hzm, hzeq⟩ := hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hzm
    rcases hzm with rfl | rfl
    · have hzeq0 : (0 : ℝ) =
          vecMax (fun (x : ℝ) (_ : Unit) => x) {(0 : ℝ), 2} () := by
        simpa using hzeq
      rw [← hzeq0] at hub
      norm_num at hub
    · have hzeq1 : (2 : ℝ) =
          vecMax (fun (x : ℝ) (_ : Unit) => x) {(0 : ℝ), 2} () := by
        simpa using hzeq
      exact hzeq1.symm
  have n0 : neighborFeatures pathG3 (fun v : Fin 3 => (v.val : ℝ)) 0 = {(1 : ℝ)} := by
    simp [neighborFeatures, hn0]
  have n1 : neighborFeatures pathG3 (fun v : Fin 3 => (v.val : ℝ)) 1
      = {(0 : ℝ), 2} := by
    simp [neighborFeatures, hn1]
  have n2 : neighborFeatures pathG3 (fun v : Fin 3 => (v.val : ℝ)) 2 = {(1 : ℝ)} := by
    simp [neighborFeatures, hn2]
  have v0 : nodeFeatures pathG3
      (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
      (fun v : Fin 3 => (v.val : ℝ)) 1 0 = 1 := by
    simp only [nodeFeatures, Layer.step, maxLayer, n0, m0]
    norm_num
  have v1 : nodeFeatures pathG3
      (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
      (fun v : Fin 3 => (v.val : ℝ)) 1 1 = 3 := by
    simp only [nodeFeatures, Layer.step, maxLayer, n1, m1]
    norm_num
  have v2 : nodeFeatures pathG3
      (fun _ : ℕ => maxLayer (fun (x : ℝ) (_ : Unit) => x) (fun a m => a + m ()))
      (fun v : Fin 3 => (v.val : ℝ)) 1 2 = 3 := by
    simp only [nodeFeatures, Layer.step, maxLayer, n2, m0]
    norm_num
  simp only [graphEmbedding, huniv, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Multiset.insert_eq_cons, v0, v1,
    v2]
  norm_num

end CSLibExtTest.MachineLearning.NeuralNetworks.GraphMessagePassingAggregationLimitsTests
