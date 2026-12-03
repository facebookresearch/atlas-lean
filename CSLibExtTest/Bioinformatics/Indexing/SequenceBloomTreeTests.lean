/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.SequenceBloomTree
import Mathlib.Probability.UniformOn

/-!
# Tests for the union filter of a sequence Bloom tree

Three experiments of two `k`-mers each, with overlaps, check `kmerUnion` and the count of each
`k`-mer at the first experiment that holds it (`card_kmerUnion`). Two experiments of one `k`-mer,
driven by a fair coin and sharing their `k`-mer exactly when the coin shows `true`, satisfy every
hypothesis of `union_filter_size_and_optimal_hash_count` with `p = 1 / 2`: its value
`E|U| = 3 / 2` agrees with the direct average of `|U| = 1` and `|U| = 2`, and for a filter of `3`
bits it gives `h* = 2 log 2 ≥ 1`, so the rate `(1 / 2) ^ h*` there is at most `1 / 2`, and at most
the rate `1 - exp (-1 / 2)` of one hash function. The final commands audit the axioms of the
public theorems.
-/

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.SequenceBloomTreeTests

open Cslib.Bioinformatics.Indexing.SequenceBloomTree MeasureTheory ProbabilityTheory Finset

-- Three experiments listing `{0, 1}`, `{1, 2}` and `{0, 3}`.
private def ex3 : Fin 3 → Fin 2 → ℕ := ![![0, 1], ![1, 2], ![0, 3]]

example : kmerUnion ex3 = {0, 1, 2, 3} := by decide

-- Experiment `0` brings two new `k`-mers, experiment `1` only `2`, and experiment `2` only `3`.
example : (#{a | ∀ j < (1 : Fin 3), ex3 1 a ∉ kmerSet ex3 j}, #{a | ∀ j < (2 : Fin 3),
    ex3 2 a ∉ kmerSet ex3 j}) = (1, 1) := by decide

example : #(kmerUnion ex3) = 4 := by
  rw [card_kmerUnion ex3 (by decide)]
  decide

-- Two experiments of one `k`-mer, driven by a coin `ω`: experiment `0` holds `0`, and experiment
-- `1` holds `0` when `ω = true` and `1` otherwise.
private def coin (ω : Bool) : Fin 2 → Fin 1 → ℕ := ![![0], ![if ω then 0 else 1]]

-- A fair coin.
private noncomputable def coinP : Measure Bool := uniformOn Set.univ

private instance : IsProbabilityMeasure coinP := by
  unfold coinP
  infer_instance

private theorem coinP_real (b : Bool) : coinP.real {b} = 1 / 2 := by
  rw [measureReal_def, coinP, uniformOn_univ]
  simp

-- The `k`-mer of experiment `1` is absent from experiment `0` exactly when the coin shows `false`.
private theorem coin_event : {ω | coin ω 1 0 ∉ kmerSet (coin ω) 0} = {false} := by
  ext ω
  cases ω <;> decide

private instance (i : Fin 2) : Subsingleton {j : Fin 2 // j < i} :=
  ⟨fun a b => Subtype.ext (Fin.ext (by
    have ha := a.2
    have hb := b.2
    have hi := i.2
    simp only [Fin.lt_def] at ha hb
    omega))⟩

-- The probability hypothesis: the only event, for `j = 0 < 1 = i`, has probability `1 / 2`.
private theorem coin_prob (i : Fin 2) (a : Fin 1) (j : Fin 2) (hji : j < i) :
    coinP.real {ω | coin ω i a ∉ kmerSet (coin ω) j} = 1 - 1 / 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> simp at hji
  change coinP.real {ω | coin ω 1 0 ∉ kmerSet (coin ω) 0} = 1 - 1 / 2
  rw [coin_event, coinP_real]
  norm_num

-- Every hypothesis of `union_filter_size_and_optimal_hash_count` holds for the coin with
-- `p = 1 / 2`, and Lemma 1 gives `E|U| = 1 (1 - (1 / 2) ^ 2) / (1 / 2) = 3 / 2`.
private theorem coin_expected : ∫ ω, (#(kmerUnion (coin ω)) : ℝ) ∂coinP = 3 / 2 := by
  obtain ⟨-, ⟨-, h1, h2⟩, -⟩ := union_filter_size_and_optimal_hash_count (P := coinP)
    (p := 1 / 2) (by norm_num) (by norm_num) coin (fun _ _ a b _ => Subsingleton.elim a b)
    (fun _ _ _ _ => MeasurableSet.of_discrete) coin_prob (fun _ _ => iIndep.of_subsingleton)
  rw [h1, h2]
  norm_num

-- Directly: `|U| = 1` when the coin shows `true` and `|U| = 2` when it shows `false`.
example : ∫ ω, (#(kmerUnion (coin ω)) : ℝ) ∂coinP = 3 / 2 := by
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton, coinP_real, smul_eq_mul]
  have h1 : #(kmerUnion (coin true)) = 1 := by decide
  have h2 : #(kmerUnion (coin false)) = 2 := by decide
  rw [h1, h2]
  norm_num

-- Theorem 1 for a filter of `3` bits: `h* = 2 log 2 ≥ 1`, so the rate `(1 / 2) ^ h*` there is at
-- most `1 / 2`, and at most the rate `1 - exp (-1 / 2)` of one hash function.
example : (1 / 2 : ℝ) ^ (2 * Real.log 2) ≤ 1 / 2 ∧
    (1 / 2 : ℝ) ^ (2 * Real.log 2) ≤ 1 - Real.exp (-1 / 2) := by
  obtain ⟨-, -, h⟩ := union_filter_size_and_optimal_hash_count (P := coinP)
    (p := 1 / 2) (by norm_num) (by norm_num) coin (fun _ _ a b _ => Subsingleton.elim a b)
    (fun _ _ _ _ => MeasurableSet.of_discrete) coin_prob (fun _ _ => iIndep.of_subsingleton)
  have hh : (2 * Real.log 2 : ℝ) = ((3 : ℕ) : ℝ) * Real.log 2 /
      (((1 : ℕ) : ℝ) * (1 - (1 - 1 / 2 : ℝ) ^ 2) / (1 / 2)) := by
    norm_num
    ring
  obtain ⟨-, -, hmin, -, hval, hhalf⟩ := h 3 (3 / 2) (2 * Real.log 2) (by norm_num)
    (by norm_num) (by norm_num) coin_expected.symm hh
  refine ⟨hhalf (by linarith [Real.one_sub_inv_le_log_of_pos (x := 2) two_pos]), ?_⟩
  have h1 := hmin 1 one_pos
  rw [hval, Real.rpow_one] at h1
  convert h1 using 3
  norm_num

#print axioms union_filter_size_and_optimal_hash_count
#print axioms card_kmerUnion
#print axioms integral_card_kmerUnion

end Cslib.Bioinformatics.Indexing.SequenceBloomTreeTests
