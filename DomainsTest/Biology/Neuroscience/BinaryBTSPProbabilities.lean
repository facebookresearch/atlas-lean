/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.BinaryBTSPProbabilities
import Mathlib.MeasureTheory.Measure.Real

/-!
# Tests for binary stochastic BTSP probabilities

Nondegenerate rates exercise neuron gates, toggle parity, activation conditioning, strict
firing thresholds and the independent random-cue estimate through the aggregate theorem.

Y. Wu and W. Maass, “A simple model for Behavioral Time Scale Synaptic Plasticity (BTSP)
provides content addressable memory with binary synapses and one-shot learning”, Nature
Communications 16 (2025), 342, Results Eq. (1), Methods Lemma 1 and Eqs. (2–3), (8–21),
https://doi.org/10.1038/s41467-024-55563-6.
-/

namespace DomainsTest.Biology.Neuroscience.BinaryBTSPProbabilities

open MeasureTheory ProbabilityTheory
open Domains.Biology.Neuroscience.BinaryBTSP
open WantedExt.Biology.BinaryBTSPWanted
open scoped unitInterval

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable def third : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
private noncomputable def connectivity : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

example : ((bernoulliMeasure true false half).prod
    (bernoulliMeasure true false (updateRate 1))).real
    {z | z.1 && z.2 = true} = 1 / 4 := by
  convert (binary_btsp_probabilities 3 (by norm_num) half half connectivity).1 using 1;
    norm_num [half]

example : learn false [true && true] = true ∧ learn true [true && true] = false ∧
    learn true [false && true] = true ∧ learn true [true && false] = true := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.1
  exact ⟨by simpa using h false true true, by simpa using h true true true,
    by simpa using h true true false, by simpa using h true false true⟩

example : learn false [true, false, true, true] = true ∧
    learn false [true, false, true] = false := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.1
  exact ⟨by simpa using h [true, false, true, true], by simpa using h [true, false, true]⟩

example : (binomial 3 third).real {k | Even k} = 14 / 27 ∧
    (binomial 3 third).real {k | Odd k} = 13 / 27 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.1 3 third
  norm_num [third] at h
  exact h

example : (theta true (half * updateRate half) 2 : ℝ) = 25 / 32 ∧
    (theta false (half * updateRate half) 2 : ℝ) = 7 / 32 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.1
  exact ⟨by convert h.1 using 1; norm_num [half],
    by convert h.2.1 using 1; norm_num [half]⟩

example (b : Bool) :
    ((Measure.pi fun _ : Fin 2 => bernoulliMeasure true false (updateRate half)).prod
      (Measure.pi fun _ : Fin 2 => bernoulliMeasure true false half)).real
        {z | stored b true z.1 z.2 = true} = if b then 25 / 32 else 7 / 32 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.1
  have hb := h.2.2 b
  cases b <;> convert hb using 1 <;> norm_num [theta, half, updateRate]

example (b : Bool) :
    (cond (sampleLaw 2 2 half (updateRate half) connectivity)
      {z | z.1 = b ∧ (z.2.2 1).1 = true}).real
      {z | stored z.1 (z.2.2 1).1 z.2.1 (z.2.2 1).2 = true} =
      if b then 25 / 32 else 7 / 32 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.1 2 1 b
  have hp : 0 < (bernoulliMeasure true false (updateRate half)).real {b} *
      (connectivity : ℝ) := by cases b <;> norm_num [half, connectivity, updateRate]
  have hb := h hp
  cases b <;> convert hb using 1 <;> norm_num [theta, half, updateRate]

example (b : Bool) :
    HasLaw (inputCount (fun _ : Fin 2 => true))
      (binomial 2 (connectivity * theta b (half * updateRate half) 2))
      (independentSynapses 3 2 half half connectivity b) := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.1
    2 b (1 / 2)
  cases b <;> exact h.1

example (b : Bool) : firingEstimate 3 2 half half connectivity b (1 / 2) =
    1 - (1 - (if b then (75 / 128 : ℝ) else 21 / 128)) ^ 2 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.1
    2 b (1 / 2)
  have he : {k : ℕ | (k : ℝ) ≤ 1 / 2} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      have hk' : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    · rintro rfl
      norm_num
  rw [he, binomial_real_zero] at h
  cases b <;> convert h.2 using 1 <;> norm_num [theta, half, connectivity, updateRate]

private lemma strict_two (b : Bool) : firingEstimate 3 2 half half connectivity b 1 =
    (if b then (75 / 128 : ℝ) else 21 / 128) ^ 2 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.1 2 b 1
  have hp := h.1.measureReal_eq (p := fun k : ℕ => 1 < (k : ℝ)) .of_discrete
  have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial 2
    (connectivity * (if b then theta true (half * updateRate half) 2 else
      theta false (half * updateRate half) 2))))
  have he : {k : ℕ | (1 : ℝ) < k} =ᵐ[binomial 2
      (connectivity * (if b then theta true (half * updateRate half) 2 else
        theta false (half * updateRate half) 2))] {2} := by
    filter_upwards [hae] with k hk
    change ((1 : ℝ) < k) ↔ k = 2
    have hk' : k ≤ 2 := hk
    exact_mod_cast (by omega : 1 < k ↔ k = 2)
  rw [measureReal_congr he, binomial_real_self] at hp
  cases b <;> convert hp using 1 <;>
    norm_num [firingEstimate, theta, half, connectivity, updateRate]

example : (independentReplayLaw 3 2 half half connectivity).real
    {z | (1 / 2 : ℝ) < (inputCount z.1 (if z.2.1 then z.2.2.1 else z.2.2.2) : ℝ)} =
    ∑ d ∈ Finset.range 3, ((2 : ℕ).choose d : ℝ) * (1 / 2 : ℝ) ^ d *
      (1 / 2 : ℝ) ^ (2 - d) *
      ((1 / 4 : ℝ) * firingEstimate 3 d half half connectivity true (1 / 2) +
        (3 / 4 : ℝ) * firingEstimate 3 d half half connectivity false (1 / 2)) := by
  convert
    (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.2.1 2 (1 / 2)
    using 1; norm_num [half]

example : (independentReplayLaw 3 2 half half connectivity).real
    {z | (1 : ℝ) < (inputCount z.1 (if z.2.1 then z.2.2.1 else z.2.2.2) : ℝ)} =
    1737 / 65536 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.2.1 2 1
  have ht (d : ℕ) (hd : d ≤ 1) (b : Bool) :
      firingEstimate 3 d half half connectivity b 1 = 0 := by
    have hl := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.1
      d b 1
    rw [hl.2]
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial d
      (connectivity * (if b then theta true (half * updateRate half) 2 else
        theta false (half * updateRate half) 2))))
    have he : {k : ℕ | (k : ℝ) ≤ 1} =ᵐ[binomial d
        (connectivity * (if b then theta true (half * updateRate half) 2 else
          theta false (half * updateRate half) 2))] Set.univ := by
      filter_upwards [hae] with k hk
      simp only [Set.mem_univ, iff_true]
      exact_mod_cast (hk.trans hd : k ≤ 1)
    rw [measureReal_congr he]
    simp
  rw [show Finset.range 3 = {0, 1, 2} by decide] at h
  convert h using 1
  simp [ht 0 (by norm_num), ht 1 (by norm_num), strict_two]
  norm_num [half]

example : (1 / 2 : ℝ) < theta true (half * updateRate half) 2 ∧
    (theta false (half * updateRate half) 2 : ℝ) < 1 / 2 ∧
    (theta true (half * updateRate half) 2 : ℝ) - theta false (half * updateRate half) 2 =
      9 / 16 ∧
    (theta true (half * updateRate half) 3 : ℝ) - theta false (half * updateRate half) 3 =
      (3 / 4) * ((theta true (half * updateRate half) 2 : ℝ) -
        theta false (half * updateRate half) 2) := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.2.2.1
    (by norm_num [half])
  exact ⟨h.1, h.2.1, by convert h.2.2.1 using 1; norm_num [half],
    by convert h.2.2.2.1 using 1; norm_num [half]⟩

example : Filter.Tendsto
    (fun K : ℕ => (theta true (half * updateRate half) (K - 1) : ℝ) -
      theta false (half * updateRate half) (K - 1)) Filter.atTop (nhds 0) ∧
    firingEstimate 3 2 half half connectivity false (1 / 2) ≤
      firingEstimate 3 2 half half connectivity true (1 / 2) := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.2.2.1
    (by norm_num [half])
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2 2 (1 / 2)⟩

example : ((bernoulliMeasure true false third).prod
    (bernoulliMeasure true false (updateRate 1))).real {z | z.1 ^^ z.2 = true} = 1 / 2 :=
  (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.2.2.2 third

example (b : Bool) : firingEstimate 3 2 half half connectivity b (-1) = 1 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.1
    2 b (-1)
  have he : {k : ℕ | (k : ℝ) ≤ -1} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k))
  simpa [he] using h.2

example (b : Bool) : firingEstimate 3 0 half half connectivity b 0 = 0 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) half half connectivity).2.2.2.2.2.2.1 0 b 0
  have he : {k : ℕ | (k : ℝ) ≤ 0} = {0} := by ext k; simp
  simpa [he] using h.2

example : (theta true (half * updateRate half) 0 : ℝ) = 1 ∧
    (theta false (half * updateRate half) 0 : ℝ) = 0 := by
  have h := (binary_btsp_probabilities 1 (by norm_num) half half connectivity).2.2.2.2.1
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

example : (theta true (0 * updateRate half) 2 : ℝ) = 1 ∧
    (theta false (0 * updateRate half) 2 : ℝ) = 0 := by
  have h := (binary_btsp_probabilities 3 (by norm_num) 0 half connectivity).2.2.2.2.1
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

end DomainsTest.Biology.Neuroscience.BinaryBTSPProbabilities
