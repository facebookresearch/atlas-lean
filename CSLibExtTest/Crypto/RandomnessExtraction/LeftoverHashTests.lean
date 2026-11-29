/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
import Mathlib.Tactic.NormNum

/-!
# Tests for the leftover hash lemma hypotheses

* The product joint law exists for every family of source laws, so the independence hypothesis
  of the leftover hash lemma can be met.
* A flat source on `2 ^ k` points has guessing probability `2⁻ᵏ`, and with a `1/N`-UHF for
  `N = 2` and `k = 4` the bound is below `1`.
* The mod-prime family meets the UHF hypothesis in its exact `(1 + α)/N` shape with `α = 0`.
* The UHF hypothesis forces `α ≥ -1`.
* The vacuity threshold at its boundary, and why it needs `0 < m`.
* The biased bit `(3/4, 1/4)`: collision probability `5/8` below guessing probability `3/4`.
-/

@[expose] public section

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Crypto.BoundedUniversalHashing
open Cslib.Crypto.LeftoverHash
open Cslib.Security.QuantitativeInformationFlow

/-- Indexed universal families over all indices are bounded universal. -/
private theorem aux_isBoundedUniversal_of_isUniversalOn {ι α : Type*} [Fintype ι] {m : ℕ}
    {h : ι → α → Fin m} (hu : IsUniversalOn (Finset.univ : Finset ι) h) :
    IsBoundedUniversal h (1 / m : ℝ) := by
  obtain ⟨hm, hne, hbound⟩ := hu
  obtain ⟨i₀, -⟩ := hne
  have hne' : Nonempty ι := ⟨i₀⟩
  refine ⟨hne', div_nonneg zero_le_one (Nat.cast_nonneg _), fun x y hxy => ?_⟩
  have h := hbound x y hxy
  rw [Finset.card_univ] at h
  have hcard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr hne'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  unfold collisionProbability
  rw [Finset.filter_congr_decidable, div_le_div_iff₀ hcard hmpos, one_mul]
  exact_mod_cast h

/-- The product joint law of any finite family of source laws exists. -/
example {S : Type*} [Fintype S] {m : ℕ} (μ : Fin m → PMF S) :
    ∃ ν : PMF (Fin m → S), ∀ s, ν s = ∏ i, μ i (s i) := by
  refine ⟨PMF.ofFintype (fun s => ∏ i, μ i (s i)) ?_, fun s => rfl⟩
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => by simpa using (μ i).tsum_coe)

/-- A flat source on `2 ^ k` points has guessing probability `2⁻ᵏ`. -/
example (k : ℕ) :
    vulnerability (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ k))) = 1 / 2 ^ k := by
  unfold vulnerability
  apply Finset.sup'_eq_of_forall
  intro x _
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [one_div]

/-- Flat source on `2 ^ 4` points, `1/N`-UHF with `N = 2`, one source: the bound
`(1/2)·√(2·2⁻⁴)` is below `1`. -/
example : ((1 : ℕ) : ℝ) / 2 * Real.sqrt (2 * (1 / 2 ^ 4) + 0) < 1 := by
  have hsqrt : Real.sqrt (2 * (1 / 2 ^ 4 : ℝ) + 0) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hnn : 0 ≤ Real.sqrt (2 * (1 / 2 ^ 4 : ℝ) + 0) := Real.sqrt_nonneg _
  push_cast
  linarith

/-- The mod-prime family for `p = 5` and `m = 2` is a `(1 + 0)/|Fin 2|`-UHF. -/
example : IsBoundedUniversal (modPrimeHashes 5 2 (by norm_num))
    ((1 + 0) / Fintype.card (Fin 2) : ℝ) := by
  have hfact : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := @modPrime_isUniversalOn 5 2 hfact (by norm_num)
  have h2 := aux_isBoundedUniversal_of_isUniversalOn h
  have hε : ((1 + 0) / Fintype.card (Fin 2) : ℝ) = 1 / ((2 : ℕ) : ℝ) := by
    norm_num [Fintype.card_fin]
  rw [hε]
  exact h2

/-- The UHF hypothesis of the leftover hash lemma forces `α ≥ -1`. -/
example {K S T : Type*} [Fintype K] [Fintype T] [Nonempty T] (H : K → S → T) (α : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) : -1 ≤ α := by
  obtain ⟨-, hε, -⟩ := hH
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hT, zero_mul] at hε
  linarith

/-- At `m = 1` the bound equals `1` exactly at the threshold `Nγ + α = 4`. -/
example : ((1 : ℕ) : ℝ) / 2 * Real.sqrt 4 = 1 := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num

/-- At `m = 0` the bound is `0`, below `1`, although `4 / 0 ^ 2 = 0 ≤ Nγ + α` can hold: the
threshold needs `0 < m`. -/
example (x : ℝ) (hx : 0 ≤ x) :
    ¬ (1 ≤ ((0 : ℕ) : ℝ) / 2 * Real.sqrt x) ∧ 4 / ((0 : ℕ) : ℝ) ^ 2 ≤ x := by
  constructor
  · simp
  · simpa using hx

/-- The biased bit with masses `3/4` and `1/4`: collision probability `5/8`, below the guessing
probability `3/4`. -/
example (p : PMF Bool) (h1 : p true = 3 / 4) (h0 : p false = 1 / 4) :
    ∑ x, (p x).toReal ^ 2 = 5 / 8 ∧ (5 / 8 : ℝ) ≤ vulnerability p := by
  have c3 : (3 : ENNReal) = ((3 : ℕ) : ENNReal) := by simp
  have c4 : (4 : ENNReal) = ((4 : ℕ) : ENNReal) := by simp
  have c1 : (1 : ENNReal) = ((1 : ℕ) : ENNReal) := by simp
  have e3 : (p true).toReal = (3 / 4 : ℝ) := by
    rw [h1, c3, c4, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    norm_num
  have e1 : (p false).toReal = (1 / 4 : ℝ) := by
    rw [h0, c1, c4, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
    norm_num
  constructor
  · rw [Fintype.sum_bool, e3, e1]
    norm_num
  · calc (5 / 8 : ℝ) ≤ (p true).toReal := by rw [e3]; norm_num
      _ ≤ vulnerability p := by
          unfold vulnerability
          exact Finset.le_sup' (fun x => (p x).toReal) (Finset.mem_univ true)

end
