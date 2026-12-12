/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.InvasionRateSubcommunities
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniformly contracting species need not have a limiting logarithmic rate

A continuous auxiliary update on the real line reads a binary itinerary on the ternary Cantor set.
Successive dyadic blocks have constant fitness `1/4` and `1/16`. An ordinary limiting rate
would also be the rate on every sufficiently late doubled-time block, which is impossible.
-/

@[expose] public section

open Filter Topology

namespace Biology.PopulationDynamics.OscillatingFitness

private def digit (n : ℕ) : Fin 3 := if Nat.log 2 n % 2 = 0 then 0 else 2

private noncomputable def code (n : ℕ) := Real.ofDigits fun j => digit (n + j)

private def clip (v : ℝ) : ℝ := max 0 (min v 1)

private lemma clip_eq {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) : clip v = v := by
  simp [clip, min_eq_left h₁, max_eq_right h₀]

private lemma clip_bounds (v : ℝ) : 0 ≤ clip v ∧ clip v ≤ 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩

private def digitValue (y : ℝ) := clip (3 * y - 1)

private def shift (y : ℝ) := clip (3 * y - 2 * digitValue y)

private def fitness (y : ℝ) := (1 / 4 : ℝ) - (3 / 16) * digitValue y

private lemma code_step (n : ℕ) :
    3 * code n = ((digit n : ℕ) : ℝ) + code (n + 1) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun j => digit (n + j)) 1
  have he : code n = (digit n : ℝ) * (3 : ℝ)⁻¹ + (3 : ℝ)⁻¹ * code (n + 1) := by
    simpa [code, Real.ofDigitsTerm, add_assoc, add_left_comm, add_comm] using h
  linarith

private lemma code_decode (n : ℕ) :
    digitValue (code n) = (if Nat.log 2 n % 2 = 0 then 0 else 1) ∧
    shift (code n) = code (n + 1) := by
  have h := code_step n
  have h₀ : 0 ≤ code (n + 1) := Real.ofDigits_nonneg _
  have h₁ : code (n + 1) ≤ 1 := Real.ofDigits_le_one _
  by_cases hb : Nat.log 2 n % 2 = 0
  · simp [digit, hb] at h
    have hc : digitValue (code n) = 0 := by
      simp [digitValue, clip, max_eq_left (show min (3 * code n - 1) 1 ≤ 0 from
        (min_le_left ..).trans (by linarith))]
    simp [hb, hc, shift, h, clip_eq h₀ h₁]
  · simp [digit, hb] at h
    have hc : digitValue (code n) = 1 := by
      simp [digitValue, clip, min_eq_right (show 1 ≤ 3 * code n - 1 by linarith)]
    simp [hb, hc, shift, show 3 * code n - 2 = code (n + 1) by linarith, clip_eq h₀ h₁]

private noncomputable def logPop (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => logPop a n + Real.log (fitness (code n))

private noncomputable def blockRate (k : ℕ) : ℝ :=
  if k % 2 = 0 then Real.log (1 / 4) else Real.log (1 / 16)

private lemma block (a : ℝ) (k m : ℕ) (hm : m ≤ 2 ^ k) :
    logPop a (2 ^ k + m) = logPop a (2 ^ k) + m * blockRate k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlog : Nat.log 2 (2 ^ k + m) = k :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    have hd := (code_decode (2 ^ k + m)).1
    rw [hlog] at hd
    have hfit : Real.log (fitness (code (2 ^ k + m))) = blockRate k := by
      unfold fitness blockRate
      rw [hd]
      split <;> norm_num
    rw [show 2 ^ k + (m + 1) = (2 ^ k + m) + 1 by omega, logPop, ih (by omega), hfit]
    push_cast
    ring

private lemma no_rate (a l : ℝ) : ¬ Tendsto (fun n : ℕ => logPop a n / n) atTop (𝓝 l) := by
  intro h
  let A (k : ℕ) := logPop a (2 ^ k) / ((2 : ℝ) ^ k)
  have hN : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hA : Tendsto A atTop (𝓝 l) := by simpa [A, Function.comp_def] using h.comp hN
  have hdiff (k : ℕ) : 2 * A (k + 1) - A k = blockRate k := by
    have hb := block a k (2 ^ k) le_rfl
    have hp : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    simp only [A, hp, hb, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp
    <;> ring
  have hd : Tendsto blockRate atTop (𝓝 l) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hA.comp (tendsto_add_atTop_nat 1))).sub hA
    simpa only [Function.comp_def, hdiff, show 2 * l - l = l by ring] using ht
  have hev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun k hk => by omega
  have hod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun k hk => by omega
  have hl (q : ℝ) (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) (hq : ∀ k, blockRate (s k) = q) :
      q = l := by
    apply tendsto_nhds_unique (f := atTop) tendsto_const_nhds
    simpa [Function.comp_def, hq] using hd.comp hs
  have h₀ := hl (Real.log (1 / 4)) _ hev (fun k => by simp [blockRate])
  have h₁ := hl (Real.log (1 / 16)) _ hod (fun k => by simp [blockRate, Nat.add_mod])
  exact (Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1 / 4)).ne
    (h₁.trans h₀.symm)

/-- There are a continuous auxiliary update `G : ℝ → [0,1]`, a continuous fitness `F` valued in
`[1/16,1/4]`, and a fixed auxiliary orbit `y` of `G` such that for every positive initial density
there is a positive trajectory `X` following the multiplicative update `Xₙ₊₁ = Xₙ F(yₙ)` for
which `log Xₙ / n` has no real limit.

Sources: constructed here to test the ordinary-limit event of Hening, Nguyen and Chesson,
J. Math. Biol. 82 (2021), Theorems 2.5–2.6. -/
theorem exists_contracting_fitness_without_logRate : ∃ (G F : ℝ → ℝ) (y : ℕ → ℝ),
    Continuous G ∧ Continuous F ∧
    (∀ v, 0 ≤ G v ∧ G v ≤ 1) ∧ (∀ v, 1 / 16 ≤ F v ∧ F v ≤ 1 / 4) ∧
    (∀ n, y (n + 1) = G (y n)) ∧ ∀ x₀ : ℝ, 0 < x₀ → ∃ X : ℕ → ℝ,
      X 0 = x₀ ∧ (∀ n, 0 < X n) ∧ (∀ n, X (n + 1) = X n * F (y n)) ∧
      ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => Real.log (X n) / n) atTop (𝓝 l) := by
  refine ⟨shift, fitness, code, ?_, ?_, fun _ => clip_bounds _, ?_,
    fun n => (code_decode n).2.symm, ?_⟩
  · unfold shift digitValue clip
    fun_prop
  · unfold fitness digitValue clip
    fun_prop
  · intro v
    have hb := clip_bounds (3 * v - 1)
    unfold fitness digitValue
    constructor <;> linarith [hb.1, hb.2]
  · intro x₀ hx
    refine ⟨fun n => Real.exp (logPop (Real.log x₀) n), Real.exp_log hx,
      fun n => Real.exp_pos _, ?_, ?_⟩
    · intro n
      have hpos : 0 < fitness (code n) := by
        have hb := (clip_bounds (3 * code n - 1)).2
        unfold fitness digitValue
        linarith
      simp only [logPop, Real.exp_add, Real.exp_log hpos]
    · rintro ⟨l, hl⟩
      exact no_rate _ l (by simpa using hl)

end Biology.PopulationDynamics.OscillatingFitness
