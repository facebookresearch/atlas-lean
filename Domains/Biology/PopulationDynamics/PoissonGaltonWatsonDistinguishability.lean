/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.PoissonGaltonWatsonHellinger
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Find

/-!
# Distinguishability of Poisson branching paths

All events below are sets of finite paths. Threshold tests compare the two **joint** masses;
no ratio is taken at a zero mass. Contiguity is directional: a null sequence for the
hypothesis law must also be null for the alternative law.
-/

@[expose] public section

namespace PoissonGaltonWatson

open Real Filter Topology Set
open scoped NNReal

/-- **Probability of a finite-path event.**
For nonnegative immigration and offspring rates `α,β`, deterministic initial count `x`, horizon
`n` and a set `E` of `n`-generation paths, sum the joint masses of the paths belonging to `E`.
Every event on this countable discrete space is measurable.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §2 (the finite-generation path laws). -/
noncomputable def eventProb (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) : ℝ :=
  ∑' w, E.indicator (pathMass α β n x) w

private theorem event_hasSum (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) :
    HasSum (E.indicator (pathMass α β n x)) (eventProb α β x E) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ (hasSum_pathMass α β n x).summable <;> intro w <;>
    by_cases hw : w ∈ E <;> simp [Set.indicator, hw, mass_nonneg]

private theorem event_nonneg (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) :
    0 ≤ eventProb α β x E :=
  tsum_nonneg fun w => by by_cases hw : w ∈ E <;> simp [Set.indicator, hw, mass_nonneg]

private theorem event_compl (α β : ℝ≥0) (x : ℕ) {n : ℕ} (E : Set (Fin n → ℕ)) :
    eventProb α β x Eᶜ = 1 - eventProb α β x E := by
  have h : HasSum (pathMass α β n x) (eventProb α β x E + eventProb α β x Eᶜ) :=
    ((event_hasSum α β x E).add (event_hasSum α β x Eᶜ)).congr_fun fun w => by
      by_cases hw : w ∈ E <;> simp [hw]
  linarith [h.unique (hasSum_pathMass α β n x)]

private def threshold (αA βA αH βH : ℝ≥0) (x n : ℕ) (z : ℝ) : Set (Fin n → ℕ) :=
  {w | pathMass αH βH n x w < exp (-z) * pathMass αA βA n x w}

private theorem weighted_self {p : ℝ} (hp : 0 ≤ p) (t : Ioo (0 : ℝ) 1) :
    p ^ (t : ℝ) * p ^ (1 - (t : ℝ)) = p := by
  rw [← rpow_add_of_nonneg hp t.2.1.le (sub_nonneg.mpr t.2.2.le),
    show (t : ℝ) + (1 - (t : ℝ)) = 1 by ring, rpow_one]

private theorem threshold_errors (αA βA αH βH : ℝ≥0) (x n : ℕ) (z : ℝ) (t : Ioo (0 : ℝ) 1) :
    let E := threshold αA βA αH βH x n z
    eventProb αH βH x E ≤ exp (-z) ∧
      exp (-z * (1 - (t : ℝ))) * eventProb αA βA x Eᶜ ≤ hellinger αA βA αH βH t n x := by
  let p := pathMass αA βA n x
  let q := pathMass αH βH n x
  let E := threshold αA βA αH βH x n z
  constructor
  · have h := (hasSum_pathMass αA βA n x).mul_left (exp (-z))
    rw [mul_one] at h
    apply hasSum_le _ (event_hasSum αH βH x E) h
    intro w
    by_cases hw : w ∈ E
    · exact (Set.indicator_of_mem hw _).le.trans (le_of_lt hw)
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (exp_nonneg _) (mass_nonneg ..)
  · apply hasSum_le _ ((event_hasSum αA βA x Eᶜ).mul_left _) (hasSum_mix αA βA αH βH t n x)
    intro w
    have hp := mass_nonneg αA βA n x w
    have hq := mass_nonneg αH βH n x w
    by_cases hw : w ∈ Eᶜ
    · rw [Set.indicator_of_mem hw]
      have hw' : exp (-z) * p w ≤ q w := le_of_not_gt hw
      calc _ = p w ^ (t : ℝ) * (exp (-z) * p w) ^ (1 - (t : ℝ)) := by
                 rw [mul_rpow (exp_nonneg _) hp, ← exp_mul, mul_left_comm, weighted_self hp]
           _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg (exp_nonneg _) hp) hw'
             (sub_nonneg.mpr t.2.2.le)) (rpow_nonneg hp _)
    · rw [Set.indicator_of_notMem hw, mul_zero]
      exact mul_nonneg (rpow_nonneg hp _) (rpow_nonneg hq _)

/-- **Entire separation with positive proportional immigration.**
The offspring means `βA,βH` are positive and distinct.
The immigration means are nonnegative, `αA > 0`, and `αA βH = αH βA`; the initial count is positive.
The explicit events where the alternative joint mass exceeds the hypothesis joint mass have
alternative probability tending to one and hypothesis probability tending to zero, along the
full sequence of horizons (so also along a subsequence as in the definition of entire separation).
Sources: Kammerer and Stummer, arXiv:1005.3758v1, §3.4 (CEb) and Corollary 3.6(a), equal ratios. -/
theorem separating_events {αA βA αH βH : ℝ≥0} (hA : 0 < βA) (hH : 0 < βH) (hne : βA ≠ βH)
    (hr : αA * βH = αH * βA) (hi : 0 < αA) {x : ℕ} (hx : 0 < x) :
    let E := fun n => {w | pathMass αH βH n x w < pathMass αA βA n x w}
    Tendsto (fun n => eventProb αA βA x (E n)) atTop (𝓝 1) ∧
      Tendsto (fun n => eventProb αH βH x (E n)) atTop (𝓝 0) := by
  let E := fun n => {w | pathMass αH βH n x w < pathMass αA βA n x w}
  let t : Ioo (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  have hz := tendsto_hellinger_zero hA hH hne hr hi t hx
  have hc : Tendsto (fun n => eventProb αA βA x (E n)ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => event_nonneg ..) (fun n => ?_) hz
    simpa [threshold, E] using (threshold_errors αA βA αH βH x n 0 t).2
  constructor
  · simpa [event_compl] using hc.const_sub 1
  · refine squeeze_zero (fun _ => event_nonneg ..) (fun n => ?_) hz
    apply hasSum_le _ (event_hasSum αH βH x (E n)) (hasSum_mix αA βA αH βH t n x)
    intro w
    have hq := mass_nonneg αH βH n x w
    have hp := mass_nonneg αA βA n x w
    by_cases hw : w ∈ E n
    · rw [Set.indicator_of_mem hw]
      calc _ = _ := (weighted_self hq t).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (rpow_le_rpow hq (le_of_lt hw) t.2.1.le)
             (rpow_nonneg hq _)
    · rw [Set.indicator_of_notMem hw]
      exact mul_nonneg (rpow_nonneg hp _) (rpow_nonneg hq _)

private theorem zero_path_lower (β : ℝ≥0) (x n : ℕ) :
    exp (-(β : ℝ) * x) ≤ pathMass 0 β n x (fun _ => 0) := by
  have hz (m : ℕ) : pathMass 0 β m 0 (fun _ => 0) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [pathMass, ProbabilityTheory.poissonMeasure_real_singleton, Fin.tail] using ih
  cases n with
  | zero => exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by positivity) (by positivity))
  | succ n => simp [pathMass, ProbabilityTheory.poissonMeasure_real_singleton, Fin.tail, hz, neg_mul]

/-- **Without immigration the two sequences cannot be entirely separated.**
For any nonnegative offspring means `βA,βH` and deterministic initial population `x`,
there is no strictly increasing sequence of horizons with events whose alternative probabilities
tend to one and hypothesis probabilities to zero. The two laws give the all-zero observed path
a uniformly positive mass, even if both offspring means are supercritical.
Sources: Kammerer and Stummer, arXiv:1005.3758v1, Proposition 3.1(c) and Corollary 3.6(c);
the common-atom argument and inclusion of zero rates are derived here. -/
theorem not_entirelySeparated_noImmigration (βA βH : ℝ≥0) (x : ℕ) :
    ¬ ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (E : (j : ℕ) → Set (Fin (φ j) → ℕ)),
      Tendsto (fun j => eventProb 0 βA x (E j)) atTop (𝓝 1) ∧
      Tendsto (fun j => eventProb 0 βH x (E j)) atTop (𝓝 0) := by
  rintro ⟨φ, _, E, hA, hH⟩
  have hc : Tendsto (fun j => eventProb 0 βA x (E j)ᶜ) atTop (𝓝 0) := by
    simpa [event_compl] using hA.const_sub 1
  obtain ⟨j, hjA, hjH⟩ := ((hc.eventually_lt_const (exp_pos (-(βA : ℝ) * x))).and
    (hH.eventually_lt_const (exp_pos (-(βH : ℝ) * x)))).exists
  have atom (β : ℝ≥0) (S : Set (Fin (φ j) → ℕ)) (hw : (fun _ => 0) ∈ S) :
      exp (-(β : ℝ) * x) ≤ eventProb 0 β x S := by
    refine (zero_path_lower β x _).trans ?_
    have h := le_hasSum (event_hasSum 0 β x S) (fun _ => 0) (fun w _ =>
      show 0 ≤ S.indicator (pathMass 0 β (φ j) x) w by
        by_cases h : w ∈ S <;> simp [h, mass_nonneg])
    simpa only [Set.indicator_of_mem hw] using h
  by_cases hw : (fun _ => 0) ∈ E j
  · exact (not_le.mpr hjH) (atom βH _ hw)
  · exact (not_le.mpr hjA) (atom βA _ hw)

end PoissonGaltonWatson
