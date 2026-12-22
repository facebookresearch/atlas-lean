/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection
public import MathlibExt.Probability.BranchingProcess.QuadraticFractionalLinear
import Mathlib.Tactic.FieldSimp

/-!
# What a branching-process survival bound does not bound

The binomial law with two trials distinguishes two approximations: its weak-selection survival
coefficient is four, and matching its offspring law to the one-copy transition of a two-copy
Wright–Fisher population does not give the same eventual fixation probability. The branching
process can have more than two copies, while fixation in the finite chain is absorbing.
-/

public section

open Filter Topology Set MeasureTheory ProbabilityTheory
open MathlibExt.Probability.GaltonWatson
open Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection

namespace Domains.Biology.PopulationGenetics

private theorem binomial_two_parameters {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) : extinctionProb (binomial 2 p) = (1 - (p : ℝ)) ^ 2 / (p : ℝ) ^ 2 ∧
      extinctionRate (binomial 2 p) = 2 * (1 - (p : ℝ)) := by
  have h₃ (k : ℕ) (hk : 3 ≤ k) : binomial 2 p {k} = 0 := by
    simp [binomial_singleton, Nat.choose_eq_zero_of_lt (show 2 < k from hk)]
  have ha : 0 < (binomial 2 p).real {0} := by rw [binomial_real_zero]; positivity
  have hb : (binomial 2 p).real {0} < (binomial 2 p).real {2} := by
    rw [binomial_real_zero, binomial_real_self]; nlinarith
  have h := extinctionProb_extinctionRate_of_quadratic h₃ ha hb
  rw [binomial_real_zero, binomial_real_self] at h
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- When the offspring law is `Bin(2,(1+s)/2)`, its mean is `1+s` but its ultimate survival
probability divided by `s` tends to **four** as `s` tends to zero from above. The function
`StatMech.Percolation.survivalProb` is the survival probability at the valid binomial parameters
`0 < s < 1`, a right neighborhood of zero.

Sources: R. Bürger, *Bounds for survival probabilities in supercritical Galton–Watson processes
and applications to population genetics*, arXiv:2503.21403v2, §5.6, Eq. (5.23) at `n = 2`. -/
theorem tendsto_binomial_two_survival_div :
    Tendsto (fun s : ℝ => StatMech.Percolation.survivalProb 2 ((1 + s) / 2) / s)
      (𝓝[>] 0) (𝓝 4) := by
  have hlim : ContinuousAt (fun s : ℝ => 4 / (1 + s) ^ 2) 0 := by fun_prop (disch := norm_num)
  apply (show Tendsto (fun s : ℝ => 4 / (1 + s) ^ 2) (𝓝[>] 0) (𝓝 4) by
    simpa using hlim.continuousWithinAt.tendsto).congr' ?_
  have hlt : Iio (1 : ℝ) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hlt] with s hs hs1
  change 0 < s at hs
  change s < 1 at hs1
  let p : unitInterval := ⟨(1 + s) / 2, by constructor <;> linarith⟩
  have hp : 1 / 2 < (p : ℝ) := by change 1 / 2 < (1 + s) / 2; linarith
  have hp1 : (p : ℝ) < 1 := by change (1 + s) / 2 < 1; linarith
  rw [show (1 + s) / 2 = (p : ℝ) from rfl,
    StatMech.Percolation.survivalProb_eq_one_sub_galtonWatson_extinctionProb,
    (binomial_two_parameters hp hp1).1]
  dsimp only [p]
  have hpos : 0 < 1 + s := by linarith
  field_simp
  ring

/-- Consider a Wright–Fisher population with two copies, started at one copy, whose next count
has law `Bin(2,p)`, `1/2 < p < 1`. Writing `q, γ` for the extinction probability and rate of the
Galton–Watson process with that very offspring law, the finite chain fixes with probability
`1/(1+q)`, strictly **above** the generation-four branching survival bound `(1-q)/(1-γ⁴ q)`.

Sources: Derived here from the absorbing-chain equations and R. Bürger, *Bounds for survival
probabilities in supercritical Galton–Watson processes and applications to population genetics*,
arXiv:2503.21403v2, Proposition 3.1 and Remark 4.13. Section 5.4 compares the two models by
approximation; it does not assert an exact transfer of the bound. -/
theorem binomial_two_survival_bound_lt_fixation (p : unitInterval) (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (w : Viabilities)
    (hrow : ∀ j : Fin 3, (viabilityWF 1 w).prob 1 j = (binomial 2 p).real {(j : ℕ)}) :
    let q := extinctionProb (binomial 2 p)
    let γ := extinctionRate (binomial 2 p)
    fixationProb 1 w 1 = 1 / (1 + q) ∧ (1 - q) / (1 - γ ^ 4 * q) < fixationProb 1 w 1 := by
  obtain ⟨hq, hγ⟩ := binomial_two_parameters hp hp1
  set t := (p : ℝ)
  have ht : 0 < t := by linarith
  have hu : 0 < 1 - t := by linarith
  set q := extinctionProb (binomial 2 p)
  set γ := extinctionRate (binomial 2 p)
  have hqt : q * t ^ 2 = (1 - t) ^ 2 := (eq_div_iff (pow_ne_zero 2 ht.ne')).mp hq
  have hq0 : 0 < q := hq ▸ div_pos (sq_pos_of_pos hu) (sq_pos_of_pos ht)
  have hq1 : q < 1 := by rw [hq, div_lt_one (sq_pos_of_pos ht)]; nlinarith
  have hspec := fixationProb_spec (N := 1) one_pos w
  have hf : fixationProb 1 w 1 = ∑ j : Fin 3, (viabilityWF 1 w).prob 1 j * fixationProb 1 w j :=
    hspec.1 1
  have h2 : fixationProb 1 w (2 : Fin 3) = 1 := hspec.2.2.1
  rw [Fin.sum_univ_three] at hf
  norm_num [hrow, hspec.2.1, h2, binomial_real_singleton, Nat.choose] at hf
  have hends : fixationProb 1 w 1 * (t ^ 2 + (1 - t) ^ 2) = t ^ 2 := by
    dsimp only [t]
    linear_combination hf
  have hA : 0 < 1 + q := by linarith
  have hfix : fixationProb 1 w 1 = 1 / (1 + q) := by
    rw [eq_div_iff hA.ne']
    apply mul_right_cancel₀ (pow_ne_zero 2 ht.ne')
    linear_combination hends + fixationProb 1 w 1 * hqt
  refine ⟨hfix, ?_⟩
  have hg0 : 0 < γ := by rw [hγ]; positivity
  have hg1 : γ < 1 := by rw [hγ]; linarith
  have hD : 0 < 1 - γ ^ 4 * q := sub_pos.mpr
    ((mul_le_of_le_one_left hq0.le (pow_le_one₀ hg0.le hg1.le)).trans_lt hq1)
  rw [hfix, div_lt_div_iff₀ hD hA]
  have hfour : 4 * t * (1 - t) < 1 := by
    nlinarith [sq_pos_of_pos (show 0 < 2 * t - 1 by linarith)]
  have hsquare := mul_self_lt_mul_self (show 0 ≤ 4 * t * (1 - t) by positivity) hfour
  have hgq : γ ^ 4 < q := by
    rw [hγ, hq, lt_div_iff₀ (sq_pos_of_pos ht)]
    nlinarith only [mul_lt_mul_of_pos_right hsquare (sq_pos_of_pos hu)]
  nlinarith only [mul_lt_mul_of_pos_right hgq hq0]

end Domains.Biology.PopulationGenetics
