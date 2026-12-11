/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.MarkovChain.AdditiveDrift
public import Domains.Biology.PopulationGenetics.Moran
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Polynomial adaptation time on unimodal and ridge landscapes

In the weak-mutation regime a population of size `N` is a single genotype `x ∈ {0, 1}^n`
(`Fin n → Bool`). In each step a site chosen uniformly at random is mutated, and the mutant
replaces `x` with Kimura's probability of fixation
`p_fix(Δf) = (1 - e^{-2βΔf}) / (1 - e^{-2NβΔf})`, where `Δf` is the fitness difference and `β`
the selection strength (`pFix`, defined through `kimuraFixation`, with the neutral value `1 / N`
at `Δf = 0`). This is the Markov chain `weakMutationMatrix N β f`, and `drift N β f x` is
its expected one-step change of fitness from `x`.

Following Heredia, Trubenová, Sudholt and Paixão, drift bounds give polynomial bounds on the
expected time to the fitness peak, through the additive drift theorem
(`Matrix.expectedHittingTime_le_of_drift`).

* **Unimodal landscapes.** If every genotype below the maximum fitness has a single-site mutant
  of strictly higher fitness, `N ≥ 3` and `β ≥ 1/2`, then off the peak
  `Δ(x) ≥ δ p_fix(δ) [1/n - (1 + 1/δ) e^{-2(N-1)βδ}]`, where `δ > 0` is at most every nonzero
  fitness change of a single-site mutation (`drift_ge_of_isUnimodal`); under
  `2(N-1)βδ ≥ ln((1 + 1/δ) c n)` with `c > 1` this is at least `(1 - 1/c) δ p_fix(δ) / n`
  (`drift_ge_of_isUnimodal_of_log_le`), and the expected time to the set of maxima is at most
  `c/(c-1) · n d / (δ p_fix(δ))`, where `d` bounds every fitness difference
  (`expectedHittingTime_le_of_isUnimodal`).
* **The ridge landscape** `f_ridge(x) = ∑_i ∏_{j ≤ i} x_j`, which counts the leading ones. For
  `N ≥ 3` and `β ≥ 1/2`, off the peak
  `Δ(x) ≥ (p_fix(1)/n) [1 - 3 e^{-2(N-1)β}] ≥ (1 - 3e^{-2}) p_fix(1)/n` (`drift_ridge_ge`,
  `drift_ridge_ge_const`), with `0.59 < 1 - 3e^{-2} < 0.6` (`one_sub_three_mul_exp_neg_two_mem`),
  and the expected time to the all-ones genotype is at most `n^2 / ((1 - 3e^{-2}) p_fix(1))`
  (`expectedHittingTime_ridge_le`).

## Main definitions

* `pFix N β Δ`: the fixation probability, `kimuraFixation (N β Δ) (1/N)`.
* The single-site mutant of `x` at `i` is `BooleanCube.flipCoord x i`.
* `weakMutationMatrix N β f`: the transition matrix of the weak-mutation regime on `Fin n → Bool`.
* `drift N β f x`: its expected one-step change of `f` from `x`.
* `IsUnimodal f`: every genotype below the maximum has a strictly fitter single-site mutant.
* `ridge x`: the ridge landscape `∑_i ∏_{j ≤ i} x_j`.

## Main results

* `pFix_eq_of_ne_zero`: `pFix` is the paper's `(1 - e^{-2βΔ}) / (1 - e^{-2NβΔ})` for `NβΔ ≠ 0`.
* `pFix_neg`: `p_fix(-Δ) = e^{-2(N-1)βΔ} p_fix(Δ)` (the paper's Lemma 2).
* `pFix_neg_add_le`: for `N ≥ 3` and `β, Δ, δ ≥ 0`, `p_fix(-(Δ + δ)) ≤ e^{-2βδ} p_fix(-Δ)` (its
  Lemma 3).
* `weakMutationMatrix_mem_rowStochastic`, `drift_eq`: the chain and its drift.
* The unimodal and ridge results listed above.

## Implementation notes

The time bounds are the paper's `O(·)` bounds with explicit constants, which the additive drift
theorem gives from the drift bounds: the paper uses the variable drift theorem with a constant
drift bound, which reduces to the additive one. The unimodal theorems take any `δ > 0` that is at
most every nonzero fitness change `|f (flipCoord x i) - f x|` of a single-site mutation, and any `d`
that bounds every fitness difference `|f x - f y|`; the smallest positive and the largest fitness
difference between two genotypes are such values. The paper's remark that the ridge bound holds
"for every selection strength above this constant", and its observation that the unimodal bound
can be loose or exponential in `d / δ`, are not stated.

The paper states the ridge drift bound with the constant `6/8`, which `1 - 3e^{-2} ≈ 0.594` does
not reach; the bound here uses `1 - 3e^{-2}`. In the proof of its Theorem 13 the paper writes
`∑_{k ≥ 1} k e^{-(k-1)} = e / (e - 1)^2`, where its main text has `e^2 / (e - 1)^2 ≤ 3`; the
proof here bounds this sum by `1 / (1 - e^{-1})^2 = e^2 / (e - 1)^2 ≤ 3`.

## References

* J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on
  correlated landscapes*, Genetics 205 (2017) 803–825: Methods ("Transition probabilities",
  Eq. (1); "Fitness landscapes"; "Simulations"); Results ("Adaptation in a general class of
  landscapes", Eqs. (6)–(8), and the ridge analysis with Fig. 4); Appendix A (Algorithm 1);
  Appendix B (Lemmas 2 and 3); Appendix C (Theorem 4); Appendix F (Theorems 12 and 13).
-/

@[expose] public section

open Finset Real Matrix
open BooleanCube (flipCoord flipCoord_apply_self flipCoord_apply_of_ne)
open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraFixation)

namespace Domains.Biology.PopulationGenetics.AdaptiveWalkDrift

/-! ### The fixation probability -/

/-- **Fixation probability in the weak-mutation regime.** For a population size `N : ℕ`, a
selection strength `β : ℝ` and a fitness difference `Δ : ℝ`,
$\mathrm{pFix}\,N\,\beta\,\Delta = \mathrm{kimuraFixation}(N\beta\Delta, 1/N)$: this is
$(1 - e^{-2\beta\Delta})/(1 - e^{-2N\beta\Delta})$ when $N\beta\Delta \ne 0$, and $1/N$ when
$N\beta\Delta = 0$, with $1/0$ read as $0$.

Source: introduced here, for the probability of fixation $p_{\mathrm{fix}}(\Delta f)$ of J. P.
Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks on correlated
landscapes*, Genetics 205 (2017) 803–825 (Methods, "Transition probabilities", Eq. (1)), which is
stated there as $(1 - e^{-2\beta\Delta f})/(1 - e^{-2N\beta\Delta f})$, Kimura's probability of
fixation. -/
noncomputable def pFix (N : ℕ) (β Δ : ℝ) : ℝ :=
  kimuraFixation (N * β * Δ) (1 / N)

/-- **The fixation probability in closed form.** For $N \ne 0$ and $\beta\Delta \ne 0$,

$$\mathrm{pFix}\,N\,\beta\,\Delta = \frac{1 - e^{-2\beta\Delta}}{1 - e^{-2N\beta\Delta}}.$$

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive
walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Methods, "Transition
probabilities", Eq. (1)); derived here, from `kimuraFixation_half`. -/
theorem pFix_eq_of_ne_zero {N : ℕ} {β Δ : ℝ} (hN : N ≠ 0) (h : β * Δ ≠ 0) :
    pFix N β Δ = (1 - exp (-(2 * β * Δ))) / (1 - exp (-(2 * N * β * Δ))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hσ : 2 * N * β * Δ ≠ 0 := by
    have : 2 * N * β * Δ = 2 * N * (β * Δ) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hN') h
  have hk := MathlibExt.Biology.PopulationGenetics.Moran.kimuraFixation_half hσ (1 / N)
  have h2 : 2 * N * β * Δ / 2 = N * β * Δ := by ring
  rw [h2] at hk
  rw [pFix, hk]
  congr 3
  field_simp

-- The sum `∑_{k < N} e^{-2βΔk}`, whose reciprocal is the fixation probability.
private noncomputable def fixSum (N : ℕ) (β Δ : ℝ) : ℝ :=
  ∑ k ∈ range N, exp (-(2 * β * Δ) * k)

private theorem fixSum_pos {N : ℕ} (hN : N ≠ 0) (β Δ : ℝ) : 0 < fixSum N β Δ :=
  Finset.sum_pos (fun _ _ => exp_pos _) (Finset.nonempty_range_iff.2 hN)

private theorem one_le_fixSum {N : ℕ} (hN : N ≠ 0) (β Δ : ℝ) : 1 ≤ fixSum N β Δ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [fixSum, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, exp_zero]
  have : 0 ≤ ∑ k ∈ range M, exp (-(2 * β * Δ) * ↑(k + 1)) :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  linarith

private theorem pFix_eq_inv_fixSum {N : ℕ} (hN : N ≠ 0) (β Δ : ℝ) :
    pFix N β Δ = (fixSum N β Δ)⁻¹ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  by_cases h : β * Δ = 0
  · have h0 : (N : ℝ) * β * Δ = 0 := by rw [mul_assoc, h, mul_zero]
    have h1 : 2 * β * Δ = 0 := by rw [mul_assoc, h, mul_zero]
    simp only [pFix, kimuraFixation, h0, ↓reduceIte, fixSum, h1, neg_zero, zero_mul, exp_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div]
  · rw [pFix_eq_of_ne_zero hN h, fixSum]
    set y := exp (-(2 * β * Δ)) with hy
    have hy1 : y ≠ 1 := by
      rw [hy, Ne, exp_eq_one_iff]
      intro h'
      apply h
      linarith
    have hpow : ∀ k : ℕ, exp (-(2 * β * Δ) * k) = y ^ k := fun k => by
      rw [hy, ← exp_nat_mul]
      ring_nf
    have hyN : exp (-(2 * N * β * Δ)) = y ^ N := by
      rw [← hpow]
      ring_nf
    simp_rw [hpow, hyN]
    have hgeom := mul_neg_geom_sum y N
    have h1y : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
    rw [← hgeom, div_mul_eq_div_div, div_self h1y, one_div]

/-- **Positivity of the fixation probability.** For $N \ne 0$,
$0 < \mathrm{pFix}\,N\,\beta\,\Delta$.

Source: derived here, from
$\mathrm{pFix}\,N\,\beta\,\Delta = \big(\sum_{k < N} e^{-2\beta\Delta k}\big)^{-1}$, for the
probability of fixation of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits
to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Eq. (1)). -/
theorem pFix_pos {N : ℕ} (hN : N ≠ 0) (β Δ : ℝ) : 0 < pFix N β Δ := by
  rw [pFix_eq_inv_fixSum hN]
  exact inv_pos.2 (fixSum_pos hN β Δ)

/-- **The fixation probability is at most one.** For $N \ne 0$,
$\mathrm{pFix}\,N\,\beta\,\Delta \le 1$.

Source: derived here, from
$\mathrm{pFix}\,N\,\beta\,\Delta = \big(\sum_{k < N} e^{-2\beta\Delta k}\big)^{-1}$, for the
probability of fixation of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits
to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Eq. (1)). -/
theorem pFix_le_one {N : ℕ} (hN : N ≠ 0) (β Δ : ℝ) : pFix N β Δ ≤ 1 := by
  rw [pFix_eq_inv_fixSum hN]
  exact inv_le_one_of_one_le₀ (one_le_fixSum hN β Δ)

/-- **The fixation probability increases with the fitness difference.** For $N \ne 0$ and
$0 \le \beta$, $\Delta \le \Delta'$ implies
$\mathrm{pFix}\,N\,\beta\,\Delta \le \mathrm{pFix}\,N\,\beta\,\Delta'$.

Source: derived here, from
$\mathrm{pFix}\,N\,\beta\,\Delta = \big(\sum_{k < N} e^{-2\beta\Delta k}\big)^{-1}$, for the
probability of fixation of J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits
to adaptive walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Eq. (1)). -/
theorem pFix_le_pFix {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 ≤ β) {Δ Δ' : ℝ} (h : Δ ≤ Δ') :
    pFix N β Δ ≤ pFix N β Δ' := by
  rw [pFix_eq_inv_fixSum hN, pFix_eq_inv_fixSum hN]
  refine inv_anti₀ (fixSum_pos hN β Δ') (Finset.sum_le_sum fun k _ => exp_le_exp.2 ?_)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg (mul_nonneg hβ hk) (sub_nonneg.2 h)]

/-- **Ratio of fixation probabilities.** For $N \ne 0$,

$$\mathrm{pFix}\,N\,\beta\,(-\Delta) = e^{-2(N-1)\beta\Delta}\,\mathrm{pFix}\,N\,\beta\,\Delta.$$

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix B, Lemma 2:
$p_{\mathrm{fix}}(-\Delta f)/p_{\mathrm{fix}}(+\Delta f) = e^{-2(N-1)\beta\Delta f}$, stated there
for $\beta > 0$, every real $\Delta f$ and $N \ge 1$); derived here: the form without a quotient,
and every real $\beta$. -/
theorem pFix_neg {N : ℕ} (hN : N ≠ 0) (β Δ : ℝ) :
    pFix N β (-Δ) = exp (-(2 * (N - 1) * β * Δ)) * pFix N β Δ := by
  rw [pFix_eq_inv_fixSum hN, pFix_eq_inv_fixSum hN]
  have hsum : fixSum N β (-Δ) = exp (2 * (N - 1) * β * Δ) * fixSum N β Δ := by
    rw [fixSum, fixSum, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [← exp_add]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsum, mul_inv, ← exp_neg]

/-- **Fixation of deleterious mutations decreases exponentially.** For $N \ge 3$, $0 \le \beta$,
$0 \le \Delta$ and $0 \le \delta$,

$$\mathrm{pFix}\,N\,\beta\,(-(\Delta + \delta)) \le
e^{-2\beta\delta}\,\mathrm{pFix}\,N\,\beta\,(-\Delta).$$

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix B, Lemma 3:
$p_{\mathrm{fix}}(-\Delta f) \ge e^{2\beta\delta}\,p_{\mathrm{fix}}(-\Delta f - \delta)$, stated
there for $N \ge 3$, $\delta, \beta > 0$ and $\Delta f > 0$); derived here: the same bound for
$\beta, \delta, \Delta \ge 0$. -/
theorem pFix_neg_add_le {N : ℕ} (hN : 3 ≤ N) {β Δ δ : ℝ} (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ δ) : pFix N β (-(Δ + δ)) ≤ exp (-(2 * β * δ)) * pFix N β (-Δ) := by
  have hN0 : N ≠ 0 := by omega
  rw [pFix_eq_inv_fixSum hN0, pFix_eq_inv_fixSum hN0]
  have hrhs : exp (-(2 * β * δ)) * (fixSum N β (-Δ))⁻¹ =
      (exp (2 * β * δ) * fixSum N β (-Δ))⁻¹ := by
    rw [mul_inv, exp_neg]
  rw [hrhs]
  refine inv_anti₀ (mul_pos (exp_pos _) (fixSum_pos hN0 _ _)) ?_
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
  set x := exp (2 * β * Δ) with hx
  set y := exp (2 * β * δ) with hy
  have hx1 : 1 ≤ x := one_le_exp (by positivity)
  have hy1 : 1 ≤ y := one_le_exp (by positivity)
  have hpx : ∀ k : ℕ, exp (-(2 * β * -Δ) * k) = x ^ k := fun k => by
    rw [hx, ← exp_nat_mul]
    ring_nf
  have hpxy : ∀ k : ℕ, exp (-(2 * β * -(Δ + δ)) * k) = (x * y) ^ k := fun k => by
    rw [hx, hy, ← exp_add, ← exp_nat_mul]
    ring_nf
  simp only [fixSum, hpx, hpxy]
  -- `y ∑_{k < M + 3} x^k ≤ ∑_{k < M + 3} (x y)^k`: the terms `k = 1, …, M + 2` gain, and the
  -- last of them also covers the loss `y - 1` of the term `k = 0`.
  have hdec : ∀ g : ℕ → ℝ,
      ∑ k ∈ range (M + 3), g k = g 0 + ∑ k ∈ range (M + 1), g (k + 1) + g (M + 2) := fun g => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  have h1 := hdec (fun k => y * x ^ k)
  have h2 := hdec (fun k => (x * y) ^ k)
  rw [Finset.mul_sum, h1, h2]
  have hmid : ∑ k ∈ range (M + 1), y * x ^ (k + 1) ≤ ∑ k ∈ range (M + 1), (x * y) ^ (k + 1) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow, mul_comm (x ^ (k + 1))]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hy1 (Nat.succ_ne_zero k))
      (pow_nonneg (by linarith) _)
  have hxM : 1 ≤ x ^ (M + 2) := one_le_pow₀ hx1
  have hyM : y ^ 2 ≤ y ^ (M + 2) := pow_le_pow_right₀ hy1 (by omega)
  have hlast : y * x ^ 0 + y * x ^ (M + 2) ≤ (x * y) ^ 0 + (x * y) ^ (M + 2) := by
    rw [pow_zero, pow_zero, mul_pow, mul_one]
    have h3 : x ^ (M + 2) * y ^ 2 ≤ x ^ (M + 2) * y ^ (M + 2) :=
      mul_le_mul_of_nonneg_left hyM (by positivity)
    have h4 : 0 ≤ (y - 1) * (x ^ (M + 2) * y - 1) :=
      mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 (one_le_mul_of_one_le_of_one_le hxM hy1))
    nlinarith [h3, h4]
  linarith

/-- **Backward contribution of a deleterious mutation.** For $N \ge 3$, $\beta \ge 1/2$ and
$0 < \delta \le L$, a mutation that lowers fitness by $L$ contributes

$$L\,\mathrm{pFix}\,N\,\beta\,(-L) \le (1 + \delta)\,\mathrm{pFix}\,N\,\beta\,(-\delta).$$

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Appendix F, proof of Theorem 12:
$g\,e^{-[g-\delta]} \le 1 + \delta$ with
$p_{\mathrm{fix}}[-g] \le e^{-2\beta[g-\delta]}\,p_{\mathrm{fix}}(-\delta)$); derived here as a
separate statement. -/
theorem mul_pFix_neg_le {N : ℕ} (hN : 3 ≤ N) {β δ L : ℝ} (hβ : 1 / 2 ≤ β) (hδ : 0 < δ)
    (hL : δ ≤ L) : L * pFix N β (-L) ≤ (1 + δ) * pFix N β (-δ) := by
  have hN0 : N ≠ 0 := by omega
  set u := L - δ with hu
  have hu0 : 0 ≤ u := by linarith
  have h3 : pFix N β (-L) ≤ exp (-(2 * β * u)) * pFix N β (-δ) := by
    have := pFix_neg_add_le hN (by linarith : (0 : ℝ) ≤ β) hδ.le hu0
    rwa [show δ + u = L by rw [hu]; ring] at this
  have hexp : exp (-(2 * β * u)) ≤ exp (-u) := exp_le_exp.2 (by nlinarith)
  have hue : u * exp (-u) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos u)]
    linarith [add_one_le_exp u]
  have hde : δ * exp (-u) ≤ δ := by
    have : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith
  have hp := (pFix_pos hN0 β (-δ)).le
  have hpL := (pFix_pos hN0 β (-L)).le
  calc L * pFix N β (-L) ≤ L * (exp (-u) * pFix N β (-δ)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hexp hp)) (by linarith)
    _ = (u * exp (-u) + δ * exp (-u)) * pFix N β (-δ) := by rw [hu]; ring
    _ ≤ (1 + δ) * pFix N β (-δ) := mul_le_mul_of_nonneg_right (by linarith) hp

/-! ### The weak-mutation chain -/

variable {n : ℕ}

/-- **Transition matrix of the weak-mutation regime.** For a population size $N$, a selection
strength $\beta$ and a fitness function `f : (Fin n → Bool) → ℝ`, the matrix
$P = \mathrm{weakMutationMatrix}\,N\,\beta\,f$ is

$$P(x, y) = \mathbf{1}_{y = x}\Big(1 - \frac{1}{n}\sum_i p_i(x)\Big) + \frac{1}{n}\sum_i
\mathbf{1}_{y = \mathrm{flipCoord}\,x\,i}\,p_i(x),$$

where $p_i(x) = \mathrm{pFix}\,N\,\beta\,(f(\mathrm{flipCoord}\,x\,i) - f(x))$.

Source: introduced here, for the weak-mutation regime of J. P. Heredia, B. Trubenová, D. Sudholt and
T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Methods, "Transition probabilities" and "Simulations"; Appendix A, Algorithm 1, with local
mutations), which is stated there as a process that in each step mutates a site chosen uniformly at
random and accepts the mutant with probability $p_{\mathrm{fix}}(\Delta f)$. -/
noncomputable def weakMutationMatrix (N : ℕ) (β : ℝ) (f : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ := fun x y =>
  (if y = x then 1 - (∑ i, pFix N β (f (flipCoord x i) - f x)) / n else 0) +
    (∑ i, if y = flipCoord x i then pFix N β (f (flipCoord x i) - f x) else 0) / n

/-- **Drift in fitness.** For a population size $N$, a selection strength $\beta$, a fitness
function $f$ and a genotype $x$, $\mathrm{drift}\,N\,\beta\,f\,x = \sum_y P(x, y)\, f(y) - f(x)$,
where $P = \mathrm{weakMutationMatrix}\,N\,\beta\,f$.

Source: introduced here, for the drift $\Delta(x)$ of J. P. Heredia, B. Trubenová, D. Sudholt and
T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Methods, "Drift analysis"; Eqs. (6) and (7)), which is stated there as the expected
progress of a step. -/
noncomputable def drift (N : ℕ) (β : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y, weakMutationMatrix N β f x y * f y - f x

/-- **One-step mean under the weak-mutation chain.** For every function $g$, with
$P = \mathrm{weakMutationMatrix}\,N\,\beta\,f$,

$$\sum_y P(x, y)\, g(y) = g(x) + \frac{1}{n}\sum_i
\mathrm{pFix}\,N\,\beta\,\big(f(\mathrm{flipCoord}\,x\,i) -
f(x)\big)\big(g(\mathrm{flipCoord}\,x\,i) - g(x)\big).$$

Source: derived here, from the definition of `weakMutationMatrix`. -/
theorem sum_weakMutationMatrix_mul (N : ℕ) (β : ℝ) (f g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    ∑ y, weakMutationMatrix N β f x y * g y =
      g x + (∑ i, pFix N β (f (flipCoord x i) - f x) * (g (flipCoord x i) - g x)) / n := by
  simp only [weakMutationMatrix, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

/-- **Drift as a sum over sites.**
$\mathrm{drift}\,N\,\beta\,f\,x = \frac{1}{n}\sum_i \mathrm{pFix}\,N\,\beta\,(\Delta_i)\,\Delta_i$,
where $\Delta_i = f(\mathrm{flipCoord}\,x\,i) - f(x)$.

Source: derived here, from the definitions of `drift` and `weakMutationMatrix`. -/
theorem drift_eq (N : ℕ) (β : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    drift N β f x =
      (∑ i, pFix N β (f (flipCoord x i) - f x) * (f (flipCoord x i) - f x)) / n := by
  rw [drift, sum_weakMutationMatrix_mul]
  ring

/-- **The weak-mutation matrix is stochastic.** For $N \ne 0$, every fitness function $f$ and every
$\beta$, $\mathrm{weakMutationMatrix}\,N\,\beta\,f$ has nonnegative entries and rows summing to $1$.

Source: derived here, from $0 < \mathrm{pFix} \le 1$. -/
theorem weakMutationMatrix_mem_rowStochastic {N : ℕ} (hN : N ≠ 0) (β : ℝ)
    (f : (Fin n → Bool) → ℝ) : weakMutationMatrix N β f ∈ rowStochastic ℝ (Fin n → Bool) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun x y => ?_, fun x => ?_⟩
  · have hS : (∑ i, pFix N β (f (flipCoord x i) - f x)) / n ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · rw [div_le_one (Nat.cast_pos.2 hn)]
        calc ∑ i, pFix N β (f (flipCoord x i) - f x) ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => pFix_le_one hN _ _
          _ = n := by simp
    refine add_nonneg ?_ (div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg n))
    · split_ifs
      · linarith
      · exact le_rfl
    · split_ifs
      · exact (pFix_pos hN _ _).le
      · exact le_rfl
  · have := sum_weakMutationMatrix_mul N β f (fun _ => 1) x
    simpa using this

/-! ### Unimodal landscapes -/

/-- **Unimodal fitness function.** A fitness function `f : (Fin n → Bool) → ℝ` is unimodal when
every genotype below the maximum fitness has a single-site mutant of strictly higher fitness: if
$f(x) < f(y)$ for some $y$, then $f(x) < f(\mathrm{flipCoord}\,x\,i)$ for some site $i$.

Source: introduced here, for the unimodal functions of J. P. Heredia, B. Trubenová, D. Sudholt
and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205
(2017) 803–825 (Results, "Adaptation in a general class of landscapes"), which are stated there
as the functions with only one maximum, every genotype other than the peak having a mutational
neighbour of higher fitness. -/
def IsUnimodal (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, (∃ y, f x < f y) → ∃ i, f x < f (flipCoord x i)

/-- **Drift on a unimodal landscape.** Let $f$ be unimodal, $N \ge 3$, $\beta \ge 1/2$, and
$\delta > 0$ at most every nonzero fitness change of a single-site mutation
($\delta \le |f(\mathrm{flipCoord}\,x\,i) - f(x)|$ whenever $f(\mathrm{flipCoord}\,x\,i) \ne f(x)$;
the smallest positive fitness difference between two genotypes is such a $\delta$). Then at every
genotype $x$ below the maximum fitness

$$\Delta(x) \ge \delta\,p_{\mathrm{fix}}(\delta)\Big[\frac{1}{n} - \Big(1 +
\frac{1}{\delta}\Big)e^{-2(N-1)\beta\delta}\Big],$$

where $\Delta(x) = \mathrm{drift}\,N\,\beta\,f\,x$ and
$p_{\mathrm{fix}}(\delta) = \mathrm{pFix}\,N\,\beta\,\delta$.

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive
walks on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, "Adaptation in a general
class of landscapes", Eq. (6); Appendix F, proof of Theorem 12), where $\delta$ is the minimum
fitness increase or decrease. -/
theorem drift_ge_of_isUnimodal {N : ℕ} {β δ : ℝ} {f : (Fin n → Bool) → ℝ} (hN : 3 ≤ N)
    (hβ : 1 / 2 ≤ β) (hf : IsUnimodal f) (hδ : 0 < δ)
    (hδf : ∀ x i, f (flipCoord x i) ≠ f x → δ ≤ |f (flipCoord x i) - f x|) {x : Fin n → Bool}
    (hx : ∃ y, f x < f y) :
    δ * pFix N β δ * (1 / n - (1 + 1 / δ) * exp (-(2 * (N - 1) * β * δ))) ≤ drift N β f x := by
  obtain ⟨i₀, hi₀⟩ := hf x hx
  have hN0 : N ≠ 0 := by omega
  have hβ0 : 0 ≤ β := by linarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i₀)
  rw [drift_eq]
  set a : Fin n → ℝ := fun i =>
    pFix N β (f (flipCoord x i) - f x) * (f (flipCoord x i) - f x) with ha
  set B := (1 + δ) * pFix N β (-δ) with hB
  have hB0 : 0 ≤ B := mul_nonneg (by linarith) (pFix_pos hN0 β _).le
  -- The improving mutation at `i₀` contributes at least `δ p_fix(δ)`.
  have hfwd : δ * pFix N β δ ≤ a i₀ := by
    have hg : δ ≤ f (flipCoord x i₀) - f x := by
      have := hδf x i₀ (ne_of_gt hi₀)
      rwa [abs_of_pos (sub_pos.2 hi₀)] at this
    calc δ * pFix N β δ ≤ (f (flipCoord x i₀) - f x) * pFix N β (f (flipCoord x i₀) - f x) :=
          mul_le_mul hg (pFix_le_pFix hN0 hβ0 hg) (pFix_pos hN0 β δ).le (by linarith)
      _ = a i₀ := mul_comm _ _
  -- Every other mutation contributes at least `-(1 + δ) p_fix(-δ)`.
  have hback : ∀ i, -B ≤ a i := by
    intro i
    by_cases hgi : 0 ≤ f (flipCoord x i) - f x
    · have : 0 ≤ a i := mul_nonneg (pFix_pos hN0 β _).le hgi
      linarith
    · replace hgi := not_le.1 hgi
      have hne : f (flipCoord x i) ≠ f x := fun h => by simp [h] at hgi
      have hL : δ ≤ -(f (flipCoord x i) - f x) := by
        have := hδf x i hne
        rwa [abs_of_neg hgi] at this
      have h := mul_pFix_neg_le hN hβ hδ hL
      rw [neg_neg] at h
      have : a i = -(-(f (flipCoord x i) - f x) * pFix N β (f (flipCoord x i) - f x)) := by
        rw [ha]
        ring
      rw [this]
      linarith
  have hsum : a i₀ - n * B ≤ ∑ i, a i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h1 : ∑ i ∈ univ.erase i₀, -B ≤ ∑ i ∈ univ.erase i₀, a i :=
      Finset.sum_le_sum fun i _ => hback i
    have h2 : ((univ.erase i₀).card : ℝ) ≤ n := by
      have := Finset.card_erase_le (s := (univ : Finset (Fin n))) (a := i₀)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have hBeq : B = δ * pFix N β δ * ((1 + 1 / δ) * exp (-(2 * (N - 1) * β * δ))) := by
    rw [hB, pFix_neg hN0]
    field_simp
    ring
  rw [le_div_iff₀ hn]
  have hδp : 0 ≤ δ * pFix N β δ := mul_nonneg hδ.le (pFix_pos hN0 β _).le
  calc δ * pFix N β δ * (1 / n - (1 + 1 / δ) * exp (-(2 * (N - 1) * β * δ))) * n
      = δ * pFix N β δ - n * B := by rw [hBeq]; field_simp
    _ ≤ a i₀ - n * B := by linarith
    _ ≤ ∑ i, a i := hsum

/-- **Drift on a unimodal landscape under strong selection.** Under the hypotheses of
`drift_ge_of_isUnimodal`, if moreover $c > 1$ and $\ln((1 + 1/\delta)\,c\,n) \le 2(N-1)\beta\delta$,
then at every genotype $x$ below the maximum fitness

$$\Delta(x) \ge (1 - 1/c)\,\delta\,p_{\mathrm{fix}}(\delta)/n,$$

where $\Delta(x) = \mathrm{drift}\,N\,\beta\,f\,x$ and
$p_{\mathrm{fix}}(\delta) = \mathrm{pFix}\,N\,\beta\,\delta$.

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, "Adaptation in a general class of
landscapes", Eq. (7): $\Delta(x) \ge \gamma\,\delta\,p_{\mathrm{fix}}(\delta)/n$ for some constant
$\gamma > 0$; Appendix F, proof of Theorem 12, with $1/n - 1/(cn)$); derived here: the constant
$\gamma = 1 - 1/c$. -/
theorem drift_ge_of_isUnimodal_of_log_le {N : ℕ} {β δ c : ℝ} {f : (Fin n → Bool) → ℝ}
    (hN : 3 ≤ N) (hβ : 1 / 2 ≤ β) (hf : IsUnimodal f) (hδ : 0 < δ)
    (hδf : ∀ x i, f (flipCoord x i) ≠ f x → δ ≤ |f (flipCoord x i) - f x|) (hc : 1 < c)
    (hsel : log ((1 + 1 / δ) * c * n) ≤ 2 * (N - 1) * β * δ) {x : Fin n → Bool}
    (hx : ∃ y, f x < f y) :
    (1 - 1 / c) * δ * pFix N β δ / n ≤ drift N β f x := by
  have h6 := drift_ge_of_isUnimodal hN hβ hf hδ hδf hx
  obtain ⟨i₀, -⟩ := hf x hx
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i₀)
  have hN0 : N ≠ 0 := by omega
  have hc0 : 0 < c := by linarith
  have hK : 0 < (1 + 1 / δ) * c * n := by positivity
  have hexp : (1 + 1 / δ) * exp (-(2 * (N - 1) * β * δ)) ≤ 1 / (c * n) := by
    have h1 : (1 + 1 / δ) * c * n ≤ exp (2 * (N - 1) * β * δ) := by
      rw [← exp_log hK]
      exact exp_le_exp.2 hsel
    have hea := exp_pos (2 * (N - 1) * β * δ)
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hea (by positivity)]
    linarith
  have hδp : 0 ≤ δ * pFix N β δ := mul_nonneg hδ.le (pFix_pos hN0 β _).le
  calc (1 - 1 / c) * δ * pFix N β δ / n = δ * pFix N β δ * (1 / n - 1 / (c * n)) := by
        field_simp
    _ ≤ δ * pFix N β δ * (1 / n - (1 + 1 / δ) * exp (-(2 * (N - 1) * β * δ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hδp
    _ ≤ drift N β f x := h6

/-- **Adaptation time on a unimodal landscape.** Let $f$ be unimodal, $N \ge 3$, $\beta \ge 1/2$,
$\delta > 0$ at most every nonzero fitness change of a single-site mutation, $d$ at least every
fitness difference $|f(x) - f(y)|$ (the largest fitness difference between two genotypes is such a
$d$), $c > 1$ and $\ln((1 + 1/\delta)\,c\,n) \le 2(N-1)\beta\delta$. Then from every genotype $x$
the expected hitting time of the set of maxima of $f$ under the weak-mutation chain is at most

$$\frac{c}{c-1}\cdot\frac{n\,d}{\delta\,p_{\mathrm{fix}}(\delta)}, \quad p_{\mathrm{fix}}(\delta) =
\mathrm{pFix}\,N\,\beta\,\delta.$$

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, "Adaptation in a general class of
landscapes", Eq. (8): $T_{\mathrm{unimodal}} \le O[n/p_{\mathrm{fix}}(\delta) \cdot d/\delta]$;
Appendix F, Theorem 12); derived here: the explicit constant, from
`drift_ge_of_isUnimodal_of_log_le` and the additive drift theorem
`Matrix.expectedHittingTime_le_of_drift`. -/
theorem expectedHittingTime_le_of_isUnimodal {N : ℕ} {β δ c d : ℝ} {f : (Fin n → Bool) → ℝ}
    (hN : 3 ≤ N) (hβ : 1 / 2 ≤ β) (hf : IsUnimodal f) (hδ : 0 < δ)
    (hδf : ∀ x i, f (flipCoord x i) ≠ f x → δ ≤ |f (flipCoord x i) - f x|)
    (hd : ∀ x y, |f x - f y| ≤ d)
    (hc : 1 < c) (hsel : log ((1 + 1 / δ) * c * n) ≤ 2 * (N - 1) * β * δ) (x : Fin n → Bool) :
    expectedHittingTime (weakMutationMatrix N β f) {y | ∀ z, f z ≤ f y} x ≤
      ENNReal.ofReal (c / (c - 1) * n * d / (δ * pFix N β δ)) := by
  by_cases hx : x ∈ {y | ∀ z, f z ≤ f y}
  · rw [expectedHittingTime_of_mem hx]
    exact zero_le
  have hx' : ∃ y, f x < f y := by simpa [not_forall, not_le] using hx
  obtain ⟨i₀, -⟩ := hf x hx'
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i₀)
  have hN0 : N ≠ 0 := by omega
  have hc1 : 0 < 1 - 1 / c := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hc
  have hp := pFix_pos hN0 β δ
  set M := Finset.univ.sup' Finset.univ_nonempty f with hM
  set c₀ := (1 - 1 / c) * δ * pFix N β δ / n with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hP := weakMutationMatrix_mem_rowStochastic hN0 β f
  have hdrift : ∀ z ∉ {y | ∀ w, f w ≤ f y},
      ∑ y, weakMutationMatrix N β f z y * (M - f y) ≤ (M - f z) - c₀ := by
    intro z hz
    have hz' : ∃ y, f z < f y := by simpa [not_forall, not_le] using hz
    have h7 := drift_ge_of_isUnimodal_of_log_le hN hβ hf hδ hδf hc hsel hz'
    have hrow := (mem_rowStochastic_iff_sum.1 hP).2 z
    have hsum : ∑ y, weakMutationMatrix N β f z y * (M - f y) =
        M * ∑ y, weakMutationMatrix N β f z y - ∑ y, weakMutationMatrix N β f z y * f y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, hrow]
    have hdr : drift N β f z = ∑ y, weakMutationMatrix N β f z y * f y - f z := rfl
    linarith
  have hbound := expectedHittingTime_le_of_drift (fun x y => nonneg_of_mem_rowStochastic hP)
    (g := fun y => M - f y) (fun y => sub_nonneg.2 (Finset.le_sup' f (Finset.mem_univ y)))
    hc₀pos hdrift x
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  have hgx : M - f x ≤ d := by
    rw [hM, hy₀]
    exact (le_abs_self _).trans (hd y₀ x)
  calc (M - f x) / c₀ ≤ d / c₀ := div_le_div_of_nonneg_right hgx hc₀pos.le
    _ = c / (c - 1) * n * d / (δ * pFix N β δ) := by
        have hc' : c - 1 ≠ 0 := by linarith
        rw [hc₀]
        field_simp

/-! ### The ridge landscape -/

/-- **Ridge landscape.** For a genotype `x : Fin n → Bool`,
$\mathrm{ridge}\,x = \sum_i \prod_{j \le i} x_j$, with the allele $x_j$ read as $1$ for `true` and
$0$ for `false`.

Source: introduced here, for the ridge function
$f_{\mathrm{ridge}}(x) = \sum_{i=1}^n \prod_{j=1}^i x_j$ of J. P. Heredia, B. Trubenová, D. Sudholt
and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Methods, "Fitness landscapes"), which is stated there for bit strings $x \in \{0, 1\}^n$.
-/
noncomputable def ridge (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, ∏ j ∈ Finset.Iic i, if x j then (1 : ℝ) else 0

/-- **The ridge landscape counts leading ones.** $\mathrm{ridge}\,x$ is the number of sites $i$ with
$x_j = \mathrm{true}$ for every $j \le i$.

Source: derived here, for the ridge function of J. P. Heredia, B. Trubenová, D. Sudholt and
T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Results, "Adaptation in a general class of landscapes"), which "counts the number of
leading ones in a bit string". -/
theorem ridge_eq_card (x : Fin n → Bool) :
    ridge x = ((univ.filter fun i : Fin n => ∀ j ≤ i, x j = true).card : ℝ) := by
  simp only [ridge, Finset.prod_boole, Finset.mem_Iic]
  rw [Finset.sum_boole]

/-- **Ridge value from the first zero.** If $x_k = \mathrm{false}$ and $x_j = \mathrm{true}$ for
every $j < k$, then $\mathrm{ridge}\,x = k$.

Source: derived here, from `ridge_eq_card`. -/
theorem ridge_eq_of_eq_false {x : Fin n → Bool} {k : Fin n} (hk : x k = false)
    (hlt : ∀ j < k, x j = true) : ridge x = ((k : ℕ) : ℝ) := by
  rw [ridge_eq_card]
  have hset : (univ.filter fun i : Fin n => ∀ j ≤ i, x j = true) = Finset.Iio k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h
      by_contra hik
      have := h k (not_lt.1 hik)
      rw [hk] at this
      exact Bool.false_ne_true this
    · intro hik j hji
      exact hlt j (lt_of_le_of_lt hji hik)
  rw [hset, Fin.card_Iio]

/-- **Ridge value of the all-ones genotype.** If $x_j = \mathrm{true}$ for every $j$, then
$\mathrm{ridge}\,x = n$.

Source: derived here, from `ridge_eq_card`. -/
theorem ridge_of_forall {x : Fin n → Bool} (h : ∀ j, x j = true) : ridge x = n := by
  rw [ridge_eq_card]
  have hset : (univ.filter fun i : Fin n => ∀ j ≤ i, x j = true) = univ := by
    ext i
    simp [h]
  rw [hset, Finset.card_univ, Fintype.card_fin]

/-- **Leading ones up to a site.** If $x_j = \mathrm{true}$ for every $j \le k$, then
$k + 1 \le \mathrm{ridge}\,x$.

Source: derived here, from `ridge_eq_card`. -/
theorem le_ridge_of_forall_le {x : Fin n → Bool} {k : Fin n} (h : ∀ j ≤ k, x j = true) :
    ((k : ℕ) : ℝ) + 1 ≤ ridge x := by
  rw [ridge_eq_card]
  have hsub : Finset.Iic k ⊆ univ.filter fun i : Fin n => ∀ j ≤ i, x j = true := by
    intro i hi
    rw [Finset.mem_Iic] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => h j (hj.trans hi)
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  exact_mod_cast this

/-- **The ridge landscape is bounded by the number of sites.** $\mathrm{ridge}\,x \le n$ for every
genotype $x$.

Source: derived here, from `ridge_eq_card`. -/
theorem ridge_le (x : Fin n → Bool) : ridge x ≤ n := by
  rw [ridge_eq_card]
  have := Finset.card_filter_le (univ : Finset (Fin n)) (fun i => ∀ j ≤ i, x j = true)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- **Flipping a leading one.** If $x_j = \mathrm{true}$ for every $j < k$ and $i < k$, then
$\mathrm{ridge}(\mathrm{flipCoord}\,x\,i) = i$.

Source: derived here, for the ridge function of J. P. Heredia, B. Trubenová, D. Sudholt and
T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Results, "Adaptation in a general class of landscapes": flipping one of the leading ones
can result in a drastic fitness loss). -/
theorem ridge_flip_of_lt {x : Fin n → Bool} {k : Fin n} (hlt : ∀ j < k, x j = true) {i : Fin n}
    (hi : i < k) : ridge (flipCoord x i) = ((i : ℕ) : ℝ) := by
  apply ridge_eq_of_eq_false
  · rw [flipCoord_apply_self, hlt i hi]
    rfl
  · intro j hj
    rw [flipCoord_apply_of_ne x (ne_of_lt hj)]
    exact hlt j (hj.trans hi)

/-- **Flipping the first zero.** If $k$ is the first zero of $x$, then
$k + 1 \le \mathrm{ridge}(\mathrm{flipCoord}\,x\,k)$.

Source: derived here, for the ridge function of J. P. Heredia, B. Trubenová, D. Sudholt and
T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Results, "Adaptation in a general class of landscapes": flipping the first zero increases
fitness, by more than one when ones follow it). -/
theorem le_ridge_flip_self {x : Fin n → Bool} {k : Fin n} (hk : x k = false)
    (hlt : ∀ j < k, x j = true) : ((k : ℕ) : ℝ) + 1 ≤ ridge (flipCoord x k) := by
  apply le_ridge_of_forall_le
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | hjk
  · simp [hk]
  · rw [flipCoord_apply_of_ne x (ne_of_lt hjk)]
    exact hlt j hjk

/-- **Flipping a site after the first zero.** If $k$ is the first zero of $x$ and $k < i$, then
$\mathrm{ridge}(\mathrm{flipCoord}\,x\,i) = k$.

Source: derived here, for the ridge function of J. P. Heredia, B. Trubenová, D. Sudholt and
T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205 (2017)
803–825 (Results, "Adaptation in a general class of landscapes": flipping any other zero gives the
same fitness). -/
theorem ridge_flip_of_gt {x : Fin n → Bool} {k : Fin n} (hk : x k = false)
    (hlt : ∀ j < k, x j = true) {i : Fin n} (hi : k < i) :
    ridge (flipCoord x i) = ((k : ℕ) : ℝ) := by
  apply ridge_eq_of_eq_false
  · rw [flipCoord_apply_of_ne x (ne_of_lt hi)]
    exact hk
  · intro j hj
    rw [flipCoord_apply_of_ne x (ne_of_lt (hj.trans hi))]
    exact hlt j hj

/-- **Drift on the ridge landscape.** For $N \ge 3$ and $\beta \ge 1/2$, at every genotype $x$ with
a zero ($x_j = \mathrm{false}$ for some $j$)

$$\Delta(x) \ge \frac{p_{\mathrm{fix}}(1)}{n}\big[1 - 3e^{-2(N-1)\beta}\big],$$

where $\Delta(x) = \mathrm{drift}\,N\,\beta\,\mathrm{ridge}\,x$ and
$p_{\mathrm{fix}}(1) = \mathrm{pFix}\,N\,\beta\,1$.

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, "Adaptation in a general class of
landscapes", the ridge analysis: $\Delta \ge (1/n)\,p_{\mathrm{fix}}(1)\,[1 - 3e^{-2(N-1)\beta}]$;
Appendix F, proof of Theorem 13). -/
theorem drift_ridge_ge {N : ℕ} {β : ℝ} (hN : 3 ≤ N) (hβ : 1 / 2 ≤ β) {x : Fin n → Bool}
    (hx : ∃ j, x j = false) :
    pFix N β 1 / n * (1 - 3 * exp (-(2 * (N - 1) * β))) ≤ drift N β ridge x := by
  obtain ⟨k, hk, hlt⟩ : ∃ k, x k = false ∧ ∀ j < k, x j = true := by
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, hk, hmin⟩ :=
      (univ.filter fun i => x i = false).exists_min_image id ⟨j, by simp [hj]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hk hmin
    refine ⟨k, hk, fun i hi => ?_⟩
    by_contra hne
    exact absurd hi (not_lt.2 (hmin i (by simpa using hne)))
  have hN0 : N ≠ 0 := by omega
  have hβ0 : 0 ≤ β := by linarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos k)
  have hrx : ridge x = ((k : ℕ) : ℝ) := ridge_eq_of_eq_false hk hlt
  set p1 := pFix N β 1 with hp1
  set h : Fin n → ℝ := fun i =>
    (((k : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * pFix N β (-(((k : ℕ) : ℝ) - ((i : ℕ) : ℝ))) with hh
  set a : Fin n → ℝ := fun i =>
    pFix N β (ridge (flipCoord x i) - ridge x) * (ridge (flipCoord x i) - ridge x) with ha
  -- Pointwise lower bound on the contributions.
  have hab : ∀ i, (if i = k then p1 else 0) - (if i < k then h i else 0) ≤ a i := by
    intro i
    rcases lt_trichotomy i k with hik | rfl | hik
    · have hne : i ≠ k := ne_of_lt hik
      simp only [hne, ↓reduceIte, hik, zero_sub, ha, hh]
      rw [ridge_flip_of_lt hlt hik, hrx]
      have : ((i : ℕ) : ℝ) - ((k : ℕ) : ℝ) = -(((k : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by ring
      rw [this]
      linarith
    · simp only [↓reduceIte, lt_irrefl, sub_zero, ha]
      have hg : 1 ≤ ridge (flipCoord x i) - ridge x := by
        have := le_ridge_flip_self hk hlt
        rw [hrx]
        linarith
      calc p1 = 1 * pFix N β 1 := (one_mul _).symm
        _ ≤ (ridge (flipCoord x i) - ridge x) * pFix N β (ridge (flipCoord x i) - ridge x) :=
            mul_le_mul hg (pFix_le_pFix hN0 hβ0 hg) (pFix_pos hN0 β 1).le (by linarith)
        _ = _ := mul_comm _ _
    · have hne : i ≠ k := ne_of_gt hik
      have hnlt : ¬ i < k := not_lt.2 hik.le
      simp only [hne, ↓reduceIte, hnlt, sub_zero, ha]
      rw [ridge_flip_of_gt hk hlt hik, hrx, sub_self, mul_zero]
  -- The backward contributions sum to at most `3 p_fix(-1)`.
  have hback : ∑ i ∈ univ.filter (· < k), h i ≤ 3 * pFix N β (-1) := by
    set r := exp (-1) with hr
    have hr0 : 0 ≤ r := (exp_pos _).le
    have hr1 : r < 1 := by rw [hr, exp_lt_one_iff]; norm_num
    set G : ℕ → ℝ := fun m => ((m : ℝ) + 1) * r ^ m with hG
    have hG0 : ∀ m, 0 ≤ G m := fun m => mul_nonneg (by positivity) (pow_nonneg hr0 m)
    have hpt : ∀ i ∈ univ.filter (· < k), h i ≤ G ((k : ℕ) - 1 - (i : ℕ)) * pFix N β (-1) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hik : (i : ℕ) < (k : ℕ) := hi
      set m := (k : ℕ) - 1 - (i : ℕ) with hm
      have hkm : (k : ℕ) = m + 1 + (i : ℕ) := by omega
      have hcast : ((k : ℕ) : ℝ) - ((i : ℕ) : ℝ) = (m : ℝ) + 1 := by
        rw [hkm]
        push_cast
        ring
      simp only [hh, hG]
      rw [hcast]
      have h3 : pFix N β (-((m : ℝ) + 1)) ≤ exp (-(2 * β * m)) * pFix N β (-1) := by
        have := pFix_neg_add_le hN hβ0 zero_le_one (Nat.cast_nonneg m)
        rwa [add_comm (1 : ℝ)] at this
      have hexp : exp (-(2 * β * m)) ≤ r ^ m := by
        rw [hr, ← exp_nat_mul]
        exact exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hp := (pFix_pos hN0 β (-1)).le
      calc ((m : ℝ) + 1) * pFix N β (-((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) * (exp (-(2 * β * m)) * pFix N β (-1)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ ((m : ℝ) + 1) * (r ^ m * pFix N β (-1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hp) (by positivity)
        _ = ((m : ℝ) + 1) * r ^ m * pFix N β (-1) := by ring
    have hinj : Set.InjOn (fun i : Fin n => (k : ℕ) - 1 - (i : ℕ)) (univ.filter (· < k)) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      have hi' : (i : ℕ) < (k : ℕ) := hi
      have hj' : (j : ℕ) < (k : ℕ) := hj
      simp only at hij
      exact Fin.ext (by omega)
    have hsumG : ∑ i ∈ univ.filter (· < k), G ((k : ℕ) - 1 - (i : ℕ)) ≤ 1 / (1 - r) ^ 2 := by
      rw [← Finset.sum_image (f := G) hinj]
      -- `∑_{m ≥ 0} (m + 1) r^m = 1 / (1 - r)^2`.
      have hA := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
        (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
      have hB := hasSum_geometric_of_lt_one hr0 hr1
      have hr' : 1 - r ≠ 0 := sub_ne_zero.2 (ne_of_gt hr1)
      have hGsum : HasSum G (1 / (1 - r) ^ 2) := by
        convert hA.add hB using 1
        · funext m
          simp only [hG]
          ring
        · field_simp
          ring
      exact sum_le_hasSum _ (fun m _ => hG0 m) hGsum
    calc ∑ i ∈ univ.filter (· < k), h i
        ≤ ∑ i ∈ univ.filter (· < k), G ((k : ℕ) - 1 - (i : ℕ)) * pFix N β (-1) :=
          Finset.sum_le_sum hpt
      _ = (∑ i ∈ univ.filter (· < k), G ((k : ℕ) - 1 - (i : ℕ))) * pFix N β (-1) := by
          rw [Finset.sum_mul]
      _ ≤ 3 * pFix N β (-1) := by
          have h3 : 1 / (1 - r) ^ 2 ≤ 3 := by
            have he := Real.exp_one_gt_d9
            have hr37 : r < 0.37 := by
              rw [hr, exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
              linarith
            have hr0' : 0 < 1 - r := by linarith
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact mul_le_mul_of_nonneg_right (hsumG.trans h3) (pFix_pos hN0 β (-1)).le
  have hsumb : ∑ i, ((if i = k then p1 else 0) - (if i < k then h i else 0)) =
      p1 - ∑ i ∈ univ.filter (· < k), h i := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_filter]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hm1 : pFix N β (-1) = exp (-(2 * (N - 1) * β)) * p1 := by
    rw [pFix_neg hN0, mul_one]
  rw [drift_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]
  calc p1 * (1 - 3 * exp (-(2 * (N - 1) * β))) = p1 - 3 * pFix N β (-1) := by
        rw [hm1]
        ring
    _ ≤ p1 - ∑ i ∈ univ.filter (· < k), h i := by linarith
    _ = ∑ i, ((if i = k then p1 else 0) - (if i < k then h i else 0)) := hsumb.symm
    _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hab i

/-- **The ridge constant.** $0.59 < 1 - 3e^{-2} < 0.6$.

Source: derived here, for the constant $1 - 3/e^2$ of J. P. Heredia, B. Trubenová, D. Sudholt
and T. Paixão, *Selection limits to adaptive walks on correlated landscapes*, Genetics 205
(2017) 803–825 (Results, the ridge analysis; Appendix F, proof of Theorem 13), which bounds it
below there by $6/8$. -/
theorem one_sub_three_mul_exp_neg_two_mem : 0.59 < 1 - 3 * exp (-2) ∧ 1 - 3 * exp (-2) < 0.6 := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have h2 : exp (-2) = (exp 1)⁻¹ ^ 2 := by
    rw [← exp_neg, ← exp_nat_mul]
    norm_num
  have hpos := exp_pos 1
  rw [h2]
  constructor
  · have : (exp 1)⁻¹ < 0.3679 := by
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    nlinarith [inv_pos.2 hpos]
  · have : 0.3678 < (exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hpos]
      linarith
    nlinarith

/-- **Drift on the ridge landscape, uniform form.** For $N \ge 3$ and $\beta \ge 1/2$, at every
genotype $x$ with a zero

$$\Delta(x) \ge (1 - 3e^{-2})\,p_{\mathrm{fix}}(1)/n,$$

as $2(N-1)\beta \ge 2$, where $\Delta(x) = \mathrm{drift}\,N\,\beta\,\mathrm{ridge}\,x$ and
$p_{\mathrm{fix}}(1) = \mathrm{pFix}\,N\,\beta\,1$.

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, the ridge analysis, and Appendix F,
proof of Theorem 13: $\Delta(x) \ge (p_{\mathrm{fix}}(1)/n)(1 - 3/e^2)$, which the paper bounds
below by $6\,p_{\mathrm{fix}}(1)/(8n)$); derived here from `drift_ridge_ge`. -/
theorem drift_ridge_ge_const {N : ℕ} {β : ℝ} (hN : 3 ≤ N) (hβ : 1 / 2 ≤ β) {x : Fin n → Bool}
    (hx : ∃ j, x j = false) : (1 - 3 * exp (-2)) * pFix N β 1 / n ≤ drift N β ridge x := by
  have hN0 : N ≠ 0 := by omega
  refine le_trans ?_ (drift_ridge_ge hN hβ hx)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp : exp (-(2 * (N - 1) * β)) ≤ exp (-2) := exp_le_exp.2 (by nlinarith)
  have hp := (pFix_pos hN0 β 1).le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hp hn)

/-- **Adaptation time on the ridge landscape.** For $N \ge 3$ and $\beta \ge 1/2$, from every
genotype $x$ the expected hitting time of the all-ones genotype under the weak-mutation chain on
the ridge landscape is at most

$$\frac{n^2}{(1 - 3e^{-2})\,p_{\mathrm{fix}}(1)}, \quad p_{\mathrm{fix}}(1) =
\mathrm{pFix}\,N\,\beta\,1.$$

Source: J. P. Heredia, B. Trubenová, D. Sudholt and T. Paixão, *Selection limits to adaptive walks
on correlated landscapes*, Genetics 205 (2017) 803–825 (Results, the ridge analysis:
$T_{\max} \le O[n^2/p_{\mathrm{fix}}(1)]$; Appendix F, Theorem 13); derived here: the explicit
constant, from `drift_ridge_ge_const` and the additive drift theorem
`Matrix.expectedHittingTime_le_of_drift`. -/
theorem expectedHittingTime_ridge_le {N : ℕ} {β : ℝ} (hN : 3 ≤ N) (hβ : 1 / 2 ≤ β)
    (x : Fin n → Bool) :
    expectedHittingTime (weakMutationMatrix N β ridge) {y | ∀ j, y j = true} x ≤
      ENNReal.ofReal (n ^ 2 / ((1 - 3 * exp (-2)) * pFix N β 1)) := by
  by_cases hx : x ∈ {y : Fin n → Bool | ∀ j, y j = true}
  · rw [expectedHittingTime_of_mem hx]
    exact zero_le
  have hx' : ∃ j, x j = false := by simpa [not_forall] using hx
  obtain ⟨j₀, -⟩ := hx'
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j₀)
  have hN0 : N ≠ 0 := by omega
  have hc3 : 0 < 1 - 3 * exp (-2) := by linarith [one_sub_three_mul_exp_neg_two_mem.1]
  have hp := pFix_pos hN0 β 1
  set c₀ := (1 - 3 * exp (-2)) * pFix N β 1 / n with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  have hP := weakMutationMatrix_mem_rowStochastic hN0 β (ridge (n := n))
  have hdrift : ∀ z ∉ {y : Fin n → Bool | ∀ j, y j = true},
      ∑ y, weakMutationMatrix N β ridge z y * ((n : ℝ) - ridge y) ≤ ((n : ℝ) - ridge z) - c₀ := by
    intro z hz
    have hz' : ∃ j, z j = false := by simpa [not_forall] using hz
    have h7 := drift_ridge_ge_const hN hβ hz'
    have hrow := (mem_rowStochastic_iff_sum.1 hP).2 z
    have hsum : ∑ y, weakMutationMatrix N β ridge z y * ((n : ℝ) - ridge y) =
        n * ∑ y, weakMutationMatrix N β ridge z y -
          ∑ y, weakMutationMatrix N β ridge z y * ridge y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, hrow]
    have hdr : drift N β ridge z = ∑ y, weakMutationMatrix N β ridge z y * ridge y - ridge z := rfl
    linarith
  have hbound := expectedHittingTime_le_of_drift (fun x y => nonneg_of_mem_rowStochastic hP)
    (g := fun y => (n : ℝ) - ridge y) (fun y => sub_nonneg.2 (ridge_le y)) hc₀pos hdrift x
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr0 : 0 ≤ ridge x := by
    rw [ridge_eq_card]
    exact Nat.cast_nonneg _
  calc ((n : ℝ) - ridge x) / c₀ ≤ n / c₀ := div_le_div_of_nonneg_right (by linarith) hc₀pos.le
    _ = n ^ 2 / ((1 - 3 * exp (-2)) * pFix N β 1) := by
        rw [hc₀]
        field_simp

end Domains.Biology.PopulationGenetics.AdaptiveWalkDrift
