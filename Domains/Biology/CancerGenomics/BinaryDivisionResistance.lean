/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Multinomial
public import MathlibExt.Probability.MarkovChainChapmanKolmogorov
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expected resistant subpopulations in a binary-division mutation branching process

A tumour starts from one drug-sensitive cell (type `0`) at generation `0`, and in each generation
every cell divides into two daughters. A type-`0` cell produces, with probability `α_(0,q)`,
exactly one daughter of resistant type `q ∈ {1, …, m}` and one type-`0` daughter, and with
probability `α_(0,0) = 1 - ∑_{q ≥ 1} α_(0,q)` two type-`0` daughters. Resistant cells never
revert and divide into two daughters of their own type. Here the vector `π(t) ∈ ℕ^{m+1}` of type
counts at generation `t` is modelled as a Markov chain on `ℕ^{m+1}`, started from `π(0) = e₀`,
whose one-generation transition law is, as in the source,

`π(t + 1) ∼ Mult(π₀(t), α_(0)) + 2 π(t) - e₀ ∘ π(t)`,

where `α_(0) = (α_(0,0), …, α_(0,m))`, the multinomial vector counts how many of the `π₀(t)`
type-`0` cells take each outcome, `e₀` is the first standard basis vector and `∘` is the
coordinatewise product (`transitionKernel`).

Let `α_(0)` be a probability vector (`α_(0,q) ≥ 0` and `∑_q α_(0,q) = 1`) and let `π` be a
process on a probability space that is a Markov chain with this kernel, with respect to some
filtration, and satisfies `π(0) = e₀` almost surely. Then, for every `t ∈ ℕ`, the coordinates of
`π(t)` are integrable,

`E π₀(t) = (1 + α_(0,0))^t` and `E π_q(t + 1) = ∑_{k=0}^{t} 2^k α_(0,q) (1 + α_(0,0))^{t-k}`
for `q ≥ 1` (`expected_counts`).

## Main definitions and results

* `transitionKernel α hα₀ hα₁`: the one-generation transition kernel on `Fin (m + 1) → ℕ`, built
  from the multinomial law `ProbabilityTheory.multinomial`.
* `expected_counts`: for every Markov chain with this kernel that starts from one type-`0` cell
  almost surely, the coordinates of `π(t)` are integrable and their expectations are as above.

## Supporting results

* `transitionKernel_apply_update`, `lintegral_transitionKernel`: the one-generation masses and
  means of the kernel.
* `lintegral_pow_apply_zero`, `lintegral_pow_succ_apply_of_ne`: the two expectation formulas for
  the `t`-step laws from `e₀`.
* `lintegral_pow_succ`, `integral_succ`: the linear recursion behind `expected_counts`,
  `E π₀(t + 1) = (1 + α_(0,0)) E π₀(t)` and `E π_q(t + 1) = 2 E π_q(t) + α_(0,q) E π₀(t)` for
  `q ≥ 1`, first for the `t`-step laws `(transitionKernel α hα₀ hα₁ ^ t) x` from any start `x`,
  then for the chain.
* `integral_resistant_eq`, `tendsto_integral_resistant_div_two_pow`: for such a chain with
  `α_(0,0) < 1`, `E π_q(t) = α_(0,q) (2^t - (1 + α_(0,0))^t) / (1 - α_(0,0))` for `q ≥ 1` and
  every `t ∈ ℕ`, so `E π_q(t) / 2^t → α_(0,q) / (1 - α_(0,0))` as `t → ∞`.

## Implementation notes

The chain is any process `π` that satisfies `IsMarkovChain` with `transitionKernel α hα₀ hα₁`,
for some filtration, under a probability measure, with `π 0 = e₀` almost surely. The canonical
chain on path space started at `e₀`
(`MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure`) is one, by
`MathlibExt.Probability.MarkovChainConstruction.isMarkovChain_markovChainMeasure` and
`MathlibExt.Probability.MarkovChainConstruction.ae_eval_zero_markovChainMeasure_dirac`. By the
Chapman–Kolmogorov equation `IsMarkovChain.map_eq_bind_pow`, the law of `π t` is the `t`-step
law `(transitionKernel α hα₀ hα₁ ^ t) e₀`, and the expectations follow from the multinomial mean
`ProbabilityTheory.sum_mul_multinomialReal`. The multinomial law `Mult(n, α)` is the law of the
outcome counts of `n` independent draws with outcome probabilities `α`
(`MathlibExt.Probability.Statistics.ExactTests.hasLaw_counts_multinomial`), which is how the
independent choices of the type-`0` cells give the multinomial term of the update.

## References

* T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, "Combination Chemotherapy
  Optimization with Discrete Dosing", INFORMS Journal on Computing 36 (2024), 434–455; the
  arXiv version arXiv:2111.02000 (2021), e-companion, Appendix C, "Estimating Initial Tumor
  Population via a Branching Process", Proposition 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.BinaryDivisionResistance

variable {m : ℕ}

/-- **Binary-division mutation branching process: one-generation transition kernel.** Fix
`m ∈ ℕ` resistant types and a probability vector `α = (α_(0,0), …, α_(0,m))` on the cell types
`Fin (m + 1)` (`0 ≤ α q` and `∑ q, α q = 1`). The kernel sends a vector of type counts
`x : Fin (m + 1) → ℕ` (`x 0` type-`0` cells and `x q` cells of resistant type `q ≥ 1`) to the
law of `n + 2 x - e₀ ∘ x`, where `n` has the multinomial law `Mult(x 0, α)`
(`ProbabilityTheory.multinomial`), `e₀ = Pi.single 0 1` is the first standard basis vector,
`e₀ ∘ x` is the coordinatewise product of `e₀` and `x`, and the sum and the difference are
coordinatewise in `ℕ` (truncated subtraction).

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, "Combination Chemotherapy
Optimization with Discrete Dosing", arXiv:2111.02000 (2021), e-companion, Appendix C: the update
`π(t + 1) ∼ MD(π₀(t), α_(0)) + 2 π(t) - e₀ ∘ π(t)` for the cell-type counts `π(t)`, stated before
Proposition 1. -/
noncomputable def transitionKernel (α : Fin (m + 1) → ℝ) (hα₀ : ∀ q, 0 ≤ α q)
    (hα₁ : ∑ q, α q = 1) : Kernel (Fin (m + 1) → ℕ) (Fin (m + 1) → ℕ) :=
  Kernel.ofFunOfCountable fun x =>
    ((ProbabilityTheory.multinomial (x 0) α hα₀ hα₁).map
      fun n => n + 2 • x - Pi.single 0 1 * x).toMeasure

section Kernel

variable {α : Fin (m + 1) → ℝ} {hα₀ : ∀ q, 0 ≤ α q} {hα₁ : ∑ q, α q = 1}

-- Each `transitionKernel α hα₀ hα₁ x` is the measure of a probability mass function.
instance : IsMarkovKernel (transitionKernel α hα₀ hα₁) :=
  ⟨fun _ => by
    change IsProbabilityMeasure (PMF.toMeasure _)
    infer_instance⟩

-- The type-`0` coordinate of the update `n + 2 x - e₀ ∘ x`.
private lemma update_apply_zero (x n : Fin (m + 1) → ℕ) :
    (n + 2 • x - Pi.single 0 1 * x : Fin (m + 1) → ℕ) 0 = n 0 + x 0 := by
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_eq_same,
    smul_eq_mul, one_mul]
  omega

-- A resistant coordinate of the update `n + 2 x - e₀ ∘ x`.
private lemma update_apply_of_ne (x n : Fin (m + 1) → ℕ) {q : Fin (m + 1)} (hq : q ≠ 0) :
    (n + 2 • x - Pi.single 0 1 * x : Fin (m + 1) → ℕ) q = n q + 2 * x q := by
  simp [hq]

-- The mean of a coordinate under the multinomial law, as a lower Lebesgue integral.
private lemma lintegral_multinomial (N : ℕ) (q : Fin (m + 1)) :
    ∫⁻ n, (n q : ℝ≥0∞) ∂(ProbabilityTheory.multinomial N α hα₀ hα₁).toMeasure =
      ENNReal.ofReal (N * α q) := by
  rw [lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := piAntidiag univ N) fun n hn => by
    rw [multinomial_apply, multinomialReal_of_notMem hn, ENNReal.ofReal_zero, mul_zero]]
  rw [← sum_mul_multinomialReal hα₁ hα₀ q, ENNReal.ofReal_sum_of_nonneg fun n _ =>
    mul_nonneg (Nat.cast_nonneg _) (multinomialReal_nonneg hα₀ n)]
  refine sum_congr rfl fun n _ => ?_
  rw [multinomial_apply, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

-- The one-generation law from `x` gives `n + 2 x - e₀ ∘ x` the multinomial mass of `n`.
theorem transitionKernel_apply_update (x n : Fin (m + 1) → ℕ) :
    transitionKernel α hα₀ hα₁ x {n + 2 • x - Pi.single 0 1 * x} =
      ProbabilityTheory.multinomial (x 0) α hα₀ hα₁ n := by
  have hg : Function.Injective fun n : Fin (m + 1) → ℕ => n + 2 • x - Pi.single 0 1 * x := by
    intro n n' h
    funext i
    have hi := congrFun h i
    have hle : (Pi.single 0 1 : Fin (m + 1) → ℕ) i * x i ≤ 2 * x i := by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [Pi.single_eq_same, one_mul]
        omega
      · simp [hi0]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hi
    omega
  change ((ProbabilityTheory.multinomial (x 0) α hα₀ hα₁).map
    fun n => n + 2 • x - Pi.single 0 1 * x).toMeasure _ = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
    tsum_eq_single n]
  · exact ite_eq_left rfl
  · exact fun n' hn' => ite_eq_right fun h => hn' (hg h.symm)

-- The one-generation mean: from `x`, the expected count of type `q` is `α_(0,q) x₀ + x₀` for
-- `q = 0` and `α_(0,q) x₀ + 2 x_q` for `q ≥ 1`.
theorem lintegral_transitionKernel (x : Fin (m + 1) → ℕ) (q : Fin (m + 1)) :
    ∫⁻ y, (y q : ℝ≥0∞) ∂(transitionKernel α hα₀ hα₁ x) =
      ENNReal.ofReal (α q) * x 0 + if q = 0 then (x 0 : ℝ≥0∞) else 2 * x q := by
  have hg : Measurable fun n : Fin (m + 1) → ℕ => n + 2 • x - Pi.single 0 1 * x :=
    measurable_of_countable _
  change ∫⁻ y, (y q : ℝ≥0∞) ∂((ProbabilityTheory.multinomial (x 0) α hα₀ hα₁).map
    fun n => n + 2 • x - Pi.single 0 1 * x).toMeasure = _
  rw [← PMF.toMeasure_map _ _ hg, lintegral_map (measurable_of_countable _) hg]
  have hN := lintegral_multinomial (α := α) (hα₀ := hα₀) (hα₁ := hα₁) (x 0) q
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm] at hN
  split_ifs with hq
  · subst hq
    simp_rw [update_apply_zero, Nat.cast_add]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hN]
  · simp_rw [update_apply_of_ne _ _ hq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hN]

-- The expectation recursion for the `t`-step laws from any start `x`:
-- `E π_q(t + 1) = α_(0,q) E π₀(t) + E π₀(t)` for `q = 0` and `α_(0,q) E π₀(t) + 2 E π_q(t)`
-- for `q ≥ 1`.
theorem lintegral_pow_succ (x : Fin (m + 1) → ℕ) (t : ℕ) (q : Fin (m + 1)) :
    ∫⁻ y, (y q : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ (t + 1)) x) =
      ENNReal.ofReal (α q) * ∫⁻ y, (y 0 : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ t) x) +
        if q = 0 then ∫⁻ y, (y 0 : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ t) x)
        else 2 * ∫⁻ y, (y q : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ t) x) := by
  have hstep : (transitionKernel α hα₀ hα₁ ^ (t + 1)) x =
      ((transitionKernel α hα₀ hα₁ ^ t) x).bind (transitionKernel α hα₀ hα₁) := by
    rw [pow_succ']
    exact Kernel.comp_apply _ _ _
  rw [hstep, Measure.lintegral_bind (Kernel.measurable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  simp_rw [lintegral_transitionKernel]
  rw [lintegral_add_left ((measurable_of_countable _).const_mul _),
    lintegral_const_mul _ (measurable_of_countable _)]
  split_ifs
  · rfl
  · rw [lintegral_const_mul _ (measurable_of_countable _)]

-- The `0`-step law is the point mass at the start.
private lemma pow_zero_apply (x : Fin (m + 1) → ℕ) :
    (transitionKernel α hα₀ hα₁ ^ 0) x = Measure.dirac x := by
  rw [pow_zero]
  exact Kernel.id_apply x

-- The expected type-`0` count after `t` generations from one type-`0` cell is
-- `(1 + α_(0,0))^t`.
theorem lintegral_pow_apply_zero (t : ℕ) :
    ∫⁻ y, (y 0 : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ t) (Pi.single 0 1)) =
      ENNReal.ofReal ((1 + α 0) ^ t) := by
  have h1 : 0 ≤ 1 + α 0 := by linarith [hα₀ 0]
  induction t with
  | zero =>
    rw [pow_zero_apply, lintegral_dirac]
    simp
  | succ t ih =>
    rw [lintegral_pow_succ, ite_eq_left rfl, ih, ← ENNReal.ofReal_mul (hα₀ 0),
      ← ENNReal.ofReal_add (mul_nonneg (hα₀ 0) (pow_nonneg h1 _)) (pow_nonneg h1 _)]
    congr 1
    ring

-- The expected count of resistant type `q ≥ 1` after `t + 1` generations from one type-`0`
-- cell is `∑_{k=0}^{t} 2^k α_(0,q) (1 + α_(0,0))^{t-k}`.
theorem lintegral_pow_succ_apply_of_ne (t : ℕ) {q : Fin (m + 1)} (hq : q ≠ 0) :
    ∫⁻ y, (y q : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ (t + 1)) (Pi.single 0 1)) =
      ENNReal.ofReal (∑ k ∈ range (t + 1), 2 ^ k * α q * (1 + α 0) ^ (t - k)) := by
  have h1 : 0 ≤ 1 + α 0 := by linarith [hα₀ 0]
  induction t with
  | zero =>
    rw [lintegral_pow_succ, ite_eq_right hq, pow_zero_apply, lintegral_dirac, lintegral_dirac]
    simp [hq]
  | succ t ih =>
    have hS : 0 ≤ ∑ k ∈ range (t + 1), 2 ^ k * α q * (1 + α 0) ^ (t - k) :=
      sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (hα₀ q))
        (pow_nonneg h1 _)
    rw [lintegral_pow_succ, ite_eq_right hq, ih, lintegral_pow_apply_zero,
      ← ENNReal.ofReal_mul (hα₀ q), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg (hα₀ q) (pow_nonneg h1 _)) (mul_nonneg zero_le_two hS)]
    congr 1
    rw [sum_range_succ' _ (t + 1), mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    · simp

-- Every coordinate has a finite mean under the `t`-step law from one type-`0` cell.
private lemma lintegral_pow_ne_top (t : ℕ) (q : Fin (m + 1)) :
    ∫⁻ y, (y q : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ t) (Pi.single 0 1)) ≠ ∞ := by
  by_cases hq : q = 0
  · subst hq
    rw [lintegral_pow_apply_zero]
    exact ENNReal.ofReal_ne_top
  · cases t with
    | zero =>
      rw [pow_zero_apply, lintegral_dirac]
      simp [hq]
    | succ t =>
      rw [lintegral_pow_succ_apply_of_ne t hq]
      exact ENNReal.ofReal_ne_top

end Kernel

section Chain

variable {α : Fin (m + 1) → ℝ} {hα₀ : ∀ q, 0 ≤ α q} {hα₁ : ∑ q, α q = 1}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {π : ℕ → Ω → Fin (m + 1) → ℕ}

-- The law of `π t` is the `t`-step law from one type-`0` cell.
private lemma map_eq_pow_apply (hπ : IsMarkovChain π ℱ (transitionKernel α hα₀ hα₁) P)
    (hπ₀ : ∀ᵐ ω ∂P, π 0 ω = Pi.single 0 1) (t : ℕ) :
    P.map (π t) = (transitionKernel α hα₀ hα₁ ^ t) (Pi.single 0 1) := by
  have h := hπ.map_eq_bind_pow 0 t
  rw [zero_add] at h
  rw [h, Measure.map_congr hπ₀, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_bind (Kernel.measurable _)]

-- The expectation of a coordinate of `π t` is that of the `t`-step law, read in `ℝ`.
private lemma integral_eq_toReal_lintegral
    (hπ : IsMarkovChain π ℱ (transitionKernel α hα₀ hα₁) P)
    (hπ₀ : ∀ᵐ ω ∂P, π 0 ω = Pi.single 0 1) (t : ℕ) (q : Fin (m + 1)) :
    ∫ ω, (π t ω q : ℝ) ∂P =
      (∫⁻ y, (y q : ℝ≥0∞) ∂((transitionKernel α hα₀ hα₁ ^ t) (Pi.single 0 1))).toReal := by
  have h := integral_map (μ := P) (hπ.adapted.measurable (i := t)).aemeasurable
    (f := fun y : Fin (m + 1) → ℕ => (y q : ℝ)) (measurable_of_countable _).aestronglyMeasurable
  rw [← h, map_eq_pow_apply hπ hπ₀, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => Nat.cast_nonneg _)
    (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]

-- The linear recursion of the expected counts along the chain:
-- `E π_q(t + 1) = α_(0,q) E π₀(t) + E π₀(t)` for `q = 0` and `α_(0,q) E π₀(t) + 2 E π_q(t)` for
-- `q ≥ 1`.
theorem integral_succ (hπ : IsMarkovChain π ℱ (transitionKernel α hα₀ hα₁) P)
    (hπ₀ : ∀ᵐ ω ∂P, π 0 ω = Pi.single 0 1) (t : ℕ) (q : Fin (m + 1)) :
    ∫ ω, (π (t + 1) ω q : ℝ) ∂P = α q * ∫ ω, (π t ω 0 : ℝ) ∂P +
      if q = 0 then ∫ ω, (π t ω 0 : ℝ) ∂P else 2 * ∫ ω, (π t ω q : ℝ) ∂P := by
  simp_rw [integral_eq_toReal_lintegral hπ hπ₀, lintegral_pow_succ]
  have h0 := lintegral_pow_ne_top (hα₀ := hα₀) (hα₁ := hα₁) t 0
  have hq := lintegral_pow_ne_top (hα₀ := hα₀) (hα₁ := hα₁) t q
  split_ifs
  · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0) h0,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα₀ q)]
  · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hq), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hα₀ q), ENNReal.toReal_ofNat]

/-- **Expected resistant subpopulations in a binary-division mutation branching process.** Fix
`m ∈ ℕ` resistant types and a probability vector `α = (α_(0,0), …, α_(0,m))` on the cell types
`Fin (m + 1)` (`0 ≤ α q` and `∑ q, α q = 1`, so `α_(0,0) = 1 - ∑_{q ≥ 1} α_(0,q)`). Let
`π = (π(t))_{t ∈ ℕ}` be a process of type-count vectors `π(t) : Fin (m + 1) → ℕ` on a probability
space `(Ω, P)` that is a Markov chain with the one-generation transition kernel
`κ : π(t + 1) ∼ Mult(π₀(t), α) + 2 π(t) - e₀ ∘ π(t)` (`transitionKernel`) with respect to some
filtration `(ℱ_t)` (`IsMarkovChain`: `π` is adapted and `P(π(t + 1) ∈ B | ℱ_t) = κ(π(t), B)`
almost surely for every `t` and every measurable set `B`), and that starts from one type-`0`
cell: `π(0) = e₀` almost surely. Then for every `t ∈ ℕ`, every coordinate `π_q(t)` is integrable,

`E π₀(t) = (1 + α_(0,0))^t`, and
`E π_q(t + 1) = ∑_{k=0}^{t} 2^k α_(0,q) (1 + α_(0,0))^{t-k}` for every `q ≥ 1`.

Source: T. Ajayi, S. Hosseinian, A. J. Schaefer and C. D. Fuller, "Combination Chemotherapy
Optimization with Discrete Dosing", arXiv:2111.02000 (2021), e-companion, Appendix C: the model
(one non-resistant cell at generation zero; every cell has two daughters; with probability
`α_(0,q)` exactly one daughter of a non-resistant cell has resistant type `q`, and resistant cells
have two daughters of their own type; stated there for its resistant types `q ∈ {1, 2, 3}`), the
one-generation law `π(t + 1) ∼ MD(π₀(t), α_(0)) + 2 π(t) - e₀ ∘ π(t)` stated before
Proposition 1, and Proposition 1 (the two expectation formulas, for `t ∈ ℤ₊`); the law and the
proposition are stated there for its set `Q` of cell types. Reading the model as a Markov chain in
the sense of `IsMarkovChain`, for some filtration, and the integrability of the coordinates are
original to this formalization. -/
theorem expected_counts (hα₀ : ∀ q, 0 ≤ α q) (hα₁ : ∑ q, α q = 1)
    (hπ : IsMarkovChain π ℱ (transitionKernel α hα₀ hα₁) P)
    (hπ₀ : ∀ᵐ ω ∂P, π 0 ω = Pi.single 0 1) (t : ℕ) :
    (∀ q, Integrable (fun ω ↦ (π t ω q : ℝ)) P) ∧
      ∫ ω, (π t ω 0 : ℝ) ∂P = (1 + α 0) ^ t ∧
      ∀ q ≠ 0, ∫ ω, (π (t + 1) ω q : ℝ) ∂P =
        ∑ k ∈ range (t + 1), 2 ^ k * α q * (1 + α 0) ^ (t - k) := by
  have h1 : 0 ≤ 1 + α 0 := by linarith [hα₀ 0]
  refine ⟨fun q => ?_, ?_, fun q hq => ?_⟩
  · have h := integrable_toReal_of_lintegral_ne_top
      (measurable_of_countable fun y : Fin (m + 1) → ℕ => (y q : ℝ≥0∞)).aemeasurable
      (lintegral_pow_ne_top (hα₀ := hα₀) (hα₁ := hα₁) t q)
    rw [← map_eq_pow_apply hπ hπ₀, integrable_map_measure
      (measurable_of_countable _).aestronglyMeasurable
      (hπ.adapted.measurable (i := t)).aemeasurable] at h
    simpa [Function.comp_def, ENNReal.toReal_natCast] using h
  · rw [integral_eq_toReal_lintegral hπ hπ₀, lintegral_pow_apply_zero,
      ENNReal.toReal_ofReal (pow_nonneg h1 _)]
  · rw [integral_eq_toReal_lintegral hπ hπ₀, lintegral_pow_succ_apply_of_ne t hq,
      ENNReal.toReal_ofReal (sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (hα₀ q)) (pow_nonneg h1 _))]

-- When `α_(0,0) < 1`, the expected count of resistant type `q ≥ 1` after `t` generations is
-- `α_(0,q) (2^t - (1 + α_(0,0))^t) / (1 - α_(0,0))`.
theorem integral_resistant_eq (hπ : IsMarkovChain π ℱ (transitionKernel α hα₀ hα₁) P)
    (hπ₀ : ∀ᵐ ω ∂P, π 0 ω = Pi.single 0 1) (hα : α 0 < 1) {q : Fin (m + 1)} (hq : q ≠ 0)
    (t : ℕ) : ∫ ω, (π t ω q : ℝ) ∂P = α q * (2 ^ t - (1 + α 0) ^ t) / (1 - α 0) := by
  have hne : (1 : ℝ) - α 0 ≠ 0 := by linarith
  cases t with
  | zero =>
    rw [integral_eq_toReal_lintegral hπ hπ₀, pow_zero_apply, lintegral_dirac]
    simp [hq]
  | succ t =>
    rw [(expected_counts hα₀ hα₁ hπ hπ₀ t).2.2 q hq, eq_div_iff hne]
    have hg := geom_sum₂_mul (2 : ℝ) (1 + α 0) (t + 1)
    simp only [Nat.add_sub_cancel] at hg
    rw [show (2 : ℝ) - (1 + α 0) = 1 - α 0 by ring] at hg
    rw [← hg, sum_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun k _ => by ring

-- When `α_(0,0) < 1`, the expected count of resistant type `q ≥ 1` grows like `2^t`:
-- `E π_q(t) / 2^t → α_(0,q) / (1 - α_(0,0))`.
theorem tendsto_integral_resistant_div_two_pow
    (hπ : IsMarkovChain π ℱ (transitionKernel α hα₀ hα₁) P)
    (hπ₀ : ∀ᵐ ω ∂P, π 0 ω = Pi.single 0 1) (hα : α 0 < 1) {q : Fin (m + 1)} (hq : q ≠ 0) :
    Tendsto (fun t => (∫ ω, (π t ω q : ℝ) ∂P) / 2 ^ t) atTop (𝓝 (α q / (1 - α 0))) := by
  have hne : (1 : ℝ) - α 0 ≠ 0 := by linarith
  have hr : Tendsto (fun t : ℕ => ((1 + α 0) / 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hα₀ 0]) (by linarith)
  have h := (hr.const_sub 1).const_mul (α q / (1 - α 0))
  rw [sub_zero, mul_one] at h
  refine h.congr fun t => ?_
  rw [integral_resistant_eq hπ hπ₀ hα hq, div_pow]
  field_simp

end Chain

end Domains.Biology.CancerGenomics.BinaryDivisionResistance
