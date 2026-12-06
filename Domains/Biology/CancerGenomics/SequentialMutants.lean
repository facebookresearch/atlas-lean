/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CDF

/-!
# Mittag-Leffler limits of sequential mutant populations

Nicholson, Cheek and Antal study cells of types `1, 2, 3, …` on a linear mutational path (their
Model, Eq. (1)): a type-`n` cell divides into two type-`n` cells at rate `α n`, dies at rate
`β n`, and produces one type-`n` and one type-`(n + 1)` cell at rate `ν n`. The process starts
from one type-`1` cell, whose population is supercritical (`β 1 < α 1`), and the results are
conditional on the survival of the type-`1` population. With the net rates `λ_n = α_n - β_n`
(`netRate`), the running-maximum fitness `δ_n = max_{1 ≤ i ≤ n} λ_i` (`runMax`) and the number
`r_n` of types `i ≤ n` with `λ_i = δ_n` (`maxCount`), the number `Z_n(t)` of type-`n` cells is
close to `V_n t^{r_n - 1} e^{δ_n t}` for a random amplitude `V_n` at large times (Results,
Eq. (1)).

This file builds the model and its parameters.

* `cellCount`: `Z_n(t)` in the process with tracked types `1, …, N`, built by the
  jump-chain/holding-time construction from one type-`1` cell and the steps of law
  `exactMeasure`. A mutation of a type-`N` cell leaves the tracked state unchanged.
  `survivalSet` is the event that the type-`1` population is positive at every time `t ≥ 0`.
* `seededClones`: the model of the source's Lemma 1, independent linear birth–death clones
  founded at the points of a Poisson process of intensity `f`, the points obtained by a time
  change of unit exponential gaps; `seedInputMeasure` is the law of its randomness.
* `approxCount`, `approxAmplitude`: the approximate model of the source (Methods, Eqs. (9) and
  (10)), in which type-`(n + 1)` clones are founded at rate `ν_n V*_n t^{r_n - 1} e^{δ_n t}`
  (`seedRate`), with law `approxMeasure`.
* `scale`: the scale parameters `ω_n` of the Results, Eq. (2), with the constant `c_n`
  (`jumpScale`); `kappa`, `mutationScale` and `cumulativeScale` are `κ_n`, `f_n(ν_n)` and
  `F_n(ν)` of the Methods, Eqs. (16), (13) and (14); `laplaceStep` is the map `h_n` of
  Corollary 2, written with the Lerch transcendent `lerchPhi`.
* `IsMittagLeffler`: the Mittag-Leffler law with tail parameter `a` and scale `ω`, given by its
  Laplace transform `(1 + (ω θ)^a)⁻¹` (`mittagLefflerLaplace`), and `HasOrderedSmallLimit`, the
  ordered limit `ν_1 → 0, …, ν_n → 0` of the Methods, Proposition 3.

## Main results

* `maxCount_succ_of_lt`, `maxCount_succ_of_eq`, `maxCount_succ_of_gt`: the recursion of `r_n`.
* `jumpScale_eq_kappa`: `c_n = κ_n` when `δ_n < λ_{n+1}` (Methods, after Eq. (16)).
* `scale_succ_eq`: `ω_{n+1} = (α_1/λ_1)^{δ_{n+1}/δ_1} F_n(ν)⁻¹ ∏_{i ≤ n} κ_i^{δ_{n+1}/δ_i}`
  (Methods, Eq. (18) and Lemma 5).
* `mittagLefflerLaplace_cumulativeScale_mul_scale`: the limit in Proposition 3 is the
  Mittag-Leffler Laplace transform with tail parameter `δ_1 / δ_{n+1}` and scale
  `F_n(ν) ω_{n+1}` (Methods, Theorem 1).
* `isMittagLeffler_expMeasure`, `IsMittagLeffler.map_const_mul`,
  `IsMittagLeffler.not_integrable`: the exponential law of mean `ω` is the Mittag-Leffler law
  with tail parameter `1` and scale `ω`; scaling; a Mittag-Leffler law with tail parameter in
  `(0, 1)` has infinite mean.
* `hasLaw_expMeasure_of_fittest`: when type `1` is the fittest of types `1, …, n`, amplitudes
  linked as in the Results, Eq. (3), with `V_1` exponential of mean `α_1 / λ_1`, are
  exponential with means `ω_1, …, ω_n`.

The almost sure limits of Proposition 1, Lemmas 1 and 2, Corollary 1 and Proposition 2, the
Laplace recursion of Corollary 2 and the small-mutation limit of Proposition 3 are stated in
`WantedExt.Biology.CancerGenomics.SequentialMutantsWanted`.

## References

* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (Eq. (1)); Results,
  Eqs. (1)–(3); Methods, Propositions 1–3, Lemmas 1, 2 and 5, Corollaries 1 and 2, Theorem 1 and
  Eqs. (9)–(18). <https://doi.org/10.1371/journal.pcbi.1011289>, PMCID PMC10359018.
* NIST Digital Library of Mathematical Functions, Eq. 25.14.5 (integral representation of the
  Lerch transcendent). <https://dlmf.nist.gov/25.14.E5>
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

open scoped NNReal

namespace Domains.Biology.CancerGenomics.SequentialMutants

@[expose] public section

noncomputable section

/-! ### Rates, running maximum and its multiplicity -/

/-- **Rates of the sequential-mutation model.** Three sequences of nonnegative rates indexed by
the type `n ≥ 1`: a type-`n` cell divides into two type-`n` cells at rate `α n`, dies at rate
`β n`, and produces one type-`n` and one type-`(n + 1)` cell at rate `ν n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1). -/
structure Rates where
  α : ℕ → ℝ≥0
  β : ℕ → ℝ≥0
  ν : ℕ → ℝ≥0

/-- **Net growth rate.** `λ_n = α_n - β_n`, as a real number.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (`λ_n = α_n − β_n`). -/
def netRate (p : Rates) (n : ℕ) : ℝ := (p.α n : ℝ) - p.β n

/-- **Running-maximum fitness.** `δ_0 = λ_1` (convention) and `δ_{n+1} = max δ_n λ_{n+1}`, which
is `max_{1 ≤ i ≤ n} λ_i` for `n ≥ 1` (`runMax_eq_sup'`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model
(`δ_n = max_{i=1,…,n} λ_i`). -/
def runMax (p : Rates) : ℕ → ℝ
  | 0 => netRate p 1
  | n + 1 => max (runMax p n) (netRate p (n + 1))

/-- **Multiplicity of the running maximum.** `r_n = #{i : 1 ≤ i ≤ n, λ_i = δ_n}` (so `r_0 = 0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model
(`r_n = #{i = 1, …, n : λ_i = δ_n}`). -/
def maxCount (p : Rates) (n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun i => netRate p i = runMax p n).card

theorem runMax_succ (p : Rates) (n : ℕ) :
    runMax p (n + 1) = max (runMax p n) (netRate p (n + 1)) := rfl

theorem runMax_one (p : Rates) : runMax p 1 = netRate p 1 := by
  simp [runMax]

theorem netRate_one_le_runMax (p : Rates) : ∀ n, netRate p 1 ≤ runMax p n
  | 0 => le_rfl
  | n + 1 => (netRate_one_le_runMax p n).trans (le_max_left _ _)

theorem netRate_one_pos (p : Rates) (h1 : p.β 1 < p.α 1) : 0 < netRate p 1 := by
  unfold netRate
  have : (p.β 1 : ℝ) < p.α 1 := by exact_mod_cast h1
  linarith

theorem alpha_pos_of_netRate_pos (p : Rates) {n : ℕ} (h : 0 < netRate p n) :
    (0 : ℝ) < p.α n := by
  have := NNReal.coe_nonneg (p.β n)
  unfold netRate at h
  linarith

theorem runMax_pos (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ) : 0 < runMax p n :=
  (netRate_one_pos p h1).trans_le (netRate_one_le_runMax p n)

theorem netRate_le_runMax (p : Rates) {i : ℕ} (hi : 1 ≤ i) :
    ∀ n, i ≤ n → netRate p i ≤ runMax p n
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · exact (netRate_le_runMax p hi n (by omega)).trans (le_max_left _ _)
    · obtain rfl : i = n + 1 := by omega
      exact le_max_right _ _

theorem exists_netRate_eq_runMax (p : Rates) :
    ∀ n, 1 ≤ n → ∃ i ∈ Icc 1 n, netRate p i = runMax p n
  | 0, h => absurd h (by omega)
  | n + 1, _ => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp, by simp [runMax]⟩
    · obtain ⟨i, hi, hi'⟩ := exists_netRate_eq_runMax p n hn
      rcases le_total (runMax p n) (netRate p (n + 1)) with h | h
      · exact ⟨n + 1, by simp, by rw [runMax_succ, max_eq_right h]⟩
      · refine ⟨i, ?_, by rw [runMax_succ, max_eq_left h, hi']⟩
        simp only [mem_Icc] at hi ⊢
        omega

/-- **Running maximum as a supremum.** For `n ≥ 1`, `δ_n = max_{1 ≤ i ≤ n} λ_i`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model
(`δ_n = max_{i=1,…,n} λ_i`). -/
theorem runMax_eq_sup' (p : Rates) {n : ℕ} (hn : 1 ≤ n) :
    runMax p n = (Icc 1 n).sup' (nonempty_Icc.2 hn) (netRate p) := by
  apply le_antisymm
  · obtain ⟨i, hi, h⟩ := exists_netRate_eq_runMax p n hn
    rw [← h]
    exact le_sup' _ hi
  · exact sup'_le _ _ fun i hi => netRate_le_runMax p (mem_Icc.1 hi).1 n (mem_Icc.1 hi).2

theorem maxCount_pos (p : Rates) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxCount p n := by
  obtain ⟨i, hi, h⟩ := exists_netRate_eq_runMax p n hn
  exact card_pos.2 ⟨i, mem_filter.2 ⟨hi, h⟩⟩

/-- **Multiplicity when type `n + 1` is less fit than the running maximum.** If
`λ_{n+1} < δ_n`, then `r_{n+1} = r_n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (definitions of `δ_n`
and `r_n`). -/
theorem maxCount_succ_of_lt (p : Rates) {n : ℕ} (h : netRate p (n + 1) < runMax p n) :
    maxCount p (n + 1) = maxCount p n := by
  have hδ : runMax p (n + 1) = runMax p n := max_eq_left h.le
  unfold maxCount
  rw [hδ]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    by_contra h4
    obtain rfl : i = n + 1 := by omega
    exact h.ne h3
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

/-- **Multiplicity when type `n + 1` equals the running maximum.** If `λ_{n+1} = δ_n`, then
`r_{n+1} = r_n + 1`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (definitions of `δ_n`
and `r_n`). -/
theorem maxCount_succ_of_eq (p : Rates) {n : ℕ} (h : netRate p (n + 1) = runMax p n) :
    maxCount p (n + 1) = maxCount p n + 1 := by
  have hδ : runMax p (n + 1) = runMax p n := max_eq_left h.le
  unfold maxCount
  rw [hδ]
  have hs : (Icc 1 (n + 1)).filter (fun i => netRate p i = runMax p n) =
      insert (n + 1) ((Icc 1 n).filter fun i => netRate p i = runMax p n) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hi : i = n + 1
      · exact Or.inl hi
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, le_rfl⟩, h⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hs, card_insert_of_notMem]
  simp

/-- **Multiplicity when type `n + 1` raises the running maximum.** If `δ_n < λ_{n+1}`, then
`r_{n+1} = 1`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (definitions of `δ_n`
and `r_n`). -/
theorem maxCount_succ_of_gt (p : Rates) {n : ℕ} (h : runMax p n < netRate p (n + 1)) :
    maxCount p (n + 1) = 1 := by
  have hδ : runMax p (n + 1) = netRate p (n + 1) := max_eq_right h.le
  unfold maxCount
  rw [hδ, card_eq_one]
  refine ⟨n + 1, ?_⟩
  ext i
  simp only [mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra hi
    have := netRate_le_runMax p h1 n (by omega)
    linarith
  · rintro rfl
    exact ⟨⟨by omega, le_rfl⟩, rfl⟩

theorem runMax_eq_netRate_one (p : Rates) {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → netRate p i ≤ netRate p 1) : runMax p n = netRate p 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runMax_succ, ih fun i hi hin => h i hi (by omega),
      max_eq_left (h (n + 1) (by omega) le_rfl)]

/-! ### Scale parameters -/

/-- **Step constant `κ_n`.** With `λ = λ_{n+1}`, `δ = δ_n`, `r = r_n`, `φ = λ / α_{n+1}` and
`γ = δ / λ`: `κ_n = (δ - λ)⁻¹` if `λ < δ`, `κ_n = r⁻¹` if `λ = δ`, and
`κ_n = φ^{1-γ} / (λ^r γ^{r-1}) · π / sin(γπ)` if `δ < λ`, with the real power `φ^{1-γ}` and
natural powers `λ^r`, `γ^{r-1}` (`r - 1` truncated at `0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Eq. (16). -/
def kappa (p : Rates) (n : ℕ) : ℝ :=
  if netRate p (n + 1) < runMax p n then (runMax p n - netRate p (n + 1))⁻¹
  else if netRate p (n + 1) = runMax p n then ((maxCount p n : ℝ))⁻¹
  else (netRate p (n + 1) / p.α (n + 1)) ^ (1 - runMax p n / netRate p (n + 1)) /
      (netRate p (n + 1) ^ maxCount p n * (runMax p n / netRate p (n + 1)) ^ (maxCount p n - 1)) *
      (π / sin (runMax p n / netRate p (n + 1) * π))

/-- **Jump constant `c_n`.** With `λ = λ_{n+1}`, `δ = δ_n` and `r = r_n`,
`c_n = π (α_{n+1}/λ)^{δ/λ} / (α_{n+1} δ^{r-1} sin(πδ/λ))`, with the real power `(α_{n+1}/λ)^{δ/λ}`
and the natural power `δ^{r-1}` (`r - 1` truncated at `0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, the constant `c_n`
defined after Eq. (2). -/
def jumpScale (p : Rates) (n : ℕ) : ℝ :=
  π * ((p.α (n + 1) : ℝ) / netRate p (n + 1)) ^ (runMax p n / netRate p (n + 1)) /
    (p.α (n + 1) * runMax p n ^ (maxCount p n - 1) * sin (π * runMax p n / netRate p (n + 1)))

/-- **Mutation scale `f_n(ν_n)`.** `f_n(ν_n) = ν_n⁻¹` if `λ_{n+1} ≤ δ_n`, and
`f_n(ν_n) = ν_n⁻¹ (log ν_n⁻¹)^{-(r_n - 1)}` if `δ_n < λ_{n+1}` (natural power `r_n - 1`, truncated
at `0`; `0⁻¹ = 0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Eq. (13). -/
def mutationScale (p : Rates) (n : ℕ) : ℝ :=
  if netRate p (n + 1) ≤ runMax p n then ((p.ν n : ℝ))⁻¹
  else ((p.ν n : ℝ))⁻¹ * (log ((p.ν n : ℝ))⁻¹ ^ (maxCount p n - 1))⁻¹

/-- **Cumulative scale `F_n(ν)`.** `F_n(ν) = ∏_{i=1}^n f_i(ν_i)^{δ_{n+1}/δ_i}` with
`f_i(ν_i) = mutationScale p i` and real powers.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Eq. (14). -/
def cumulativeScale (p : Rates) (n : ℕ) : ℝ :=
  ∏ i ∈ Icc 1 n, mutationScale p i ^ (runMax p (n + 1) / runMax p i)

/-- **Scale parameters `ω_n`.** `ω_1 = α_1 / λ_1` (and `ω_0 = ω_1` by convention), and for
`n ≥ 1`, with `λ = λ_{n+1}`, `δ = δ_n`, `r = r_n`: `ω_{n+1} = ν_n / (δ - λ) · ω_n` if `λ < δ`,
`ω_{n+1} = ν_n / r · ω_n` if `λ = δ`, and
`ω_{n+1} = (c_n ν_n (log ν_n⁻¹)^{r-1} ω_n)^{λ/δ}` if `δ < λ`, with `c_n = jumpScale p n`, the
natural power `r - 1` (truncated at `0`) and the real power `λ / δ`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, Eq. (2). -/
def scale (p : Rates) : ℕ → ℝ
  | 0 => (p.α 1 : ℝ) / netRate p 1
  | n + 1 =>
    if n = 0 then (p.α 1 : ℝ) / netRate p 1
    else if netRate p (n + 1) < runMax p n then
      p.ν n / (runMax p n - netRate p (n + 1)) * scale p n
    else if netRate p (n + 1) = runMax p n then p.ν n / maxCount p n * scale p n
    else (jumpScale p n * p.ν n * log ((p.ν n : ℝ))⁻¹ ^ (maxCount p n - 1) * scale p n) ^
      (netRate p (n + 1) / runMax p n)

theorem scale_one (p : Rates) : scale p 1 = (p.α 1 : ℝ) / netRate p 1 := by
  simp [scale]

theorem scale_succ (p : Rates) {n : ℕ} (hn : 1 ≤ n) :
    scale p (n + 1) =
      if netRate p (n + 1) < runMax p n then
        p.ν n / (runMax p n - netRate p (n + 1)) * scale p n
      else if netRate p (n + 1) = runMax p n then p.ν n / maxCount p n * scale p n
      else (jumpScale p n * p.ν n * log ((p.ν n : ℝ))⁻¹ ^ (maxCount p n - 1) * scale p n) ^
        (netRate p (n + 1) / runMax p n) := by
  rw [scale, ite_eq_right (by omega)]

theorem kappa_pos (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : 1 ≤ n) : 0 < kappa p n := by
  have hδ := runMax_pos p h1 n
  unfold kappa
  split_ifs with hlt heq
  · exact inv_pos.2 (by linarith)
  · exact inv_pos.2 (by exact_mod_cast maxCount_pos p hn)
  · have hgt : runMax p n < netRate p (n + 1) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
    have hL : 0 < netRate p (n + 1) := hδ.trans hgt
    have hα := alpha_pos_of_netRate_pos p hL
    have hγ0 : 0 < runMax p n / netRate p (n + 1) := div_pos hδ hL
    have hγ1 : runMax p n / netRate p (n + 1) < 1 := (div_lt_one hL).2 hgt
    have hsin : 0 < sin (runMax p n / netRate p (n + 1) * π) :=
      sin_pos_of_pos_of_lt_pi (mul_pos hγ0 pi_pos) (mul_lt_of_lt_one_left pi_pos hγ1)
    exact mul_pos (div_pos (rpow_pos_of_pos (div_pos hL hα) _)
      (mul_pos (pow_pos hL _) (pow_pos hγ0 _))) (div_pos pi_pos hsin)

/-- **The jump constant is the step constant.** For rates with `β_1 < α_1` and `n ≥ 1`, if
`δ_n < λ_{n+1}` then `c_n = κ_n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, the remark after
Eq. (16). -/
theorem jumpScale_eq_kappa (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : 1 ≤ n)
    (h : runMax p n < netRate p (n + 1)) : jumpScale p n = kappa p n := by
  have hδ := runMax_pos p h1 n
  have hL : 0 < netRate p (n + 1) := hδ.trans h
  have hα := alpha_pos_of_netRate_pos p hL
  have hγ0 : 0 < runMax p n / netRate p (n + 1) := div_pos hδ hL
  have hγ1 : runMax p n / netRate p (n + 1) < 1 := (div_lt_one hL).2 h
  have hsin : 0 < sin (runMax p n / netRate p (n + 1) * π) :=
    sin_pos_of_pos_of_lt_pi (mul_pos hγ0 pi_pos) (mul_lt_of_lt_one_left pi_pos hγ1)
  obtain ⟨k, hk⟩ : ∃ k, maxCount p n = k + 1 := ⟨maxCount p n - 1, by
    have := maxCount_pos p hn
    omega⟩
  have hX : 0 < ((p.α (n + 1) : ℝ) / netRate p (n + 1)) ^ (runMax p n / netRate p (n + 1)) :=
    rpow_pos_of_pos (div_pos hα hL) _
  unfold kappa jumpScale
  rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (ne_of_gt h), hk, Nat.add_sub_cancel,
    rpow_sub (div_pos hL hα), rpow_one, div_pow, pow_succ,
    show π * runMax p n / netRate p (n + 1) = runMax p n / netRate p (n + 1) * π by ring,
    show (netRate p (n + 1) / p.α (n + 1)) ^ (runMax p n / netRate p (n + 1)) =
      (((p.α (n + 1) : ℝ) / netRate p (n + 1)) ^ (runMax p n / netRate p (n + 1)))⁻¹ by
      rw [← inv_rpow (div_pos hα hL).le, inv_div]]
  generalize ((p.α (n + 1) : ℝ) / netRate p (n + 1)) ^ (runMax p n / netRate p (n + 1)) = X
    at hX ⊢
  generalize sin (runMax p n / netRate p (n + 1) * π) = s at hsin ⊢
  have := hL.ne'
  have := hα.ne'
  have := hδ.ne'
  have := hX.ne'
  have := hsin.ne'
  field_simp

theorem mutationScale_pos (p : Rates) {n : ℕ} (h0 : 0 < p.ν n) (h1 : p.ν n < 1) :
    0 < mutationScale p n := by
  have hν : (0 : ℝ) < p.ν n := by exact_mod_cast h0
  have hν1 : (p.ν n : ℝ) < 1 := by exact_mod_cast h1
  have hlog : 0 < log ((p.ν n : ℝ))⁻¹ := log_pos ((one_lt_inv₀ hν).2 hν1)
  unfold mutationScale
  split_ifs
  · exact inv_pos.2 hν
  · exact mul_pos (inv_pos.2 hν) (inv_pos.2 (pow_pos hlog _))

private lemma prod_rpow_rpow (s : Finset ℕ) (g a b : ℕ → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i) (e : ℝ)
    (hab : ∀ i ∈ s, a i * e = b i) : (∏ i ∈ s, g i ^ a i) ^ e = ∏ i ∈ s, g i ^ b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, mul_rpow (rpow_nonneg (hg j (mem_insert_self j s)) _)
      (prod_nonneg fun i hi => rpow_nonneg (hg i (mem_insert_of_mem hi)) _),
      ih (fun i hi => hg i (mem_insert_of_mem hi)) (fun i hi => hab i (mem_insert_of_mem hi)),
      ← rpow_mul (hg j (mem_insert_self j s)), hab j (mem_insert_self j s)]

/-- **Closed form of the scale parameters.** For rates with `β_1 < α_1` and mutation rates
`0 < ν_i < 1` for `1 ≤ i ≤ n`,
`ω_{n+1} = (α_1 / λ_1)^{δ_{n+1}/δ_1} F_n(ν)⁻¹ ∏_{i=1}^n κ_i^{δ_{n+1}/δ_i}`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Eq. (18) and
Lemma 5. -/
theorem scale_succ_eq (p : Rates) (h1 : p.β 1 < p.α 1) (n : ℕ)
    (hν : ∀ i, 1 ≤ i → i ≤ n → 0 < p.ν i ∧ p.ν i < 1) :
    scale p (n + 1) = ((p.α 1 : ℝ) / netRate p 1) ^ (runMax p (n + 1) / runMax p 1) *
      (cumulativeScale p n)⁻¹ * ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i) := by
  have hl1 := netRate_one_pos p h1
  have hA : 0 < (p.α 1 : ℝ) / netRate p 1 := div_pos (alpha_pos_of_netRate_pos p hl1) hl1
  have hD := runMax_pos p h1
  induction n with
  | zero =>
    simp only [zero_add]
    rw [scale_one, cumulativeScale, Icc_eq_empty (by norm_num), prod_empty, prod_empty,
      div_self (hD 1).ne', rpow_one, inv_one, mul_one, mul_one]
  | succ m ih =>
    have ih := ih fun i hi him => hν i hi (by omega)
    have hfm : ∀ i ∈ Icc 1 m, 0 < mutationScale p i := fun i hi =>
      mutationScale_pos p (hν i (mem_Icc.1 hi).1 (by have := (mem_Icc.1 hi).2; omega)).1
        (hν i (mem_Icc.1 hi).1 (by have := (mem_Icc.1 hi).2; omega)).2
    have hκm : ∀ i ∈ Icc 1 m, 0 < kappa p i := fun i hi => kappa_pos p h1 (mem_Icc.1 hi).1
    have hF : 0 < ∏ i ∈ Icc 1 m, mutationScale p i ^ (runMax p (m + 1) / runMax p i) :=
      prod_pos fun i hi => rpow_pos_of_pos (hfm i hi) _
    have hP : 0 < ∏ i ∈ Icc 1 m, kappa p i ^ (runMax p (m + 1) / runMax p i) :=
      prod_pos fun i hi => rpow_pos_of_pos (hκm i hi) _
    have hν0 : (0 : ℝ) < p.ν (m + 1) := by exact_mod_cast (hν (m + 1) (by omega) le_rfl).1
    have hν1 : (p.ν (m + 1) : ℝ) < 1 := by exact_mod_cast (hν (m + 1) (by omega) le_rfl).2
    have hκ0 : 0 < kappa p (m + 1) := kappa_pos p h1 (by omega)
    rw [scale_succ p (by omega : 1 ≤ m + 1), ih, cumulativeScale, cumulativeScale,
      prod_Icc_succ_top (by omega : 1 ≤ m + 1), prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    split_ifs with hlt heq
    · have hδ : runMax p (m + 1 + 1) = runMax p (m + 1) := max_eq_left hlt.le
      have hκv : kappa p (m + 1) = (runMax p (m + 1) - netRate p (m + 1 + 1))⁻¹ := by
        unfold kappa
        rw [ite_eq_left hlt]
      have hfv : mutationScale p (m + 1) = ((p.ν (m + 1) : ℝ))⁻¹ := by
        unfold mutationScale
        rw [ite_eq_left hlt.le]
      rw [hδ, div_self (hD _).ne', rpow_one, rpow_one, hκv, hfv]
      have : runMax p (m + 1) - netRate p (m + 1 + 1) ≠ 0 := by linarith
      have := hF.ne'
      have := hν0.ne'
      field_simp
    · have hδ : runMax p (m + 1 + 1) = runMax p (m + 1) := max_eq_left heq.le
      have hκv : kappa p (m + 1) = ((maxCount p (m + 1) : ℝ))⁻¹ := by
        unfold kappa
        rw [ite_eq_right hlt, ite_eq_left heq]
      have hfv : mutationScale p (m + 1) = ((p.ν (m + 1) : ℝ))⁻¹ := by
        unfold mutationScale
        rw [ite_eq_left heq.le]
      rw [hδ, div_self (hD _).ne', rpow_one, rpow_one, hκv, hfv]
      have : ((maxCount p (m + 1) : ℕ) : ℝ) ≠ 0 := by
        have := maxCount_pos p (n := m + 1) (by omega)
        positivity
      have := hF.ne'
      have := hν0.ne'
      field_simp
    · have hgt : runMax p (m + 1) < netRate p (m + 1 + 1) :=
        lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      have hδ : runMax p (m + 1 + 1) = netRate p (m + 1 + 1) := max_eq_right hgt.le
      have hlog : 0 < log ((p.ν (m + 1) : ℝ))⁻¹ := log_pos ((one_lt_inv₀ hν0).2 hν1)
      have hu : 0 < (p.ν (m + 1) : ℝ) * log ((p.ν (m + 1) : ℝ))⁻¹ ^ (maxCount p (m + 1) - 1) :=
        mul_pos hν0 (pow_pos hlog _)
      have hfv : mutationScale p (m + 1) =
          ((p.ν (m + 1) : ℝ) * log ((p.ν (m + 1) : ℝ))⁻¹ ^ (maxCount p (m + 1) - 1))⁻¹ := by
        unfold mutationScale
        rw [ite_eq_right (not_le.2 hgt), mul_inv]
      have hD1 := (hD 1).ne'
      have hDm := (hD (m + 1)).ne'
      rw [jumpScale_eq_kappa p h1 (by omega) hgt, hδ, hfv,
        mul_assoc (kappa p (m + 1)) ((p.ν (m + 1) : ℝ)),
        mul_rpow (mul_nonneg hκ0.le hu.le)
          (mul_nonneg (mul_nonneg (rpow_nonneg hA.le _) (inv_nonneg.2 hF.le)) hP.le),
        mul_rpow hκ0.le hu.le,
        mul_rpow (mul_nonneg (rpow_nonneg hA.le _) (inv_nonneg.2 hF.le)) hP.le,
        mul_rpow (rpow_nonneg hA.le _) (inv_nonneg.2 hF.le), inv_rpow hF.le,
        prod_rpow_rpow _ (mutationScale p) (fun i => runMax p (m + 1) / runMax p i)
          (fun i => netRate p (m + 1 + 1) / runMax p i) (fun i hi => (hfm i hi).le) _
          (fun i _ => by have := (hD i).ne'; field_simp),
        prod_rpow_rpow _ (kappa p) (fun i => runMax p (m + 1) / runMax p i)
          (fun i => netRate p (m + 1 + 1) / runMax p i) (fun i hi => (hκm i hi).le) _
          (fun i _ => by have := (hD i).ne'; field_simp),
        ← rpow_mul hA.le, inv_rpow hu.le,
        show runMax p (m + 1) / runMax p 1 * (netRate p (m + 1 + 1) / runMax p (m + 1)) =
          netRate p (m + 1 + 1) / runMax p 1 by field_simp]
      have hFe : 0 < ∏ i ∈ Icc 1 m, mutationScale p i ^ (netRate p (m + 1 + 1) / runMax p i) :=
        prod_pos fun i hi => rpow_pos_of_pos (hfm i hi) _
      have hue := rpow_pos_of_pos hu (netRate p (m + 1 + 1) / runMax p (m + 1))
      have := hFe.ne'
      have := hue.ne'
      field_simp

/-! ### Mittag-Leffler laws -/

/-- **Mittag-Leffler Laplace transform.** `(1 + (ω θ)^a)⁻¹` for the tail parameter `a`, the
scale `ω` and the argument `θ`, with the real power `(ω θ)^a`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, "Population sizes"
(`E e^{-θ V_n} = (1 + (ω_n θ)^{λ_1/δ_n})⁻¹`). -/
def mittagLefflerLaplace (a ω θ : ℝ) : ℝ := (1 + (ω * θ) ^ a)⁻¹

/-- **Mittag-Leffler law.** A measure `μ` on `ℝ` is Mittag-Leffler with tail parameter `a` and
scale `ω` if `μ`-almost every `x` satisfies `0 ≤ x` and
`∫ e^{-θ x} dμ(x) = (1 + (ω θ)^a)⁻¹` for every `θ ≥ 0` (Bochner integral).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, "Population sizes"
(the Mittag-Leffler law with tail parameter `λ_1/δ_n` and scale `ω_n`, through its Laplace
transform). -/
def IsMittagLeffler (μ : Measure ℝ) (a ω : ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ x) ∧ ∀ θ, 0 ≤ θ → ∫ x, exp (-(θ * x)) ∂μ = mittagLefflerLaplace a ω θ

/-- **The exponential law is Mittag-Leffler with tail parameter one.** For `ω > 0`, the
exponential law of rate `ω⁻¹` (mean `ω`) is Mittag-Leffler with tail parameter `1` and scale `ω`:
its Laplace transform is `(1 + ω θ)⁻¹`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, "Population sizes"
(for tail parameter `1` the law of `V_n / ω_n` has density `e^{-x}`). -/
theorem isMittagLeffler_expMeasure {ω : ℝ} (hω : 0 < ω) :
    IsMittagLeffler (expMeasure ω⁻¹) 1 ω := by
  have hr : 0 < ω⁻¹ := inv_pos.2 hω
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [ae_iff]
    have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by
      ext x
      simp
    rw [hset, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio,
      lintegral_gammaPDF_of_nonpos le_rfl]
  · rw [integral_expMeasure_eq_setIntegral hr]
    have hfun : ∀ x : ℝ, ω⁻¹ * exp (-(ω⁻¹ * x)) * exp (-(θ * x)) =
        ω⁻¹ * exp (-(ω⁻¹ + θ) * x) := by
      intro x
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    simp_rw [hfun]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mittagLefflerLaplace, rpow_one]
    simp only [mul_zero, exp_zero]
    have : ω⁻¹ + θ ≠ 0 := by positivity
    have := hω.ne'
    field_simp

/-- **Scaling of Mittag-Leffler laws.** If `μ` is Mittag-Leffler with tail parameter `a` and
scale `ω` and `c > 0`, then the image of `μ` under `x ↦ c x` is Mittag-Leffler with tail
parameter `a` and scale `c ω`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, "Population sizes"
(`V_n / ω_n` is Mittag-Leffler with scale `1`). -/
theorem IsMittagLeffler.map_const_mul {μ : Measure ℝ} {a ω c : ℝ} (h : IsMittagLeffler μ a ω)
    (hc : 0 < c) : IsMittagLeffler (μ.map fun x => c * x) a (c * ω) := by
  have hm : Measurable fun x : ℝ => c * x := measurable_const_mul c
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    filter_upwards [h.1] with x hx using mul_nonneg hc.le hx
  · rw [integral_map hm.aemeasurable
      (by fun_prop : Continuous fun y : ℝ => exp (-(θ * y))).aestronglyMeasurable]
    have h2 := h.2 (θ * c) (mul_nonneg hθ hc.le)
    rw [mittagLefflerLaplace, show c * ω * θ = ω * (θ * c) by ring, ← mittagLefflerLaplace,
      ← h2]
    congr 1
    ext x
    ring_nf

theorem IsMittagLeffler.measure_univ {μ : Measure ℝ} {a ω : ℝ} (h : IsMittagLeffler μ a ω)
    (ha : 0 < a) : μ Set.univ = 1 := by
  have h0 := h.2 0 le_rfl
  simp only [zero_mul, neg_zero, exp_zero, integral_const, smul_eq_mul, mul_one,
    mittagLefflerLaplace, mul_zero, zero_rpow ha.ne', add_zero, inv_one, measureReal_def] at h0
  exact (ENNReal.toReal_eq_one_iff _).1 h0

/-- **Infinite mean of Mittag-Leffler laws with tail parameter less than one.** If `μ` is
Mittag-Leffler with tail parameter `0 < a < 1` and scale `ω > 0`, then `x ↦ x` is not
`μ`-integrable.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, "Population sizes"
(for tail parameter `γ < 1`, `V_n / ω_n` has infinite mean). -/
theorem IsMittagLeffler.not_integrable {μ : Measure ℝ} {a ω : ℝ} (h : IsMittagLeffler μ a ω)
    (ha0 : 0 < a) (ha1 : a < 1) (hω : 0 < ω) : ¬ Integrable id μ := by
  intro hint
  have : IsProbabilityMeasure μ := ⟨h.measure_univ ha0⟩
  have key : ∀ θ, 0 < θ → (ω * θ) ^ a / (1 + (ω * θ) ^ a) ≤ θ * ∫ x, x ∂μ := by
    intro θ hθ
    have hexp : Integrable (fun x => exp (-(θ * x))) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (by fun_prop : Continuous fun x : ℝ => exp (-(θ * x))).aestronglyMeasurable ?_
      filter_upwards [h.1] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
      exact neg_nonpos.2 (mul_nonneg hθ.le hx)
    have hle : ∫ x, (1 - exp (-(θ * x))) ∂μ ≤ ∫ x, θ * x ∂μ := by
      refine integral_mono_ae (Integrable.sub' (integrable_const _) hexp) (hint.const_mul θ) ?_
      filter_upwards with x
      change 1 - exp (-(θ * x)) ≤ θ * x
      have := add_one_le_exp (-(θ * x))
      linarith
    rw [integral_sub (integrable_const _) hexp, integral_const, h.2 θ hθ.le,
      integral_const_mul] at hle
    simp only [measureReal_def, h.measure_univ ha0, ENNReal.toReal_one, smul_eq_mul, mul_one,
      mittagLefflerLaplace] at hle
    have hpos : 0 < (ω * θ) ^ a := rpow_pos_of_pos (mul_pos hω hθ) _
    calc (ω * θ) ^ a / (1 + (ω * θ) ^ a) = 1 - (1 + (ω * θ) ^ a)⁻¹ := by
          field_simp
          ring
      _ ≤ θ * ∫ x, x ∂μ := hle
  have hlim : Tendsto (fun θ : ℝ => θ ^ (a - 1)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hsmall : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < ω⁻¹ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (inv_pos.2 hω))
  obtain ⟨θ, ⟨hθbig, hθlt⟩, hθpos⟩ :=
    (((hlim.eventually_gt_atTop (2 * |∫ x, x ∂μ| / ω ^ a)).and hsmall).and
      self_mem_nhdsWithin).exists
  have hθ : 0 < θ := hθpos
  have hk := key θ hθ
  have hωθ : (ω * θ) ^ a ≤ 1 := by
    apply rpow_le_one (mul_pos hω hθ).le _ ha0.le
    calc ω * θ ≤ ω * ω⁻¹ := mul_le_mul_of_nonneg_left hθlt.le hω.le
      _ = 1 := mul_inv_cancel₀ hω.ne'
  have hpos : 0 < (ω * θ) ^ a := rpow_pos_of_pos (mul_pos hω hθ) _
  have h2 : (ω * θ) ^ a / 2 ≤ θ * ∫ x, x ∂μ :=
    le_trans (div_le_div_of_nonneg_left hpos.le (by positivity) (by linarith)) hk
  have hsplit : (ω * θ) ^ a = ω ^ a * θ * θ ^ (a - 1) := by
    rw [mul_rpow hω.le hθ.le, mul_assoc,
      ← rpow_one_add' hθ.le (by linarith : (0 : ℝ) < 1 + (a - 1)).ne']
    congr 2
    ring
  have hωa : 0 < ω ^ a := rpow_pos_of_pos hω _
  rw [hsplit] at h2
  have h3 : ω ^ a * θ ^ (a - 1) ≤ 2 * ∫ x, x ∂μ :=
    le_of_mul_le_mul_left (by linarith) hθ
  have h4 : 2 * |∫ x, x ∂μ| < ω ^ a * θ ^ (a - 1) := by
    rw [div_lt_iff₀ hωa] at hθbig
    linarith
  linarith [le_abs_self (∫ x, x ∂μ)]

private lemma map_const_mul_expMeasure {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (expMeasure r).map (fun x => c * x) = expMeasure (r / c) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure (div_pos hr hc)
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (measurable_const_mul c) measurableSet_Iic]
  have hpre : (fun y : ℝ => c * y) ⁻¹' Set.Iic x = Set.Iic (x / c) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [le_div_iff₀ hc, mul_comm]
  rw [hpre, ← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq hr, cdf_expMeasure_eq (div_pos hr hc)]
  congr 1
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left (div_nonneg hx hc.le), ite_eq_left hx]
    congr 3
    ring
  · have hxc : ¬ 0 ≤ x / c := fun h => hx (by
      have := mul_nonneg h hc.le
      rwa [div_mul_cancel₀ x hc.ne'] at this)
    rw [ite_eq_right hxc, ite_eq_right hx]

/-- **Exponential amplitudes when type one is the fittest.** Let `P` be a measure, `V n` real
random variables, and rates with `β_1 < α_1`, `ν_i > 0` for `1 ≤ i < n` and `λ_i ≤ λ_1` for
`1 ≤ i ≤ n`. If `V 1` is exponential of rate `λ_1 / α_1` under `P`, and for `1 ≤ i < n`,
`P`-almost surely `V_{i+1} = ν_i V_i / (δ_i - λ_{i+1})` when `λ_{i+1} < δ_i` and
`V_{i+1} = ν_i V_i / r_i` when `λ_{i+1} = δ_i`, then each `V i` with `1 ≤ i ≤ n` is exponential
of rate `ω_i⁻¹`, that is, of mean `ω_i`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, Eqs. (2)–(3) and the
remark that for `δ_n = λ_1` the law of `V_n` is exponential with mean `ω_n`; Methods, Lemma 2
and Corollary 1. -/
theorem hasLaw_expMeasure_of_fittest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : Rates) (h1 : p.β 1 < p.α 1) {n : ℕ} (hν : ∀ i, 1 ≤ i → i < n → 0 < p.ν i)
    (hfit : ∀ i, 1 ≤ i → i ≤ n → netRate p i ≤ netRate p 1) (V : ℕ → Ω → ℝ)
    (hV1 : HasLaw (V 1) (expMeasure (netRate p 1 / p.α 1)) P)
    (hlt : ∀ i, 1 ≤ i → i < n → netRate p (i + 1) < runMax p i →
      ∀ᵐ ω ∂P, V (i + 1) ω = p.ν i * V i ω / (runMax p i - netRate p (i + 1)))
    (heq : ∀ i, 1 ≤ i → i < n → netRate p (i + 1) = runMax p i →
      ∀ᵐ ω ∂P, V (i + 1) ω = p.ν i * V i ω / maxCount p i) :
    ∀ i, 1 ≤ i → i ≤ n → HasLaw (V i) (expMeasure (scale p i)⁻¹) P := by
  have hl1 := netRate_one_pos p h1
  have hscale : ∀ i, 1 ≤ i → i ≤ n → 0 < scale p i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      rw [scale_one]
      exact div_pos (alpha_pos_of_netRate_pos p hl1) hl1
    | succ i hi ih =>
      intro hin
      have hδ : runMax p i = netRate p 1 :=
        runMax_eq_netRate_one p fun j hj hji => hfit j hj (by omega)
      have hle : netRate p (i + 1) ≤ runMax p i := hδ ▸ hfit (i + 1) (by omega) hin
      have hν0 : (0 : ℝ) < p.ν i := by exact_mod_cast hν i hi (by omega)
      rw [scale_succ p hi]
      split_ifs with hl he
      · exact mul_pos (div_pos hν0 (by linarith)) (ih (by omega))
      · exact mul_pos (div_pos hν0 (by exact_mod_cast maxCount_pos p hi)) (ih (by omega))
      · exact absurd (lt_of_le_of_ne hle he) hl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    rwa [scale_one, inv_div]
  | succ i hi ih =>
    intro hin
    have hδ : runMax p i = netRate p 1 :=
      runMax_eq_netRate_one p fun j hj hji => hfit j hj (by omega)
    have hle : netRate p (i + 1) ≤ runMax p i := hδ ▸ hfit (i + 1) (by omega) hin
    have hν0 : (0 : ℝ) < p.ν i := by exact_mod_cast hν i hi (by omega)
    have hsi := hscale i hi (by omega)
    have ihi := ih (by omega)
    have key : ∀ c : ℝ, 0 < c → scale p (i + 1) = c * scale p i →
        (∀ᵐ ω ∂P, V (i + 1) ω = c * V i ω) →
        HasLaw (V (i + 1)) (expMeasure (scale p (i + 1))⁻¹) P := by
      intro c hc hs hae
      have hmul : HasLaw (fun x : ℝ => c * x) (expMeasure ((scale p i)⁻¹ / c))
          (expMeasure (scale p i)⁻¹) :=
        ⟨(measurable_const_mul c).aemeasurable, map_const_mul_expMeasure hc (inv_pos.2 hsi)⟩
      have hcomp := hmul.comp ihi
      have hae' : V (i + 1) =ᵐ[P] (fun x : ℝ => c * x) ∘ V i := by
        filter_upwards [hae] with ω hω using hω
      have hinv : (scale p (i + 1))⁻¹ = (scale p i)⁻¹ / c := by
        rw [hs, mul_inv, div_eq_mul_inv, mul_comm]
      rw [hinv]
      exact ⟨hcomp.aemeasurable.congr hae'.symm, by rw [Measure.map_congr hae', hcomp.map_eq]⟩
    rcases lt_or_eq_of_le hle with hl | he
    · have hc : 0 < p.ν i / (runMax p i - netRate p (i + 1)) := div_pos hν0 (by linarith)
      refine key _ hc (by rw [scale_succ p hi, ite_eq_left hl]) ?_
      filter_upwards [hlt i hi (by omega) hl] with ω hω
      rw [hω]
      ring
    · have hl : ¬ netRate p (i + 1) < runMax p i := not_lt.2 he.ge
      have hr : (0 : ℝ) < maxCount p i := by exact_mod_cast maxCount_pos p hi
      have hc : 0 < p.ν i / (maxCount p i : ℝ) := div_pos hν0 hr
      refine key _ hc (by rw [scale_succ p hi, ite_eq_right hl, ite_eq_left he]) ?_
      filter_upwards [heq i hi (by omega) he] with ω hω
      rw [hω]
      ring

/-! ### The sequential-mutation process -/

-- The step sequences driving the process with `N` tracked types.
abbrev Steps (N : ℕ) : Type := ℕ → ((Fin (N + 1) → ℕ) → (Fin (N + 1) → ℕ)) × ℝ

/-- **Event rates with `N` tracked types.** A state `z : Fin (N + 1) → ℕ` has `z i` cells of type
`i`. An event `(k, i)` of kind `k : Fin 3` at type `i` has rate `α_i z_i` for a division
(`k = 0`), `β_i z_i` for a death (`k = 1`) and `ν_i z_i` for a mutation (`k = 2`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1) (all cells
behave independently). -/
def eventRate (p : Rates) (N : ℕ) (e : Fin 3 × Fin (N + 1)) (z : Fin (N + 1) → ℕ) : ℝ :=
  (if e.1 = 0 then (p.α e.2 : ℝ) else if e.1 = 1 then (p.β e.2 : ℝ) else (p.ν e.2 : ℝ)) * z e.2

lemma eventRate_nonneg (p : Rates) (N : ℕ) (e : Fin 3 × Fin (N + 1)) (z : Fin (N + 1) → ℕ) :
    0 ≤ eventRate p N e z := by
  unfold eventRate
  split_ifs <;> positivity

/-- **Event successors with `N` tracked types.** A division at type `i` adds one type-`i` cell,
a death removes one (truncated subtraction), a mutation at type `i < N` adds one type-`(i + 1)`
cell, and a mutation at type `N` leaves the state unchanged.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1)
(`(n) → (n)(n)`, `(n) → ⌀`, `(n) → (n)(n + 1)`). -/
def eventSucc (N : ℕ) (e : Fin 3 × Fin (N + 1)) (z : Fin (N + 1) → ℕ) : Fin (N + 1) → ℕ :=
  if e.1 = 0 then Function.update z e.2 (z e.2 + 1)
  else if e.1 = 1 then Function.update z e.2 (z e.2 - 1)
  else if h : (e.2 : ℕ) < N then
    Function.update z ⟨(e.2 : ℕ) + 1, by omega⟩ (z ⟨(e.2 : ℕ) + 1, by omega⟩ + 1)
  else z

/-- **Law of the steps driving the process.** The law `JumpHold.inputMeasure` of the i.i.d.
steps of the jump-chain/holding-time construction with the jump law
`EventJumpHold.jumpPMF (eventRate p N) (eventSucc N)`: each step is a random jump map with
independent coordinates, distributed at each state as the state after the next event, and an
independent exponential clock of rate `1`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1) (after an
exponential waiting time with parameter `α_n + β_n + ν_n` a type-`n` cell is replaced by one of
the three outcomes, with probability proportional to its rate). -/
def exactMeasure (p : Rates) (N : ℕ) : Measure (Steps N) :=
  JumpHold.inputMeasure
    (EventJumpHold.jumpPMF (eventRate p N) (eventSucc N) (eventRate_nonneg p N))

instance (p : Rates) (N : ℕ) : IsProbabilityMeasure (exactMeasure p N) := by
  unfold exactMeasure
  infer_instance

/-- **Initial state.** One type-`1` cell and no other cell: `z i = 1` if `i = 1` and `z i = 0`
otherwise.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (the process starts
with a single cell of type `1` at time `0`). -/
def initialState (N : ℕ) : Fin (N + 1) → ℕ := fun i => if (i : ℕ) = 1 then 1 else 0

/-- **Number of type-`n` cells.** For `n ≤ N`, `cellCount p N n ω t` is coordinate `n` at time
`t` of the path `JumpHold.path` with holding rate `EventJumpHold.holdRate (eventRate p N)`,
started at `initialState N` and driven by the steps `ω`; it is `0` for `n > N`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (`Z_n(t)`, the number
of cells of type `n` at time `t`). -/
def cellCount (p : Rates) (N n : ℕ) (ω : Steps N) (t : ℝ) : ℕ :=
  if h : n ≤ N then
    JumpHold.path (EventJumpHold.holdRate (eventRate p N)) (initialState N) ω t ⟨n, by omega⟩
  else 0

/-- **Survival of the type-`1` population.** The set of step sequences `ω` with
`0 < cellCount p N 1 ω t` for every `t ≥ 0`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 1
(non-extinction of the type `1` population, `Z_1(t) > 0` for all `t ≥ 0`). -/
def survivalSet (p : Rates) (N : ℕ) : Set (Steps N) :=
  {ω | ∀ t, 0 ≤ t → 0 < cellCount p N 1 ω t}

/-! ### Clones seeded by a deterministic source -/

/-- **Rates of a single clone.** Division rate `b`, death rate `d` and mutation rate `0` at
every type.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1
(birth–death branching processes with birth rate `α` and death rate `β`). -/
def cloneRates (b d : ℝ≥0) : Rates := ⟨fun _ => b, fun _ => d, fun _ => 0⟩

-- The randomness of a seeded population: unit exponential gaps and the steps of each clone.
abbrev SeedInput : Type := (ℕ → ℝ) × (ℕ → Steps 1)

/-- **Seed times.** For a source `f`, gaps `e` and `k : ℕ`, with `S_k = e_0 + ⋯ + e_k`
(`PoissonProcess.arrivalTime` at `k + 1`), the seed time is
`T_k = sInf {t | 0 ≤ t ∧ S_k ≤ ∫_0^t f}` (with `sInf ∅ = 0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1 (the times
`T_i` of a Poisson process on `[0, ∞)` with intensity `f`). -/
def seedTime (f : ℝ → ℝ) (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  sInf {t | 0 ≤ t ∧
    PoissonProcess.arrivalTime (fun j (e' : ℕ → ℝ) => e' j) (k + 1) e ≤ ∫ s in (0)..t, f s}

/-- **Population seeded by a deterministic source.** For a source `f`, rates `b`, `d` and
randomness `ω = (e, Y)`, `seededClones f b d ω t` is the sum over `k : ℕ` with
`S_k ≤ ∫_0^t f` of `cellCount (cloneRates b d) 1 1 (Y k) (t - T_k)`, the size of clone `k` at
age `t - T_k`, where `S_k = e_0 + ⋯ + e_k` and `T_k = seedTime f e k` (an unsummable family has
sum `0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1
(`Z(t) = ∑_{i : T_i ≤ t} Y_i(t - T_i)`). -/
def seededClones (f : ℝ → ℝ) (b d : ℝ≥0) (ω : SeedInput) (t : ℝ) : ℝ :=
  ∑' k, if PoissonProcess.arrivalTime (fun j (e : ℕ → ℝ) => e j) (k + 1) ω.1 ≤
      ∫ s in (0)..t, f s then
    (cellCount (cloneRates b d) 1 1 (ω.2 k) (t - seedTime f ω.1 k) : ℝ) else 0

/-- **Law of the seeding randomness.** The product of i.i.d. exponential gaps of rate `1` and
i.i.d. clone steps of law `exactMeasure (cloneRates b d) 1`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1 (a Poisson
process and i.i.d. birth–death branching processes `Y_i` started from one cell). -/
def seedInputMeasure (b d : ℝ≥0) : Measure SeedInput :=
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  (Measure.infinitePi fun _ : ℕ => expMeasure 1).prod
    (Measure.infinitePi fun _ : ℕ => exactMeasure (cloneRates b d) 1)

instance (b d : ℝ≥0) : IsProbabilityMeasure (seedInputMeasure b d) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold seedInputMeasure
  infer_instance

/-! ### The approximate model -/

/-- **Seeding rate of the approximate model.** `ν_n v t^{r_n - 1} e^{δ_n t}` for an amplitude
`v` (natural power `r_n - 1`, truncated at `0`).

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, "Approximate model
introduction" (the rate `t^{r_n - 1} e^{δ_n t} ν_n V*_n`). -/
def seedRate (p : Rates) (n : ℕ) (v t : ℝ) : ℝ :=
  p.ν n * v * t ^ (maxCount p n - 1) * exp (runMax p n * t)

-- The randomness of the approximate model: `V*_1` and one seeding input for each later type.
abbrev ApproxInput : Type := ℝ × (ℕ → SeedInput)

/-- **Law of the approximate model's randomness.** The product of the exponential law of rate
`λ_1 / α_1` for `V*_1` and, for each `n`, the seeding law `seedInputMeasure α_{n+1} β_{n+1}`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, "Approximate model
introduction" and Lemma 2 (`V*_1 = V_1`, exponential with parameter `λ_1 / α_1`). -/
def approxMeasure (p : Rates) : Measure ApproxInput :=
  (expMeasure (netRate p 1 / p.α 1)).prod
    (Measure.infinitePi fun n : ℕ => seedInputMeasure (p.α (n + 1)) (p.β (n + 1)))

/-- **Amplitudes of the approximate model.** `V*_1(ω) = ω.1` (and `V*_0 = V*_1` by convention),
and for `n ≥ 1`, `V*_{n+1}` is `limUnder atTop` (an arbitrary value when no limit exists)
of `Z*_{n+1}(t) / (t^{r_{n+1} - 1} e^{δ_{n+1} t})`, where
`Z*_{n+1}(t) = seededClones (seedRate p n V*_n) α_{n+1} β_{n+1} (ω.2 n) t`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Eqs. (9)–(10). -/
def approxAmplitude (p : Rates) : ℕ → ApproxInput → ℝ
  | 0, ω => ω.1
  | n + 1, ω =>
    if n = 0 then ω.1
    else limUnder atTop fun t : ℝ =>
      seededClones (seedRate p n (approxAmplitude p n ω)) (p.α (n + 1)) (p.β (n + 1)) (ω.2 n) t /
        (t ^ (maxCount p (n + 1) - 1) * exp (runMax p (n + 1) * t))

/-- **Population sizes of the approximate model.** `Z*_n(t) = V*_1 e^{λ_1 t}` for `n ≤ 1`, and
`Z*_n(t) = seededClones (seedRate p (n - 1) V*_{n-1}) α_n β_n (ω.2 (n - 1)) t` for `n ≥ 2`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, "Approximate model
introduction" (`Z*_1(t) = V_1 e^{λ_1 t}`) and Eq. (9). -/
def approxCount (p : Rates) (n : ℕ) (ω : ApproxInput) (t : ℝ) : ℝ :=
  if n ≤ 1 then ω.1 * exp (netRate p 1 * t)
  else seededClones (seedRate p (n - 1) (approxAmplitude p (n - 1) ω)) (p.α n) (p.β n)
    (ω.2 (n - 1)) t

/-- **Lerch transcendent.** The integral form
`Φ(z, s, a) = Γ(s)⁻¹ ∫_0^∞ t^{s-1} e^{-a t} / (1 - z e^{-t}) dt` (Bochner integral over `(0, ∞)`,
`0` when the integrand is not integrable; real power `t^{s-1}`).

Source: NIST Digital Library of Mathematical Functions, Eq. 25.14.5,
<https://dlmf.nist.gov/25.14.E5>; M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in
exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289,
Methods, proof of Corollary 2. -/
def lerchPhi (z s a : ℝ) : ℝ :=
  (Gamma s)⁻¹ * ∫ t in Set.Ioi 0, t ^ (s - 1) * exp (-(a * t)) / (1 - z * exp (-t))

/-- **Laplace step `h_n`.** With `λ = λ_{n+1}`, `δ = δ_n` and `r = r_n`:
`h_n(θ) = ν_n θ / (δ - λ)` if `λ < δ`, `h_n(θ) = ν_n θ / r` if `λ = δ`, and
`h_n(θ) = ν_n θ (r - 1)! / λ^r · Φ(-θ α_{n+1} / λ, r, 1 - δ / λ)` if `δ < λ`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Corollary 2. -/
def laplaceStep (p : Rates) (n : ℕ) (θ : ℝ) : ℝ :=
  if netRate p (n + 1) < runMax p n then p.ν n * θ / (runMax p n - netRate p (n + 1))
  else if netRate p (n + 1) = runMax p n then p.ν n * θ / maxCount p n
  else p.ν n * θ * ((maxCount p n - 1).factorial : ℝ) / netRate p (n + 1) ^ maxCount p n *
    lerchPhi (-(θ * p.α (n + 1) / netRate p (n + 1))) (maxCount p n)
      (1 - runMax p n / netRate p (n + 1))

/-- **Ordered small-mutation limit.** `g` has the ordered limit `L` as `ν_1 → 0`, then …, then
`ν_n → 0` (innermost `ν_n`, from the right, the earlier rates fixed in `(0, 1)`): there are
functions `G k` with `G n = g`, `G 0 ν = L` for every `ν`, and for `1 ≤ k ≤ n` and every `ν`
with `0 < ν i < 1` for `1 ≤ i < k`, `G k (Function.update ν k v) → G (k - 1) ν` as `v → 0⁺`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 3 (the
limit `lim_{ν_1 → 0} … lim_{ν_n → 0}`). -/
def HasOrderedSmallLimit (g : (ℕ → ℝ≥0) → ℝ) (n : ℕ) (L : ℝ) : Prop :=
  ∃ G : ℕ → (ℕ → ℝ≥0) → ℝ, G n = g ∧ (∀ ν, G 0 ν = L) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ ν : ℕ → ℝ≥0, (∀ i, 1 ≤ i → i < k → 0 < ν i ∧ ν i < 1) →
      Tendsto (fun v => G k (Function.update ν k v)) (𝓝[>] 0) (𝓝 (G (k - 1) ν))

/-- **The small-mutation limit is a Mittag-Leffler Laplace transform.** For rates with
`β_1 < α_1`, mutation rates `0 < ν_i < 1` for `1 ≤ i ≤ n` and `θ ≥ 0`,
`(1 + (α_1/λ_1) θ^{δ_1/δ_{n+1}} ∏_{i=1}^n κ_i^{δ_1/δ_i})⁻¹` is the Mittag-Leffler Laplace
transform at `θ` with tail parameter `δ_1 / δ_{n+1}` and scale `F_n(ν) ω_{n+1}`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 3,
Eq. (18) and Theorem 1. -/
theorem mittagLefflerLaplace_cumulativeScale_mul_scale (p : Rates) (h1 : p.β 1 < p.α 1)
    (n : ℕ) (hν : ∀ i, 1 ≤ i → i ≤ n → 0 < p.ν i ∧ p.ν i < 1) {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 + (p.α 1 : ℝ) / netRate p 1 * θ ^ (runMax p 1 / runMax p (n + 1)) *
        ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p 1 / runMax p i))⁻¹ =
      mittagLefflerLaplace (runMax p 1 / runMax p (n + 1))
        (cumulativeScale p n * scale p (n + 1)) θ := by
  have hl1 := netRate_one_pos p h1
  have hA : 0 < (p.α 1 : ℝ) / netRate p 1 := div_pos (alpha_pos_of_netRate_pos p hl1) hl1
  have hD := runMax_pos p h1
  have hF : 0 < cumulativeScale p n := prod_pos fun i hi => rpow_pos_of_pos
    (mutationScale_pos p (hν i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2).1
      (hν i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2).2) _
  have hκ : ∀ i ∈ Icc 1 n, 0 ≤ kappa p i := fun i hi => (kappa_pos p h1 (mem_Icc.1 hi).1).le
  have hPn : 0 ≤ ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i) :=
    prod_nonneg fun i hi => rpow_nonneg (hκ i hi) _
  have := hF.ne'
  have hD1 := (hD 1).ne'
  have hDn := (hD (n + 1)).ne'
  have hcancel : cumulativeScale p n *
      (((p.α 1 : ℝ) / netRate p 1) ^ (runMax p (n + 1) / runMax p 1) *
        (cumulativeScale p n)⁻¹ * ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i)) =
      ((p.α 1 : ℝ) / netRate p 1) ^ (runMax p (n + 1) / runMax p 1) *
        ∏ i ∈ Icc 1 n, kappa p i ^ (runMax p (n + 1) / runMax p i) := by
    rw [show ∀ F A P : ℝ, F * (A * F⁻¹ * P) = A * P * (F * F⁻¹) by intros; ring,
      mul_inv_cancel₀ this, mul_one]
  rw [scale_succ_eq p h1 n hν, mittagLefflerLaplace, hcancel,
    mul_rpow (mul_nonneg (rpow_nonneg hA.le _) hPn) hθ, mul_rpow (rpow_nonneg hA.le _) hPn,
    ← rpow_mul hA.le,
    prod_rpow_rpow _ (kappa p) (fun i => runMax p (n + 1) / runMax p i)
      (fun i => runMax p 1 / runMax p i) hκ _ (fun i _ => by have := (hD i).ne'; field_simp),
    show runMax p (n + 1) / runMax p 1 * (runMax p 1 / runMax p (n + 1)) = 1 by field_simp,
    rpow_one]
  congr 1
  ring

end

end

end Domains.Biology.CancerGenomics.SequentialMutants
