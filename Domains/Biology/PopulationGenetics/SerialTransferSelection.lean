/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.Distributions.NegativeBinomialGeometricSum
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# A beneficial mutation in a serial-transfer population

González Casanova, Kurt, Wakolbinger and Yuan (2016) model the daily cycles of the Lenski
experiment. Each day starts with `N` bacteria; within the day the cells split by binary fission
(independent Yule processes): mutant cells at rate `r + ϱ_N` and wild-type cells at rate `r`.
Growth is stopped at the deterministic time `σ_k = inf {t ≥ 0 : E[Y_t] ≥ γ N}`, where `γ > 1` is
the daily expansion factor, `k` the number of mutants at the start of the day and `Y_t` the total
population. The next day's founders are a uniform sample of `N` cells, without replacement, from
the end-of-day population. Given `k` mutants at the start of a day, the numbers of mutants and of
wild-type cells at the end of the day are `k + X` and `N - k + X'` with `X` and `X'` independent
negative binomial variables (failures from `0`) with parameters `(k, e^{-(r + ϱ_N) σ_k})` and
`(N - k, e^{-r σ_k})`, and the number of mutants among the new founders is hypergeometric. The
number of mutants at the start of the days is a Markov chain `K` on `{0, …, N}`.

## Main definitions

* `meanSize r ϱ N k t`: the expected population size `E[Y_t] = k e^{(r + ϱ) t} + (N - k) e^{r t}`.
* `stopTime r ϱ γ N k`: the stopping time `σ_k`.
* `dayTransition r ϱ γ N k x`: the probability that a day that starts with `k` mutants is followed
  by a day that starts with `x` mutants.
* `IsDayChain r ϱ γ N k₀ P K`: `K` is the Markov chain of the numbers of mutants started at `k₀`,
  through its cylinder probabilities.

## Main results

* `hasSum_dayTransition`: for `r, ϱ ≥ 0` and `k ≤ N`, the transition probabilities
  `x ↦ dayTransition r ϱ γ N k x` sum to `1` (derived here): they form a probability mass
  function; a chain with these transitions then exists (not constructed here).
* `meanSize_zero`: `E[Y_0] = N`.
* `stopTime_zero_selection`: without selection (`ϱ = 0`), `σ_k = log γ / r`.

## Modelling choices

* The sum over the end-of-day sizes in `dayTransition` is a `tsum` over the numbers of
  failures of the two negative binomial laws; its terms are nonnegative and summable for
  `0 ≤ k ≤ N`, `r, ϱ ≥ 0`, so it is a genuine sum there (`hasSum_dayTransition`). The negative
  binomial mass of shape `0` is the point mass at `0`, which gives the absorbing state `k = 0`.
* The sampling of the `N` founders is the hypergeometric mass `hypergeometricReal`.

## References

* A. González Casanova, N. Kurt, A. Wakolbinger and L. Yuan, *An individual-based model for the
  Lenski experiment, and the deceleration of the relative fitness*, Stochastic Process. Appl. 126
  (2016), 2211–2252, <https://doi.org/10.1016/j.spa.2016.01.009>; read as the preprint
  arXiv:1505.01751v4, whose numbering is used: Section 2.1.3, Proposition 2.6 and
  Eq. (13); the published text was not checked.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SerialTransferSelection

open MeasureTheory ProbabilityTheory Set

/-- The **expected population size** `E[Y_t] = k e^{(r + ϱ) t} + (N - k) e^{r t}` at the time `t`
of a day that starts with `k` mutants, reproducing at the rate `r + ϱ`, and `N - k` wild-type
cells, reproducing at the rate `r`.

Source: González Casanova, Kurt, Wakolbinger and Yuan (2016), derived from Eq. (12). -/
noncomputable def meanSize (r ϱ : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  k * Real.exp ((r + ϱ) * t) + ((N : ℝ) - k) * Real.exp (r * t)

/-- The **stopping time** `σ_k = inf {t ≥ 0 : E[Y_t] ≥ γ N}` of the growth of a day that starts
with `k` mutants.

Source: González Casanova, Kurt, Wakolbinger and Yuan (2016), Eq. (13). -/
noncomputable def stopTime (r ϱ γ : ℝ) (N k : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ γ * N ≤ meanSize r ϱ N k t}

/-- The **transition probability** of the numbers of mutants at the start of the days: from `k`
mutants to `x` mutants. At the end of the day there are `k + a` mutants and `N - k + b` wild-type
cells with the independent negative binomial masses of `a` and `b` with parameters
`(k, e^{-(r + ϱ) σ_k})` and `(N - k, e^{-r σ_k})`, and the `N` founders are sampled without
replacement (`hypergeometricReal`).

Source: González Casanova, Kurt, Wakolbinger and Yuan (2016), Proposition 2.6. -/
noncomputable def dayTransition (r ϱ γ : ℝ) (N k x : ℕ) : ℝ :=
  ∑' ab : ℕ × ℕ,
    negBinomialPMF k (Real.exp (-((r + ϱ) * stopTime r ϱ γ N k))) ab.1 *
      negBinomialPMF ((N - k : ℕ) : ℝ) (Real.exp (-(r * stopTime r ϱ γ N k))) ab.2 *
      hypergeometricReal ((k + ab.1) + ((N - k) + ab.2)) (k + ab.1) N x

/-- `K` is the **Markov chain of the numbers of mutants** at the start of the days, started at
`k₀`, on the probability space `(Ω, P)`: the probability that `K 0, …, K n` take the values
`x 0, …, x n` is `1{x 0 = k₀} ∏_i q(x i, x (i + 1))` with the transition probability `q` of
`dayTransition`.

Source: González Casanova, Kurt, Wakolbinger and Yuan (2016), Section 2.1.3. -/
structure IsDayChain {Ω : Type*} [MeasurableSpace Ω] (r ϱ γ : ℝ) (N k₀ : ℕ) (P : Measure Ω)
    (K : ℕ → Ω → ℕ) : Prop where
  /-- Each `K i` is measurable. -/
  measurable : ∀ i, Measurable (K i)
  /-- The cylinder probabilities. -/
  cylinder : ∀ (n : ℕ) (x : Fin (n + 1) → ℕ), P {ω | ∀ i : Fin (n + 1), K i ω = x i} =
    ENNReal.ofReal (if x 0 = k₀ then
      ∏ i : Fin n, dayTransition r ϱ γ N (x i.castSucc) (x i.succ) else 0)

/-- The negative binomial masses with a natural shape `n` sum to one for `p ∈ (0, 1]`: from
`hasSum_negBinomialPMF` for `n > 0`, and the point mass at `0` for the shape `0`. -/
theorem hasSum_negBinomialPMF_nat {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    HasSum (negBinomialPMF (n : ℝ) p) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : negBinomialPMF ((0 : ℕ) : ℝ) p = fun m => if m = 0 then 1 else 0 := by
      funext m
      simp [negBinomialPMF_zero_left]
    rw [h]
    exact hasSum_ite_eq 0 1
  · exact hasSum_negBinomialPMF (by exact_mod_cast hn) hp hp1

/-- The negative binomial masses with a natural shape are nonnegative for `p ∈ [0, 1]`. -/
theorem negBinomialPMF_nonneg_nat {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    0 ≤ negBinomialPMF (n : ℝ) p k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [negBinomialPMF_zero_left]
    split_ifs <;> norm_num
  · exact negBinomialPMF_nonneg (by exact_mod_cast hn) hp hp1 k

/-- The stopping time is nonnegative. -/
theorem stopTime_nonneg (r ϱ γ : ℝ) (N k : ℕ) : 0 ≤ stopTime r ϱ γ N k :=
  Real.sInf_nonneg fun _ ht => ht.1

/-- **The transition probabilities form a probability mass function** (derived here): for
`r, ϱ ≥ 0` and `k ≤ N`, `∑_x q(k, x) = 1`. -/
theorem hasSum_dayTransition {r ϱ γ : ℝ} (hr : 0 ≤ r) (hϱ : 0 ≤ ϱ) {N k : ℕ} (hk : k ≤ N) :
    HasSum (dayTransition r ϱ γ N k) 1 := by
  set σ := stopTime r ϱ γ N k with hσ
  have hσ0 : 0 ≤ σ := stopTime_nonneg r ϱ γ N k
  set pM := Real.exp (-((r + ϱ) * σ)) with hpM
  set pZ := Real.exp (-(r * σ)) with hpZ
  have hpM0 : 0 < pM := Real.exp_pos _
  have hpZ0 : 0 < pZ := Real.exp_pos _
  have hpM1 : pM ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hpZ1 : pZ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  set fM : ℕ → ℝ := negBinomialPMF k pM with hfM
  set fZ : ℕ → ℝ := negBinomialPMF ((N - k : ℕ) : ℝ) pZ with hfZ
  have hM : HasSum fM 1 := hasSum_negBinomialPMF_nat hpM0 hpM1 k
  have hZ : HasSum fZ 1 := hasSum_negBinomialPMF_nat hpZ0 hpZ1 (N - k)
  have hM0 : 0 ≤ fM := fun a => negBinomialPMF_nonneg_nat hpM0.le hpM1 k a
  have hZ0 : 0 ≤ fZ := fun a => negBinomialPMF_nonneg_nat hpZ0.le hpZ1 (N - k) a
  have hw : HasSum (fun ab : ℕ × ℕ => fM ab.1 * fZ ab.2) 1 := by
    have := hM.mul hZ (hM.summable.mul_of_nonneg hZ.summable hM0 hZ0)
    simpa using this
  have hw0 : ∀ ab : ℕ × ℕ, 0 ≤ fM ab.1 * fZ ab.2 := fun ab => mul_nonneg (hM0 _) (hZ0 _)
  set h : ℕ → ℕ × ℕ → ℝ := fun x ab =>
    hypergeometricReal ((k + ab.1) + ((N - k) + ab.2)) (k + ab.1) N x with hh
  have hh0 : ∀ x ab, 0 ≤ h x ab := fun x ab => hypergeometricReal_nonneg _ _ _ _
  have hsum1 : ∀ ab, ∑ x ∈ Finset.range (N + 1), h x ab = 1 := fun ab =>
    sum_hypergeometricReal (by omega) (by omega)
  have hzero' : ∀ x ab, N < x → h x ab = 0 := fun x ab hx => hypergeometricReal_of_lt hx
  have hle : ∀ x ab, h x ab ≤ 1 := by
    intro x ab
    by_cases hx : x ∈ Finset.range (N + 1)
    · calc h x ab ≤ ∑ y ∈ Finset.range (N + 1), h y ab :=
            Finset.single_le_sum (fun y _ => hh0 y ab) hx
        _ = 1 := hsum1 ab
    · rw [hzero' x ab (by simpa using hx)]
      exact zero_le_one
  have hsumm : ∀ x, Summable (fun ab : ℕ × ℕ => fM ab.1 * fZ ab.2 * h x ab) := fun x =>
    Summable.of_nonneg_of_le (fun ab => mul_nonneg (hw0 ab) (hh0 x ab))
      (fun ab => mul_le_of_le_one_right (hw0 ab) (hle x ab)) hw.summable
  have hq : ∀ x, dayTransition r ϱ γ N k x = ∑' ab : ℕ × ℕ, fM ab.1 * fZ ab.2 * h x ab :=
    fun x => rfl
  have hz : ∀ x ∉ Finset.range (N + 1), dayTransition r ϱ γ N k x = 0 := by
    intro x hx
    rw [hq]
    simp [hzero' x _ (by simpa using hx)]
  have hfin : HasSum (dayTransition r ϱ γ N k)
      (∑ x ∈ Finset.range (N + 1), dayTransition r ϱ γ N k x) := hasSum_sum_of_ne_finset_zero hz
  convert hfin using 1
  rw [Finset.sum_congr rfl fun x _ => hq x, ← Summable.tsum_finsetSum fun x _ => hsumm x]
  have hs : ∀ ab : ℕ × ℕ, ∑ x ∈ Finset.range (N + 1), fM ab.1 * fZ ab.2 * h x ab =
      fM ab.1 * fZ ab.2 := by
    intro ab
    rw [← Finset.mul_sum, hsum1, mul_one]
  simp_rw [hs]
  exact hw.tsum_eq.symm

/-- At time `0` the expected size is `N`. -/
theorem meanSize_zero (r ϱ : ℝ) (N k : ℕ) : meanSize r ϱ N k 0 = N := by
  simp [meanSize]

/-- **Without selection the stopping time is `log γ / r`** (derived here): for `r > 0`, `γ > 1`
and `N > 0`, the expected size `N e^{r t}` first reaches `γ N` at `t = log γ / r`, whatever the
number `k` of the individuals that reproduce at the rate `r + 0`. -/
theorem stopTime_zero_selection {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ) {N : ℕ} (hN : 0 < N)
    (k : ℕ) : stopTime r 0 γ N k = Real.log γ / r := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hset : {t : ℝ | 0 ≤ t ∧ γ * N ≤ meanSize r 0 N k t} = Ici (Real.log γ / r) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, meanSize, add_zero]
    have : (k : ℝ) * Real.exp (r * t) + ((N : ℝ) - k) * Real.exp (r * t) =
        N * Real.exp (r * t) := by ring
    rw [this]
    constructor
    · rintro ⟨_, h⟩
      have h1 : γ ≤ Real.exp (r * t) := by
        have := (mul_le_mul_iff_of_pos_right hN').1 (by linarith : γ * N ≤ Real.exp (r * t) * N)
        exact this
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_exp] at h2
      rw [div_le_iff₀ hr]
      linarith
    · intro h
      have h0 : 0 ≤ t := le_trans (div_nonneg hlog.le hr.le) h
      refine ⟨h0, ?_⟩
      have h1 : Real.log γ ≤ r * t := by rwa [div_le_iff₀ hr, mul_comm] at h
      have h2 : γ ≤ Real.exp (r * t) := by
        have := Real.exp_le_exp.2 h1
        rwa [Real.exp_log (by linarith)] at this
      nlinarith
  unfold stopTime
  rw [hset, csInf_Ici]

end Domains.Biology.PopulationGenetics.SerialTransferSelection
