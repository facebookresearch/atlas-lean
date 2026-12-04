/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The two-type birth–death model of mutant growth

Cheek and Antal's two-type model: wildtype cells form a linear birth–death process `A(t)` with
birth rate `αA` and death rate `βA`, started from `A₀` cells. Mutations occur as a Cox process
`K(t)` with intensity `ν A(t)`, at times `T_i`, and the `i`-th mutation founds a clone `Y_i`, a
linear birth–death process with birth rate `αB`, death rate `βB` and `Y_i(0) = 1`, independent of
everything else. The mutant population is `B(t) = ∑_{i=1}^{K(t)} Y_i(t - T_i)`, and
`λA = αA - βA`, `λB = αB - βB` are the fitnesses of the two types.

## The construction

All processes are deterministic functions of one noise `ω : Noise` with law `noiseLaw`:

* the wildtype cells are the cell forest of `Domains.Biology.CancerGenomics.BirthDeathTumourTree`
  with `A₀` founders, division rate `αA` and death rate `βA`, driven by `ω.1`, and `A(t)` is its
  number of living cells (`wildSize`);
* the mutation clock is the counting process `PoissonProcess.count` of the gaps
  `-log (ω.2.1 k)` (`clockGap`), evaluated at the cumulative intensity
  `Λ(t) = ν ∫₀ᵗ A(s) ds` (`cumIntensity`); this is `K(t)` (`mutationCount`), and
  `T_i = inf {t ≥ 0 : K(t) = i}` (`mutationTime`);
* the clone of the `i`-th mutation is the one-founder cell forest driven by `ω.2.2 i`, with
  division rate `αB` and death rate `βB` (`cloneSize`), and `B(t)` is `mutantSize`;
* `τ_n = inf {t ≥ 0 : A(t) ≥ n}` and `σ_n = inf {t ≥ 0 : A(t) + B(t) ≥ n}` are
  `wildHittingTime` and `totalHittingTime`, and `W` and `V` are the limits of
  `e^{-λA t} A(t)` and `e^{-λB t} B(t)` (`wildLimit`, `mutantLimit`);
* `wildLimitLaw p A₀` is the `A₀`-fold convolution of the image of `Bernoulli(p) ⊗ Exp(p)`
  under `(χ, ψ) ↦ χ ψ`.

## Main results

* `tendsto_inv_mul_mutantSize_wildHittingTime`,
  `tendsto_inv_mul_log_mul_mutantSize_wildHittingTime` and
  `tendsto_rpow_mul_mutantSize_wildHittingTime`: along one sample path with `W > 0`, if
  `e^{-λA t} A(t) → W`, `τ_n → ∞` and `A(τ_n) = n` for all large `n`, then each limit of the
  large-time trichotomy for `B(t)` gives the corresponding limit of `B(τ_n)`; the logarithmic and
  polynomial cases also use `λA > 0`.
* `tendsto_inv_mul_mutantSize_totalHittingTime`,
  `tendsto_log_mul_sub_mutantSize_totalHittingTime` and
  `tendsto_rpow_mul_sub_mutantSize_totalHittingTime`: the same for `B(σ_n)`, when
  `e^{-λA t} A(t) → W`, `σ_n → ∞` and `A(σ_n) + B(σ_n) = n` for all large `n`; the first case
  uses `W > 0`, `λB < λA` and `ν > 0`, the second `W > 0` and `ν > 0`, and the third
  `0 < λA < λB` and `V > 0`.
* `totalHittingTime_le_wildHittingTime`: `σ_n ≤ τ_n` whenever `A` reaches `n`.
* `mutationCount_eq`: `K(t) = k` when `Λ(t)` lies between the `k`-th and `(k + 1)`-th arrival
  times of the clock.
* `wildLimitFactorLaw_eq`, `wildLimitFactorLaw_singleton_zero`: for `p > 0` the law of
  `χ ψ` is `(1 - p) δ₀ + p Exp(p)`, with mass `1 - p` at `0`;
  `isProbabilityMeasure_wildLimitLaw`: for `0 < p ≤ 1` the law of `W` is a probability measure.

The almost-sure limits themselves are stated in
`WantedExt.Biology.CancerGenomics.TwoTypeBirthDeathWanted`.

## Conventions

The definitions are total. The integral defining `Λ(t)` is the Bochner interval integral, `0` for
a non-integrable path; infima of empty sets are `0`; `W` and `V` are `limUnder` values, which are
unspecified when the limit does not exist. When `αB + βB = 0` a clone keeps its single cell
forever.

## References

* D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
  arXiv:1710.09783v2, Section 2 (model), Section 3 (Eq. (1), Remark 3.1, Theorem 3.2,
  Corollaries 3.3 and 3.4) and Section 9 (proofs of the corollaries); published in Ann. Appl.
  Probab. 28 (2018), 3922–3947, <https://doi.org/10.1214/18-AAP1413>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped unitInterval NNReal ENNReal

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath

/-- **Noise of the two-type model.** A noise `ω` has three parts: the noise `ω.1` of the wildtype
cell forest of `BirthDeathTumourTree`, the uniform coordinates `ω.2.1 k` of the mutation clock,
and the noise `ω.2.2 i` of the cell forest of the clone founded by the `i`-th mutation.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
abbrev Noise :=
  BirthDeathTumourTree.Noise × (ℕ → I) × (ℕ → BirthDeathTumourTree.Noise)

/-- **Law of the noise.** The product of `BirthDeathTumourTree.noiseLaw 0` (wildtype forest),
the infinite product of uniform laws on `[0, 1]` (clock coordinates) and the infinite product of
copies of `BirthDeathTumourTree.noiseLaw 0` (clone forests).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def noiseLaw : Measure Noise :=
  (BirthDeathTumourTree.noiseLaw 0).prod
    ((Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
      (Measure.infinitePi fun _ : ℕ ↦ BirthDeathTumourTree.noiseLaw 0))

instance : IsProbabilityMeasure noiseLaw := by
  unfold noiseLaw
  infer_instance

/-- **Wildtype population size.** `A(t)` is `popSize A₀ αA βA t ω.1`, the number of cells alive
at time `t` in the cell forest of `BirthDeathTumourTree` with `A₀` founders, division rate `αA`
and death rate `βA`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def wildSize (A₀ : ℕ) (αA βA t : ℝ) (ω : Noise) : ℕ :=
  BirthDeathTumourTree.popSize A₀ αA βA t ω.1

/-- **Cumulative mutation intensity.** `Λ(t) = ν ∫₀ᵗ A(s) ds`, with the Bochner interval integral
(`0` when `s ↦ A(s)` is not integrable on the interval).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def cumIntensity (A₀ : ℕ) (αA βA ν t : ℝ) (ω : Noise) : ℝ :=
  ν * ∫ s in (0 : ℝ)..t, (wildSize A₀ αA βA s ω : ℝ)

/-- **Gaps of the mutation clock.** The `k`-th gap is `-log U_k` for the clock coordinate
`U_k = ω.2.1 k` (with `log 0 = 0`).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def clockGap (k : ℕ) (ω : Noise) : ℝ :=
  -Real.log (ω.2.1 k : ℝ)

/-- **Number of mutations.** `K(t)` is the number `PoissonProcess.count clockGap Λ ω` of arrival
times of the clock with gaps `clockGap` that are at most `Λ = max (Λ(t)) 0`, where `Λ(t)` is
`cumIntensity`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def mutationCount (A₀ : ℕ) (αA βA ν t : ℝ) (ω : Noise) : ℕ :=
  PoissonProcess.count clockGap (cumIntensity A₀ αA βA ν t ω).toNNReal ω

/-- **Mutation times.** `T_i = inf {t ≥ 0 : K(t) = i}` (`0` if `K` never equals `i`).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def mutationTime (A₀ : ℕ) (αA βA ν : ℝ) (i : ℕ) (ω : Noise) : ℝ :=
  sInf {t | 0 ≤ t ∧ mutationCount A₀ αA βA ν t ω = i}

/-- **Clone size.** `Y(s)` is `popSize 1 αB βB s ω'`, the number of cells alive at time `s` in the
one-founder cell forest of `BirthDeathTumourTree` with division rate `αB` and death rate `βB`
driven by `ω'`; when `αB + βB = 0` it is `1`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def cloneSize (αB βB s : ℝ) (ω' : BirthDeathTumourTree.Noise) : ℕ :=
  if αB + βB = 0 then 1 else BirthDeathTumourTree.popSize 1 αB βB s ω'

/-- **Mutant population size.** `B(t) = ∑_{i=1}^{K(t)} Y_i(t - T_i)`, where `Y_i` is
`cloneSize αB βB` driven by the clone noise `ω.2.2 i`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def mutantSize (A₀ : ℕ) (αA βA αB βB ν t : ℝ) (ω : Noise) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (mutationCount A₀ αA βA ν t ω),
    cloneSize αB βB (t - mutationTime A₀ αA βA ν i ω) (ω.2.2 i)

/-- **Wildtype hitting times.** `τ_n = inf {t ≥ 0 : A(t) ≥ n}` (`0` if `A` never reaches `n`).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def wildHittingTime (A₀ : ℕ) (αA βA : ℝ) (n : ℕ) (ω : Noise) : ℝ :=
  sInf {t | 0 ≤ t ∧ n ≤ wildSize A₀ αA βA t ω}

/-- **Total hitting times.** `σ_n = inf {t ≥ 0 : A(t) + B(t) ≥ n}` (`0` if `A + B` never reaches
`n`).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
noncomputable def totalHittingTime (A₀ : ℕ) (αA βA αB βB ν : ℝ) (n : ℕ) (ω : Noise) : ℝ :=
  sInf {t | 0 ≤ t ∧ n ≤ wildSize A₀ αA βA t ω + mutantSize A₀ αA βA αB βB ν t ω}

/-- **Wildtype limit.** `W = lim_{t → ∞} e^{-(αA - βA) t} A(t)`, as `limUnder` (unspecified when
the limit does not exist).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Eq. (1). -/
noncomputable def wildLimit (A₀ : ℕ) (αA βA : ℝ) (ω : Noise) : ℝ :=
  limUnder atTop fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω

/-- **Mutant limit.** `V = lim_{t → ∞} e^{-(αB - βB) t} B(t)`, as `limUnder` (unspecified when
the limit does not exist).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Theorem 3.2. -/
noncomputable def mutantLimit (A₀ : ℕ) (αA βA αB βB ν : ℝ) (ω : Noise) : ℝ :=
  limUnder atTop fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω

/-- **Bernoulli law on the reals.** `Bernoulli(p) = (1 - p) δ₀ + p δ₁`, with the weights taken
through `ENNReal.ofReal` (so negative weights become `0`).

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
noncomputable def bernoulliLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- **Law of one summand of the wildtype limit.** The image of `Bernoulli(p) ⊗ Exp(p)` under
`(χ, ψ) ↦ χ ψ`, where `Exp(p)` is `expMeasure p`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
noncomputable def wildLimitFactorLaw (p : ℝ) : Measure ℝ :=
  ((bernoulliLaw p).prod (expMeasure p)).map fun x ↦ x.1 * x.2

/-- **Law of the wildtype limit.** `wildLimitLaw p n` is the `n`-fold convolution of
`wildLimitFactorLaw p`; for `n = 0` it is `δ₀`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
noncomputable def wildLimitLaw (p : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => Measure.conv (wildLimitLaw p n) (wildLimitFactorLaw p)

/-- **The clock gaps are nonnegative.** Every gap `-log U_k` of the mutation clock is
nonnegative, as `U_k ∈ [0, 1]`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
theorem clockGap_nonneg (k : ℕ) (ω : Noise) : 0 ≤ clockGap k ω :=
  neg_nonneg.2 (Real.log_nonpos (ω.2.1 k).2.1 (ω.2.1 k).2.2)

/-- **Counting mutations between clock arrivals.** If the cumulative intensity `Λ(t)` satisfies
`S_k ≤ Λ(t) < S_(k+1)` for the arrival times `S_k = PoissonProcess.arrivalTime clockGap k ω` of
the mutation clock, then `K(t) = k`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
theorem mutationCount_eq {A₀ : ℕ} {αA βA ν t : ℝ} {ω : Noise} {k : ℕ}
    (hk : PoissonProcess.arrivalTime clockGap k ω ≤ cumIntensity A₀ αA βA ν t ω)
    (hk' : cumIntensity A₀ αA βA ν t ω < PoissonProcess.arrivalTime clockGap (k + 1) ω) :
    mutationCount A₀ αA βA ν t ω = k := by
  have hmono := PoissonProcess.arrivalTime_mono clockGap ω (clockGap_nonneg · ω)
  have h0 : 0 ≤ cumIntensity A₀ αA βA ν t ω := by
    have := hmono (Nat.zero_le k)
    simp only [PoissonProcess.arrivalTime_zero] at this
    linarith
  unfold mutationCount
  exact PoissonProcess.count_of_gap clockGap _ ω (clockGap_nonneg · ω) k
    ⟨by rwa [Real.coe_toNNReal _ h0], by rwa [Real.coe_toNNReal _ h0]⟩

/-- **Total size is reached no later than wildtype size.** If `A(t) ≥ n` for some `t ≥ 0`, then
`σ_n ≤ τ_n`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 2. -/
theorem totalHittingTime_le_wildHittingTime {A₀ : ℕ} {αA βA αB βB ν : ℝ} {n : ℕ} {ω : Noise}
    (h : ∃ t, 0 ≤ t ∧ n ≤ wildSize A₀ αA βA t ω) :
    totalHittingTime A₀ αA βA αB βB ν n ω ≤ wildHittingTime A₀ αA βA n ω :=
  csInf_le_csInf ⟨0, fun _ ht ↦ ht.1⟩ h fun _ ht ↦ ⟨ht.1, le_add_right ht.2⟩

/-- **Mixture form of the summand law.** For `p > 0`, the law of `χ ψ` with
independent `χ ~ Bernoulli(p)` and `ψ ~ Exp(p)` is `(1 - p) δ₀ + p Exp(p)`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
theorem wildLimitFactorLaw_eq {p : ℝ} (hp : 0 < p) :
    wildLimitFactorLaw p =
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • expMeasure p := by
  have := isProbabilityMeasure_expMeasure hp
  have hm : Measurable fun x : ℝ × ℝ ↦ x.1 * x.2 := measurable_fst.mul measurable_snd
  have h0 : ((fun x : ℝ × ℝ ↦ x.1 * x.2) ∘ Prod.mk (0 : ℝ)) = fun _ ↦ 0 := by
    funext x
    simp
  have h1 : ((fun x : ℝ × ℝ ↦ x.1 * x.2) ∘ Prod.mk (1 : ℝ)) = id := by
    funext x
    simp
  unfold wildLimitFactorLaw bernoulliLaw
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
    Measure.dirac_prod, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_map hm measurable_prodMk_left, Measure.map_map hm measurable_prodMk_left, h0, h1,
    Measure.map_const, Measure.map_id, measure_univ, one_smul]
  all_goals exact hm.aemeasurable

/-- **The atom of one summand of the wildtype limit.** For `p > 0`, the law of `χ ψ` with
independent `χ ~ Bernoulli(p)` and `ψ ~ Exp(p)` gives mass `1 - p` to `0`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
theorem wildLimitFactorLaw_singleton_zero {p : ℝ} (hp : 0 < p) :
    wildLimitFactorLaw p {0} = ENNReal.ofReal (1 - p) := by
  have hE : expMeasure p {0} = 0 := by
    simp only [expMeasure, gammaMeasure]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  simp [wildLimitFactorLaw_eq hp, hE]

/-- **The Bernoulli law is a probability measure.** For `0 ≤ p ≤ 1`, `(1 - p) δ₀ + p δ₁` is a
probability measure.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
theorem isProbabilityMeasure_bernoulliLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliLaw p) := by
  refine ⟨?_⟩
  simp only [bernoulliLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- **The law of the wildtype limit is a probability measure.** For `0 < p ≤ 1` and every `n`,
the law of `∑_{i=1}^{n} χ_i ψ_i` with independent `χ_i ~ Bernoulli(p)` and `ψ_i ~ Exp(p)` is a
probability measure.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, after Eq. (1). -/
theorem isProbabilityMeasure_wildLimitLaw {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    IsProbabilityMeasure (wildLimitLaw p n) := by
  have := isProbabilityMeasure_expMeasure hp0
  have := isProbabilityMeasure_bernoulliLaw hp0.le hp1
  have : IsProbabilityMeasure (wildLimitFactorLaw p) := by
    unfold wildLimitFactorLaw
    infer_instance
  induction n with
  | zero =>
    simp only [wildLimitLaw]
    infer_instance
  | succ n ih =>
    simp only [wildLimitLaw]
    infer_instance

section Transfer

variable {a b : ℝ → ℝ} {l W : ℝ}

private lemma exp_neg_mul_mul_exp (l x : ℝ) : Real.exp (-l * x) * Real.exp (l * x) = 1 := by
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

private lemma tendsto_exp_div {τ : ℕ → ℝ} (hW : W ≠ 0)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hτ : Tendsto τ atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, a (τ n) = n) :
    Tendsto (fun n : ℕ ↦ Real.exp (l * τ n) / n) atTop (𝓝 W⁻¹) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-l * τ n) * n) atTop (𝓝 W) := by
    refine (ha.comp hτ).congr' ?_
    filter_upwards [hhit] with n hn
    simp only [Function.comp_apply, hn]
  refine (h1.inv₀ hW).congr' ?_
  filter_upwards with n
  rw [neg_mul, Real.exp_neg, mul_inv, inv_inv, div_eq_mul_inv]

private lemma tendsto_div_log {τ : ℕ → ℝ} (hl : l ≠ 0) (hW : 0 < W)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hτ : Tendsto τ atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, a (τ n) = n) :
    Tendsto (fun n : ℕ ↦ τ n / Real.log n) atTop (𝓝 l⁻¹) := by
  have he := tendsto_exp_div hW.ne' ha hτ hhit
  have hlog : Tendsto (fun n : ℕ ↦ l * τ n - Real.log n) atTop (𝓝 (Real.log W⁻¹)) := by
    refine ((Real.continuousAt_log (inv_ne_zero hW.ne')).tendsto.comp he).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Function.comp_apply]
    rw [Real.log_div (Real.exp_pos _).ne' hn', Real.log_exp]
  have hL : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ ((l * τ n - Real.log n) / Real.log n + 1) / l) atTop
      (𝓝 ((0 + 1) / l)) :=
    ((hlog.div_atTop hL).add tendsto_const_nhds).div_const l
  rw [zero_add, one_div] at h1
  refine h1.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have hn' := hn.ne'
  field_simp
  ring

private lemma tendsto_inv_mul_hit {τ : ℕ → ℝ} {c : ℝ} (hW : W ≠ 0)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hτ : Tendsto τ atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, a (τ n) = n)
    (hb : Tendsto (fun t ↦ Real.exp (-l * t) * b t) atTop (𝓝 (c * W))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * b (τ n)) atTop (𝓝 c) := by
  have h := (hb.comp hτ).mul (tendsto_exp_div hW ha hτ hhit)
  rw [mul_assoc, mul_inv_cancel₀ hW, mul_one] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  calc Real.exp (-l * τ n) * b (τ n) * (Real.exp (l * τ n) / n)
      = (Real.exp (-l * τ n) * Real.exp (l * τ n)) * ((n : ℝ)⁻¹ * b (τ n)) := by ring
    _ = (n : ℝ)⁻¹ * b (τ n) := by rw [exp_neg_mul_mul_exp, one_mul]

private lemma tendsto_inv_mul_log_hit {τ : ℕ → ℝ} {ν : ℝ} (hl : l ≠ 0) (hW : 0 < W)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hτ : Tendsto τ atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, a (τ n) = n)
    (hb : Tendsto (fun t ↦ t⁻¹ * Real.exp (-l * t) * b t) atTop (𝓝 (ν * W))) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log n)⁻¹ * b (τ n)) atTop (𝓝 (ν / l)) := by
  have h := ((hb.comp hτ).mul (tendsto_exp_div hW.ne' ha hτ hhit)).mul
    (tendsto_div_log hl hW ha hτ hhit)
  have hW' := hW.ne'
  have hv : ν * W * W⁻¹ * l⁻¹ = ν / l := by
    field_simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [hτ.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  calc (τ n)⁻¹ * Real.exp (-l * τ n) * b (τ n) * (Real.exp (l * τ n) / n) * (τ n / Real.log n)
      = (Real.exp (-l * τ n) * Real.exp (l * τ n)) * ((τ n)⁻¹ * τ n) *
          (((n : ℝ) * Real.log n)⁻¹ * b (τ n)) := by ring
    _ = ((n : ℝ) * Real.log n)⁻¹ * b (τ n) := by
      rw [exp_neg_mul_mul_exp, inv_mul_cancel₀ hn.ne', one_mul, one_mul]

private lemma tendsto_rpow_mul_hit {τ : ℕ → ℝ} {m V : ℝ} (hl : l ≠ 0) (hW : W ≠ 0)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hτ : Tendsto τ atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, a (τ n) = n)
    (hb : Tendsto (fun t ↦ Real.exp (-m * t) * b t) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(m / l)) * b (τ n)) atTop (𝓝 (V * W ^ (-(m / l)))) := by
  have h := (hb.comp hτ).mul
    ((tendsto_exp_div hW ha hτ hhit).rpow_const (p := m / l) (Or.inl (inv_ne_zero hW)))
  rw [← Real.rpow_neg_eq_inv_rpow] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  have hexp : l * τ n * (m / l) = m * τ n := by
    field_simp
  rw [Real.div_rpow (Real.exp_pos _).le (Nat.cast_nonneg n), ← Real.exp_mul, hexp,
    Real.rpow_neg (Nat.cast_nonneg n)]
  calc Real.exp (-m * τ n) * b (τ n) * (Real.exp (m * τ n) / (n : ℝ) ^ (m / l))
      = (Real.exp (-m * τ n) * Real.exp (m * τ n)) * (((n : ℝ) ^ (m / l))⁻¹ * b (τ n)) := by
        ring
    _ = ((n : ℝ) ^ (m / l))⁻¹ * b (τ n) := by rw [exp_neg_mul_mul_exp, one_mul]

private lemma tendsto_exp_mul_total {sg : ℕ → ℝ} {k x y : ℝ}
    (ha : Tendsto (fun t ↦ Real.exp (-k * t) * a t) atTop (𝓝 x))
    (hb : Tendsto (fun t ↦ Real.exp (-k * t) * b t) atTop (𝓝 y)) (hsg : Tendsto sg atTop atTop)
    (hsum : ∀ᶠ n : ℕ in atTop, a (sg n) + b (sg n) = n) :
    Tendsto (fun n : ℕ ↦ Real.exp (-k * sg n) * n) atTop (𝓝 (x + y)) := by
  refine ((ha.comp hsg).add (hb.comp hsg)).congr' ?_
  filter_upwards [hsum] with n hn
  simp only [Function.comp_apply, ← hn]
  ring

private lemma tendsto_inv_mul_total {sg : ℕ → ℝ} {c : ℝ} (hc : 0 < 1 + c) (hW : 0 < W)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hsg : Tendsto sg atTop atTop)
    (hsum : ∀ᶠ n : ℕ in atTop, a (sg n) + b (sg n) = n)
    (hb : Tendsto (fun t ↦ Real.exp (-l * t) * b t) atTop (𝓝 (c * W))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * b (sg n)) atTop (𝓝 (c / (1 + c))) := by
  have hS := tendsto_exp_mul_total ha hb hsg hsum
  have hne : W + c * W ≠ 0 := by
    have : 0 < (1 + c) * W := mul_pos hc hW
    linarith
  have h := (hb.comp hsg).div hS hne
  have hW' := hW.ne'
  have hc' := hc.ne'
  have hv : c * W / (W + c * W) = c / (1 + c) := by
    rw [show W + c * W = (1 + c) * W by ring, mul_div_mul_right _ _ hW']
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply, Function.comp_apply]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne', div_eq_inv_mul]

private lemma tendsto_log_mul_total {sg : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν) (hW : 0 < W)
    (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W)) (hsg : Tendsto sg atTop atTop)
    (hsum : ∀ᶠ n : ℕ in atTop, a (sg n) + b (sg n) = n)
    (hb : Tendsto (fun t ↦ t⁻¹ * Real.exp (-l * t) * b t) atTop (𝓝 (ν * W))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n * (n - b (sg n))) atTop (𝓝 (l / ν)) := by
  have hνW : 0 < ν * W := mul_pos hν hW
  have hinv : Tendsto (fun n ↦ (sg n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsg
  have hQ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (sg n)⁻¹ * Real.exp (-l * sg n)) atTop
      (𝓝 (ν * W)) := by
    have := (hinv.mul (ha.comp hsg)).add (hb.comp hsg)
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hsum] with n hn
    simp only [Function.comp_apply]
    rw [← hn]
    ring
  have hlogQ : Tendsto (fun n : ℕ ↦ Real.log n - Real.log (sg n) - l * sg n) atTop
      (𝓝 (Real.log (ν * W))) := by
    refine ((Real.continuousAt_log hνW.ne').tendsto.comp hQ).congr' ?_
    filter_upwards [hsg.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hs hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [Function.comp_apply]
    rw [Real.log_mul (mul_ne_zero hn' (inv_ne_zero hs.ne')) (Real.exp_pos _).ne',
      Real.log_mul hn' (inv_ne_zero hs.ne'), Real.log_inv, Real.log_exp]
    ring
  have hls : Tendsto (fun n : ℕ ↦ Real.log (sg n) / sg n) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hsg).congr' ?_
    filter_upwards with n
    simp
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / sg n) atTop (𝓝 l) := by
    have := ((hlogQ.div_atTop hsg).add hls).add_const l
    rw [zero_add, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hsg.eventually_gt_atTop 0] with n hs
    have hs' := hs.ne'
    field_simp
    ring
  have h := ((ha.comp hsg).div hQ hνW.ne').mul hlog
  have hW' := hW.ne'
  have hν' := hν.ne'
  have hv : W / (ν * W) * l = l / ν := by
    field_simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [hsg.eventually_gt_atTop 0, eventually_ge_atTop 1, hsum] with n hs hn hab
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs' := hs.ne'
  have hsub : (n : ℝ) - b (sg n) = a (sg n) := by
    rw [← hab]
    ring
  simp only [Pi.div_apply, Function.comp_apply]
  rw [hsub]
  field_simp

private lemma tendsto_rpow_mul_total {sg : ℕ → ℝ} {m V : ℝ} (hl : 0 < l) (hlm : l < m)
    (hV : 0 < V) (ha : Tendsto (fun t ↦ Real.exp (-l * t) * a t) atTop (𝓝 W))
    (hsg : Tendsto sg atTop atTop) (hsum : ∀ᶠ n : ℕ in atTop, a (sg n) + b (sg n) = n)
    (hb : Tendsto (fun t ↦ Real.exp (-m * t) * b t) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(l / m)) * (n - b (sg n))) atTop
      (𝓝 (V ^ (-(l / m)) * W)) := by
  have hm : m ≠ 0 := by linarith
  have ha' : Tendsto (fun t ↦ Real.exp (-m * t) * a t) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hlm))).mul ha
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards with t
    simp only [Function.comp_apply, id]
    rw [← mul_assoc, ← Real.exp_add, show -((m - l) * t) + -l * t = -m * t by ring]
  have hS := tendsto_exp_mul_total ha' hb hsg hsum
  rw [zero_add] at hS
  have h := (ha.comp hsg).mul
    ((hS.inv₀ hV.ne').rpow_const (p := l / m) (Or.inl (inv_ne_zero hV.ne')))
  rw [← Real.rpow_neg_eq_inv_rpow, mul_comm W] at h
  refine h.congr' ?_
  filter_upwards [hsum] with n hab
  have hsub : (n : ℝ) - b (sg n) = a (sg n) := by
    rw [← hab]
    ring
  simp only [Function.comp_apply]
  have hexp : -(-m * sg n) * (l / m) = l * sg n := by
    field_simp
  rw [hsub, mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.exp_neg, ← Real.exp_mul,
    hexp, Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
  calc Real.exp (-l * sg n) * a (sg n) * (Real.exp (l * sg n) * (n : ℝ) ^ (-(l / m)))
      = (Real.exp (-l * sg n) * Real.exp (l * sg n)) * ((n : ℝ) ^ (-(l / m)) * a (sg n)) := by ring
    _ = (n : ℝ) ^ (-(l / m)) * a (sg n) := by rw [exp_neg_mul_mul_exp, one_mul]

end Transfer

variable {A₀ : ℕ} {αA βA αB βB ν : ℝ} {ω : Noise}

/-- **Fixed wildtype size from large time, less fit mutants.** Fix a sample path `ω` with
`W = wildLimit A₀ αA βA ω > 0`, along which `e^{-λA t} A(t) → W` as `t → ∞`, `τ_n → ∞` and
`A(τ_n) = n` for all large `n` (`λA = αA - βA`, `λB = αB - βB`). If
`e^{-λA t} B(t) → ν W / (λA - λB)`, then `n⁻¹ B(τ_n) → ν / (λA - λB)`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Corollary 3.3, part 1, from Theorem 3.2, part 1, and Eq. (1);
Section 9 (proofs of the corollaries). -/
theorem tendsto_inv_mul_mutantSize_wildHittingTime (hW : 0 < wildLimit A₀ αA βA ω)
    (hA : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω) atTop
      (𝓝 (wildLimit A₀ αA βA ω)))
    (hτ : Tendsto (fun n : ℕ ↦ wildHittingTime A₀ αA βA n ω) atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, wildSize A₀ αA βA (wildHittingTime A₀ αA βA n ω) ω = n)
    (hB : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
      (𝓝 (ν / ((αA - βA) - (αB - βB)) * wildLimit A₀ αA βA ω))) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
      atTop (𝓝 (ν / ((αA - βA) - (αB - βB)))) :=
  tendsto_inv_mul_hit (a := fun t ↦ (wildSize A₀ αA βA t ω : ℝ))
    (b := fun t ↦ (mutantSize A₀ αA βA αB βB ν t ω : ℝ)) hW.ne' hA hτ
    (hhit.mono fun n hn ↦ by exact_mod_cast hn) hB

/-- **Fixed wildtype size from large time, neutral mutants.** Fix a sample path `ω` with
`W = wildLimit A₀ αA βA ω > 0`, along which `e^{-λA t} A(t) → W` as `t → ∞`, `τ_n → ∞` and
`A(τ_n) = n` for all large `n`, where `λA = αA - βA > 0`. If `t⁻¹ e^{-λA t} B(t) → ν W`, then
`(n log n)⁻¹ B(τ_n) → ν / λA`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Corollary 3.3, part 2, from Theorem 3.2, part 2, and Eq. (1);
Section 9 (proofs of the corollaries). -/
theorem tendsto_inv_mul_log_mul_mutantSize_wildHittingTime (hlA : 0 < αA - βA)
    (hW : 0 < wildLimit A₀ αA βA ω)
    (hA : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω) atTop
      (𝓝 (wildLimit A₀ αA βA ω)))
    (hτ : Tendsto (fun n : ℕ ↦ wildHittingTime A₀ αA βA n ω) atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, wildSize A₀ αA βA (wildHittingTime A₀ αA βA n ω) ω = n)
    (hB : Tendsto (fun t ↦ t⁻¹ * Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω)
      atTop (𝓝 (ν * wildLimit A₀ αA βA ω))) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log n)⁻¹ *
        mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
      atTop (𝓝 (ν / (αA - βA))) :=
  tendsto_inv_mul_log_hit (a := fun t ↦ (wildSize A₀ αA βA t ω : ℝ))
    (b := fun t ↦ (mutantSize A₀ αA βA αB βB ν t ω : ℝ)) hlA.ne' hW hA hτ
    (hhit.mono fun n hn ↦ by exact_mod_cast hn) hB

/-- **Fixed wildtype size from large time, fitter mutants.** Fix a sample path `ω` with
`W = wildLimit A₀ αA βA ω > 0`, along which `e^{-λA t} A(t) → W` as `t → ∞`, `τ_n → ∞` and
`A(τ_n) = n` for all large `n`, where `λA = αA - βA > 0` and `λB = αB - βB`. If
`e^{-λB t} B(t) → V = mutantLimit A₀ αA βA αB βB ν ω`, then
`n^{-λB/λA} B(τ_n) → V W^{-λB/λA}`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Corollary 3.3, part 3, from Theorem 3.2, part 3, and Eq. (1);
Section 9 (proofs of the corollaries). -/
theorem tendsto_rpow_mul_mutantSize_wildHittingTime (hlA : 0 < αA - βA)
    (hW : 0 < wildLimit A₀ αA βA ω)
    (hA : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω) atTop
      (𝓝 (wildLimit A₀ αA βA ω)))
    (hτ : Tendsto (fun n : ℕ ↦ wildHittingTime A₀ αA βA n ω) atTop atTop)
    (hhit : ∀ᶠ n : ℕ in atTop, wildSize A₀ αA βA (wildHittingTime A₀ αA βA n ω) ω = n)
    (hB : Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
      (𝓝 (mutantLimit A₀ αA βA αB βB ν ω))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((αB - βB) / (αA - βA))) *
        mutantSize A₀ αA βA αB βB ν (wildHittingTime A₀ αA βA n ω) ω)
      atTop (𝓝 (mutantLimit A₀ αA βA αB βB ν ω *
        wildLimit A₀ αA βA ω ^ (-((αB - βB) / (αA - βA))))) :=
  tendsto_rpow_mul_hit (a := fun t ↦ (wildSize A₀ αA βA t ω : ℝ))
    (b := fun t ↦ (mutantSize A₀ αA βA αB βB ν t ω : ℝ)) hlA.ne' hW.ne' hA hτ
    (hhit.mono fun n hn ↦ by exact_mod_cast hn) hB

/-- **Fixed total size from large time, less fit mutants.** Fix a sample path `ω` with
`W = wildLimit A₀ αA βA ω > 0`, along which `e^{-λA t} A(t) → W` as `t → ∞`, `σ_n → ∞` and
`A(σ_n) + B(σ_n) = n` for all large `n`, where `λB = αB - βB < λA = αA - βA` and `ν > 0`. If
`e^{-λA t} B(t) → ν W / (λA - λB)`, then `n⁻¹ B(σ_n) → ν / (λA - λB + ν)`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Corollary 3.4, part 1, from Theorem 3.2, part 1, and Eq. (1);
Section 9 (proofs of the corollaries). -/
theorem tendsto_inv_mul_mutantSize_totalHittingTime (hlt : αB - βB < αA - βA) (hν : 0 < ν)
    (hW : 0 < wildLimit A₀ αA βA ω)
    (hA : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω) atTop
      (𝓝 (wildLimit A₀ αA βA ω)))
    (hsg : Tendsto (fun n : ℕ ↦ totalHittingTime A₀ αA βA αB βB ν n ω) atTop atTop)
    (hsum : ∀ᶠ n : ℕ in atTop,
      wildSize A₀ αA βA (totalHittingTime A₀ αA βA αB βB ν n ω) ω +
        mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω = n)
    (hB : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
      (𝓝 (ν / ((αA - βA) - (αB - βB)) * wildLimit A₀ αA βA ω))) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω)
      atTop (𝓝 (ν / ((αA - βA) - (αB - βB) + ν))) := by
  have hd : 0 < (αA - βA) - (αB - βB) := sub_pos.2 hlt
  have hc : 0 < 1 + ν / ((αA - βA) - (αB - βB)) := by positivity
  have h := tendsto_inv_mul_total (a := fun t ↦ (wildSize A₀ αA βA t ω : ℝ))
    (b := fun t ↦ (mutantSize A₀ αA βA αB βB ν t ω : ℝ)) hc hW hA hsg
    (hsum.mono fun n hn ↦ by exact_mod_cast hn) hB
  have hv : ν / ((αA - βA) - (αB - βB)) / (1 + ν / ((αA - βA) - (αB - βB))) =
      ν / ((αA - βA) - (αB - βB) + ν) := by
    have hd' := hd.ne'
    have hs : (αA - βA) - (αB - βB) + ν ≠ 0 := by linarith
    field_simp
  rwa [hv] at h

/-- **Fixed total size from large time, neutral mutants.** Fix a sample path `ω` with
`W = wildLimit A₀ αA βA ω > 0`, along which `e^{-λA t} A(t) → W` as `t → ∞`, `σ_n → ∞` and
`A(σ_n) + B(σ_n) = n` for all large `n`, where `λA = αA - βA` and `ν > 0`. If
`t⁻¹ e^{-λA t} B(t) → ν W`, then `n⁻¹ log(n) (n - B(σ_n)) → λA / ν`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Corollary 3.4, part 2, from Theorem 3.2, part 2, and Eq. (1);
Section 9, proof of Corollary 3.4, part 2. -/
theorem tendsto_log_mul_sub_mutantSize_totalHittingTime (hν : 0 < ν)
    (hW : 0 < wildLimit A₀ αA βA ω)
    (hA : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω) atTop
      (𝓝 (wildLimit A₀ αA βA ω)))
    (hsg : Tendsto (fun n : ℕ ↦ totalHittingTime A₀ αA βA αB βB ν n ω) atTop atTop)
    (hsum : ∀ᶠ n : ℕ in atTop,
      wildSize A₀ αA βA (totalHittingTime A₀ αA βA αB βB ν n ω) ω +
        mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω = n)
    (hB : Tendsto (fun t ↦ t⁻¹ * Real.exp (-(αA - βA) * t) * mutantSize A₀ αA βA αB βB ν t ω)
      atTop (𝓝 (ν * wildLimit A₀ αA βA ω))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log n *
        (n - mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω))
      atTop (𝓝 ((αA - βA) / ν)) :=
  tendsto_log_mul_total (a := fun t ↦ (wildSize A₀ αA βA t ω : ℝ))
    (b := fun t ↦ (mutantSize A₀ αA βA αB βB ν t ω : ℝ)) hν hW hA hsg
    (hsum.mono fun n hn ↦ by exact_mod_cast hn) hB

/-- **Fixed total size from large time, fitter mutants.** Fix a sample path `ω` along which
`e^{-λA t} A(t) → W = wildLimit A₀ αA βA ω` as `t → ∞`, `σ_n → ∞` and `A(σ_n) + B(σ_n) = n` for
all large `n`, where `0 < λA = αA - βA < λB = αB - βB`. If
`e^{-λB t} B(t) → V = mutantLimit A₀ αA βA αB βB ν ω` and `V > 0`, then
`n^{-λA/λB} (n - B(σ_n)) → V^{-λA/λB} W`.

Source: D. Cheek and T. Antal, *Mutation frequencies in a birth–death branching process*,
arXiv:1710.09783v2, Section 3, Corollary 3.4, part 3, from Theorem 3.2, part 3, and Eq. (1);
Section 9 (proofs of the corollaries). -/
theorem tendsto_rpow_mul_sub_mutantSize_totalHittingTime (hlA : 0 < αA - βA)
    (hlt : αA - βA < αB - βB) (hV : 0 < mutantLimit A₀ αA βA αB βB ν ω)
    (hA : Tendsto (fun t ↦ Real.exp (-(αA - βA) * t) * wildSize A₀ αA βA t ω) atTop
      (𝓝 (wildLimit A₀ αA βA ω)))
    (hsg : Tendsto (fun n : ℕ ↦ totalHittingTime A₀ αA βA αB βB ν n ω) atTop atTop)
    (hsum : ∀ᶠ n : ℕ in atTop,
      wildSize A₀ αA βA (totalHittingTime A₀ αA βA αB βB ν n ω) ω +
        mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω = n)
    (hB : Tendsto (fun t ↦ Real.exp (-(αB - βB) * t) * mutantSize A₀ αA βA αB βB ν t ω) atTop
      (𝓝 (mutantLimit A₀ αA βA αB βB ν ω))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((αA - βA) / (αB - βB))) *
        (n - mutantSize A₀ αA βA αB βB ν (totalHittingTime A₀ αA βA αB βB ν n ω) ω))
      atTop (𝓝 (mutantLimit A₀ αA βA αB βB ν ω ^ (-((αA - βA) / (αB - βB))) *
        wildLimit A₀ αA βA ω)) :=
  tendsto_rpow_mul_total (a := fun t ↦ (wildSize A₀ αA βA t ω : ℝ))
    (b := fun t ↦ (mutantSize A₀ αA βA αB βB ν t ω : ℝ)) hlA hlt hV hA hsg
    (hsum.mono fun n hn ↦ by exact_mod_cast hn) hB

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath
