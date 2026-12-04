/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MutantWaveCloneSize

/-!
# Limit theorems for the mutant waves of an exponentially growing tumour

The limit theorems of Section 1.2–1.3 of Durrett's paper, quoted there from Durrett and Moseley
(2010), Durrett et al. (2011) and Pitman and Yor (1997), for the wave model of
`Domains.Biology.CancerGenomics.MutantWaveCloneSize`: type-`k` cells divide at rate `a_k` and die
at rate `b_k`, a type-`(k - 1)` cell gives birth to a type-`k` cell at rate `u_k`, the growth rates
are `λ_k = a_k - b_k`, and the type-0 population is `Z_0^*(t) = V_0 e^{λ_0 t}` for all real `t`.

* `firstWave_limit` (Theorem 4): if `0 ≤ b_1`, `0 < λ_0 < λ_1`, `u_1 > 0` and `V_0 = v > 0` is
  fixed, then `e^{-λ_1 t} Z_1^*(t)` converges almost surely to the sum `V_1` of the points of a
  Poisson process on `(0, ∞)` with mean measure `μ(x, ∞) = c_{μ,1} u_1 v x^{-α}`,
  `α = λ_0 / λ_1`, each point being the limit of one rescaled type-1 clone, and
  `E e^{-θ V_1} = exp(-c_{h,1} u_1 v θ^α)` for `θ ≥ 0`.
* `integral_simpsonIndex` (Theorem 5): if `X 0 > X 1 > ⋯` are the points of a Poisson process
  with mean measure `C x^{-α}`, `C > 0`, `0 < α < 1`, and `V = ∑_i X i`, then
  `E[∑_i X_i² / V²] = 1 - α`.
* `wave_limit` (Theorem 7): if the rates satisfy `Rates.Valid` and `V_0` is exponential with rate
  `λ_0 / a_0`, then `e^{-λ_k t} Z_k^*(t) → V_k` almost surely for every `k`, and for every `k`,
  conditionally on the σ-field `𝓕^k_∞` of the first `k + 1` waves, `V_{k+1}` is the sum of the
  points of a Poisson process with mean measure `c_{μ,k+1} u_{k+1} V_k x^{-α_{k+1}}`, with
  conditional Laplace transform `exp(-c_{h,k+1} u_{k+1} V_k θ^{α_{k+1}})`.

The mean `E[V / X 0] = 1 / (1 - α)` of Theorem 6 is proved as
`Domains.Biology.CancerGenomics.MutantWaveCloneSize.integral_sum_div_max`, and the unconditional
Laplace transform `E e^{-θ V_k} = (1 + c_{θ,k} μ_k θ^{λ_0/λ_k})^{-1}` (Eq. (17)), which follows
from the conditional ones, as
`Domains.Biology.CancerGenomics.MutantWaveCloneSize.integral_exp_neg_waveLimit`.

## References

* R. Durrett, *Population genetics of neutral mutations in exponentially growing cancer cell
  populations*, Ann. Appl. Probab. 23(1) (2013), 230–250, <https://doi.org/10.1214/11-AAP824>;
  arXiv:1302.2742, Section 1.2 (Theorems 4, 5 and 6) and Section 1.3 (Theorem 7).
* R. Durrett and S. Moseley, *Evolution of resistance and progression to disease during clonal
  expansion of cancer*, Theor. Popul. Biol. 77 (2010), 42–48.
* R. Durrett, J. Foo, K. Leder, J. Mayberry and F. Michor, *Intratumor heterogeneity in
  evolutionary models of tumor progression*, Genetics 188 (2011), 461–477.
* A. Fuchs, A. Joffe and J. Teugels, *Expectation of the ratio of the sum of squares to the square
  of the sum: exact and asymptotic results*, Theory Probab. Appl. 46 (2001), 243–255.
* J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable
  subordinator*, Ann. Probab. 25 (1997), 855–900, Eq. (6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace WantedExt.Biology.CancerGenomics.MutantWaveCloneSizeWanted

open Domains.Biology.CancerGenomics.MutantWaveCloneSize

/-- **Poisson limit of the first mutant wave (Theorem 4).** Let the rates satisfy `0 ≤ b_1`,
`0 < λ_0` and `λ_0 < λ_1`, let `u_1 > 0`, and let the size `V_0 = v > 0` of the type-0 population
be fixed, so that `Z_0^*(t) = v e^{λ_0 t}` for all real `t` (the law `waveLaw (dirac v)`). Then
there are random points `X 0 > X 1 > ⋯` which are power-law Poisson points with scale
`c_{μ,1} u_1 v` and index `α = λ_0 / λ_1` (the points of a Poisson process on `(0, ∞)` with mean
measure `μ(x, ∞) = c_{μ,1} u_1 v x^{-α}`) such that, almost surely, `e^{-λ_1 t} Z_1^*(t)`
converges to `V_1 = ∑_i X i` as `t → ∞` and every point `X i` is the limit of
`e^{-λ_1 t}` times the size at time `t` of one type-1 clone; and for every `θ ≥ 0` the Laplace
transform of `V_1` is `E e^{-θ V_1} = exp(-c_{h,1} u_1 v θ^α)`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.2, Theorem 4
and Eq. (10); R. Durrett and S. Moseley, Theor. Popul. Biol. 77 (2010), 42–48. -/
public theorem_wanted firstWave_limit (R : Rates) (hd : 0 ≤ R.death 1)
    (hg0 : 0 < R.growth 0) (hlt : R.growth 0 < R.growth 1) (hu : 0 < R.mutation 1) {v : ℝ}
    (hv : 0 < v) :
    ∃ X : ℕ → WaveSample → ℝ,
      IsPowerLawPoissonPoints (fun _ => R.cMu 1 * R.mutation 1 * v) (R.index 1) X
          (waveLaw (Measure.dirac v)) ∧
        (∀ᵐ ω ∂waveLaw (Measure.dirac v),
          Tendsto (fun t => Real.exp (-(R.growth 1 * t)) * pop R 1 t ω) atTop
              (𝓝 (∑' i, X i ω)) ∧
            ∀ i, ∃ n, Tendsto (fun t => Real.exp (-(R.growth 1 * t)) *
              waveCloneSize R 1 (mutTime R 1 n ω) (ω.2.2 (1, n)) t) atTop (𝓝 (X i ω))) ∧
        ∀ θ : ℝ, 0 ≤ θ →
          ∫ ω, Real.exp (-(θ * ∑' i, X i ω)) ∂waveLaw (Measure.dirac v) =
            Real.exp (-(R.cH 1 * R.mutation 1 * v * θ ^ R.index 1))

/-- **Mean Simpson index of a mutant wave (Theorem 5).** Let `C > 0` and `0 < α < 1`, and let
`X 0 > X 1 > ⋯` be power-law Poisson points with the constant scale `C` and index `α` under a
probability measure `P` (the points of a Poisson process on `(0, ∞)` with mean measure
`μ(x, ∞) = C x^{-α}`), with sum `V = ∑_i X i`. Then the Simpson index `R_2 = ∑_i X_i² / V²`, the
probability that two cells chosen at random descend from the same mutation, has mean
`E R_2 = 1 - α`.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.2, Theorem 5;
R. Durrett, J. Foo, K. Leder, J. Mayberry and F. Michor, Genetics 188 (2011), 461–477;
J. Pitman and M. Yor, Ann. Probab. 25 (1997), 855–900, Eq. (6). -/
public theorem_wanted integral_simpsonIndex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α)
    (hα1 : α < 1) {X : ℕ → Ω → ℝ} (hX : IsPowerLawPoissonPoints (fun _ => C) α X P) :
    ∫ ω, (∑' i, X i ω ^ 2) / (∑' i, X i ω) ^ 2 ∂P = 1 - α

/-- **Poisson limits of every mutant wave (Theorem 7).** Let the rates satisfy `Rates.Valid`
(`b_k ≥ 0`, `λ_k > 0`, `k ↦ λ_k` strictly increasing, `u_k > 0` for `k ≥ 1`), and let the
type-0 population be `Z_0^*(t) = V_0 e^{λ_0 t}` for all real `t` with `V_0` exponential of rate
`λ_0 / a_0` (the law `waveLaw (expMeasure (λ_0 / a_0))`). Then there are limits `V k` with
`e^{-λ_k t} Z_k^*(t) → V k` almost surely for every `k`, and for every `k` there are random points
`X 0 > X 1 > ⋯` such that

* they are power-law Poisson points with the random scale `c_{μ,k+1} u_{k+1} V_k` and index
  `α_{k+1} = λ_k / λ_{k+1}`, and their transformed counting process is independent of the
  σ-field `𝓕^k_∞` generated by `Z_j^*(t)`, `j ≤ k`, `t ≥ 0` (`wavesSigma R k`): conditionally on
  `𝓕^k_∞` they are the points of a Poisson process with mean measure
  `μ(x, ∞) = c_{μ,k+1} u_{k+1} V_k x^{-α_{k+1}}`;
* `V_{k+1} = ∑_i X i` almost surely;
* for every `θ ≥ 0`, `E(e^{-θ V_{k+1}} | 𝓕^k_∞) = exp(-c_{h,k+1} u_{k+1} V_k θ^{α_{k+1}})`
  almost surely.

Source: R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.3, Theorem 7
and Eq. (14); R. Durrett and S. Moseley, Theor. Popul. Biol. 77 (2010), 42–48. -/
public theorem_wanted wave_limit (R : Rates) (hR : R.Valid) :
    let P := waveLaw (expMeasure (R.growth 0 / R.birth 0))
    ∃ V : ℕ → WaveSample → ℝ,
      (∀ k, ∀ᵐ ω ∂P,
        Tendsto (fun t => Real.exp (-(R.growth k * t)) * pop R k t ω) atTop (𝓝 (V k ω))) ∧
      ∀ k, ∃ X : ℕ → WaveSample → ℝ,
        IsPowerLawPoissonPoints (fun ω => R.cMu (k + 1) * R.mutation (k + 1) * V k ω)
            (R.index (k + 1)) X P ∧
          Indep (MeasurableSpace.comap (fun ω t =>
              pointCount (fun ω => R.cMu (k + 1) * R.mutation (k + 1) * V k ω)
                (R.index (k + 1)) X t ω) inferInstance) (wavesSigma R k) P ∧
          (∀ᵐ ω ∂P, V (k + 1) ω = ∑' i, X i ω) ∧
          ∀ θ : ℝ, 0 ≤ θ →
            P[fun ω => Real.exp (-(θ * V (k + 1) ω)) | wavesSigma R k] =ᵐ[P]
              fun ω => Real.exp
                (-(R.cH (k + 1) * R.mutation (k + 1) * V k ω * θ ^ R.index (k + 1)))

end WantedExt.Biology.CancerGenomics.MutantWaveCloneSizeWanted
