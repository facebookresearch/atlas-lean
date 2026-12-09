/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Wanted: the Tracy–Widom limit of the trace-normalized largest Wishart eigenvalue

Patterson, Price and Reich's Theorem 2: for an `m × n` matrix `M` with independent standard
Gaussian entries, the trace-normalized largest eigenvalue `L' = m n λ₁ / Σᵢ λᵢ` of `X = M Mᵀ`,
centered by `μ = (√(n - 1) + √m)²` and scaled by
`σ = (√(n - 1) + √m) (1/√(n - 1) + 1/√m)^{1/3}`, converges in distribution to the Tracy–Widom
law of order one as `m, n → ∞` with `n / m → γ ≥ 1`.

This is the trace-normalized null statistic whose limit Patterson et al. use to decide how many
principal components of a genotype matrix are significant; the counting rule itself is developed,
conditional on the Tracy–Widom approximation, in `Domains.Biology.StatisticalGenetics.Eigenstrat`.

## Main statements

* `trace_normalized_largest_eigenvalue_tracyWidom` : the limit law, with the Tracy–Widom
  distribution function `F₁(s) = exp (-(1/2) ∫ₛ^∞ (q x + (x - s) q x ²) dx)` written through the
  Hastings–McLeod solution `q` of Painlevé II, as in Johnstone's Tracy–Widom limit.

## References

* N. Patterson, A. L. Price and D. Reich, "Population structure and eigenanalysis",
  PLoS Genet. 2 (2006), e190, Theorem 2.
* I. M. Johnstone, "On the distribution of the largest eigenvalue in principal components
  analysis", Ann. Statist. 29 (2001), 295–327, Theorem 1.1.
* C. A. Tracy and H. Widom, "On orthogonal and symplectic matrix ensembles",
  Comm. Math. Phys. 177 (1996), 727–754 (the order-one law `F₁`).
* S. P. Hastings and J. B. McLeod, "A boundary value problem associated with the second
  Painlevé transcendent and the Korteweg–de Vries equation", Arch. Rational Mech. Anal. 73
  (1980), 31–51.
-/

@[expose] public section

namespace WantedExt.Biology.TraceNormalizedWishartWanted

open Filter MeasureTheory ProbabilityTheory Topology

/--
**Tracy–Widom limit of the trace-normalized largest Wishart eigenvalue.** Let `q` be the
Hastings–McLeod solution of Painlevé II (`q'' = s q + 2 q³` with
`q(s) · 2 √π s^{1/4} e^{(2/3) s^{3/2}} → 1` as `s → ∞`), as in Johnstone's Tracy–Widom limit
(`MathlibExt.Probability.TracyWidomWanted.johnstone_largest_eigenvalue_tracyWidom`). Let
`m k, n k → ∞` with `n k / m k → γ ≥ 1`, and let `M` have independent standard Gaussian entries
(`Measure.pi` of `gaussianReal 0 1` over `Fin (m k) × Fin (n k)`). Write `λ₁` for the largest
eigenvalue of `X = M Mᵀ`, as `sup_{‖v‖ = 1} ‖Mᵀ v‖²`, and `L' = m n λ₁ / Σᵢ λᵢ` with the trace
`Σᵢ λᵢ = Σᵢⱼ Mᵢⱼ²`. Then for every `s`, the function `x ↦ q x + (x - s) q x ²` is integrable on
`(s, ∞)` and `P((L' - μ_k) / σ_k ≤ s) → F₁(s) = exp (-(1/2) ∫ₛ^∞ (q x + (x - s) q x ²) dx)` with
Johnstone's `μ_k = (√(n - 1) + √m)²` and `σ_k = (√(n - 1) + √m) (1/√(n - 1) + 1/√m)^{1/3}`.

The case `γ = 1` is included: Patterson, Price and Reich state the limit for `γ > 1`, and the
page's argument covers `γ = 1` as well. The corresponding limit for the unnormalized eigenvalue
is Johnstone's theorem applied to `Mᵀ`; it is the input of the proof, not a conclusion here.

Source: N. Patterson, A. L. Price and D. Reich, "Population structure and eigenanalysis",
PLoS Genet. 2 (2006), e190, Theorem 2, https://doi.org/10.1371/journal.pgen.0020190;
I. M. Johnstone, Ann. Statist. 29 (2001), 295–327, Theorem 1.1; Tracy–Widom (1996) for `F₁`;
Hastings–McLeod (1980) for `q`.
-/
public theorem_wanted trace_normalized_largest_eigenvalue_tracyWidom
    (q : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
    (hq_ode : ∀ s, deriv (deriv q) s = s * q s + 2 * q s ^ 3)
    (hq_airy : Tendsto (fun s => q s * (2 * Real.sqrt Real.pi * s ^ (1 / 4 : ℝ) *
      Real.exp (2 / 3 * s ^ (3 / 2 : ℝ)))) atTop (𝓝 1))
    (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop)
    (γ : ℝ) (hγ : 1 ≤ γ) (hratio : Tendsto (fun k => (n k : ℝ) / m k) atTop (𝓝 γ))
    (s : ℝ) :
    IntegrableOn (fun x => q x + (x - s) * q x ^ 2) (Set.Ioi s) ∧
      Tendsto (fun k =>
        (Measure.pi fun _ : Fin (m k) × Fin (n k) => gaussianReal 0 1)
          {M | ((((m k : ℝ) * (n k : ℝ) *
            (⨆ v : {v : EuclideanSpace ℝ (Fin (m k)) // ‖v‖ = 1},
              ∑ j, (∑ i, M (i, j) * v.1 i) ^ 2)) /
            (∑ i, ∑ j, M (i, j) ^ 2)) -
              (Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) ^ 2) /
            ((Real.sqrt ((n k : ℝ) - 1) + Real.sqrt (m k)) *
              (1 / Real.sqrt ((n k : ℝ) - 1) + 1 / Real.sqrt (m k)) ^ (1 / 3 : ℝ)) ≤ s})
        atTop
        (𝓝 (ENNReal.ofReal
          (Real.exp (-(1 / 2) * ∫ x in Set.Ioi s, (q x + (x - s) * q x ^ 2)))))

end WantedExt.Biology.TraceNormalizedWishartWanted
