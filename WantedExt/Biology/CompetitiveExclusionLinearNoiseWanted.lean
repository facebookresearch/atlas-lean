/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal

/-- Nonnegative population vectors. -/
def nonnegativePopulation (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Population norm tending to infinity within the nonnegative orthant. -/
def populationAtInfinity (n : ℕ) : Filter (Fin n → ℝ) :=
  Filter.comap (fun x : Fin n → ℝ => ‖x‖) atTop ⊓
    Filter.principal (nonnegativePopulation n)

/-- The correlated environmental process $E = \Gamma^{\top} B$. -/
noncomputable def environment (n : ℕ) {Ω : Type*} (Γ : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ≥0 → Ω → Fin n → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  ∑ k, Γ k i * B t ω k

/-- The corrected drift of a direction $c$: the weighted sum
$\sum_i c_i \left(\alpha_i + \sigma_{ii}/2\right)$ of the death rates $\alpha_i$ plus half the
diagonal entries $\sigma_{ii}$ of the matrix $\sigma$. -/
noncomputable def correctedDrift (n : ℕ) (α : Fin n → ℝ) (σ : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) : ℝ := ∑ i, c i * (α i + σ i i / 2)

/-- Orient a direction to have nonnegative corrected drift. -/
noncomputable def orientedDirection (n : ℕ) (α : Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  if 0 ≤ correctedDrift n α σ c then c else -c

/-- Sum of the strictly positive coordinates of a direction. -/
noncomputable def positiveMass (n : ℕ) (c : Fin n → ℝ) : ℝ := by
  classical
  exact ∑ i with 0 < c i, c i

/-- Minimum species density; the species index is nonempty. -/
noncomputable def minimumDensity (n : ℕ) [NeZero n] (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- Logarithmic integral form of the linear-noise population model driven by $B$: the
process $X$ is adapted to the filtration and, almost surely, its paths are continuous,
$X(0) = x_0$, $X_i(t) > 0$ for every time $t \ge 0$ and species $i$, the drift
$s \mapsto -\alpha_i + \sum_j b_{ij} R_j(X(s)) - \sigma_{ii}/2$ is integrable on $[0, t]$
for every $t$, and
$\ln X_i(t) = \ln x_{0,i} +
\int_0^t \left(-\alpha_i + \sum_j b_{ij} R_j(X(s)) - \sigma_{ii}/2\right) ds + E_i(t) - E_i(0)$,
where $E = \Gamma^{\top} B$ is the environmental process. The definition does not require
$B$ to be a Brownian motion or $\sigma$ to equal $\Gamma^{\top} \Gamma$. -/
def IsLinearNoiseSolution (n m : ℕ) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ≥0 → Ω → Fin n → ℝ) (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (R : Fin m → (Fin n → ℝ) → ℝ) (x₀ : Fin n → ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  Adapted 𝓕 X ∧ ∀ᵐ ω ∂P,
    Continuous (fun t => X t ω) ∧ X 0 ω = x₀ ∧
    (∀ t i, 0 < X t ω i) ∧
    (∀ (t : ℝ≥0) (i : Fin n),
      IntervalIntegrable (fun s : ℝ =>
        -α i + (∑ j, b i j * R j (X s.toNNReal ω)) - σ i i / 2)
        volume 0 (t : ℝ)) ∧
    ∀ (t : ℝ≥0) (i : Fin n),
      Real.log (X t ω i) = Real.log (x₀ i) +
        (∫ s in (0 : ℝ)..(t : ℝ),
          -α i + (∑ j, b i j * R j (X s.toNNReal ω)) - σ i i / 2) +
        environment n Γ B t ω i - environment n Γ B 0 ω i

/-- **Competitive exclusion under linear environmental white noise.** Let $m \ge 1$
resources and $n > m$ species be given, with real death rates $\alpha_i$, a probability
measure $P$, a filtration, and $n$ independent standard real Brownian motions
$B_1, \dots, B_n$, adapted to the filtration, whose vector increments $B(t) - B(s)$,
$s \le t$, are independent of the past at time $s$; let $\Gamma^{\top} \Gamma = \sigma$.
Suppose $b_{ij} \ge 0$ and $\sum_j b_{ij} > 0$ for every species $i$, and the resources
are $R_j = \bar R_j - F_j$ with $F_j \ge 0$ on nonnegative populations, $F_j(0) = 0$,
$F_j$ unbounded above on nonnegative populations, and $R_j(x) \to -\infty$ as
$\|x\| \to \infty$ within nonnegative populations. Suppose further that for reals
$r_{\min} > 0$ and $r_{\max}$, every resource $j$ satisfies
$r_{\min} \le \liminf |R_j(x)| / |R_1(x)| \le r_{\max}$ along the same limit
(an extended-real liminf; no eventual upper bound on the ratio is imposed). Let
$c \ne 0$ satisfy $\sum_i c_i b_{ij} = 0$ for every resource $j$, and suppose
$K = \left|\sum_i c_i (\alpha_i + \sigma_{ii}/2)\right| > 0$. For each initial
population $x_0$ with positive entries, let $X(x_0)$ be a global positive solution of
equation (4.3) with $g_i \equiv 1$ in logarithmic integral form, with continuous
adapted paths and locally integrable drift. Then for each such $x_0$, almost surely
$\limsup_{t \to \infty} \ln(\min_i X_i(t)) / t < 0$, an extended-real limsup.
No fixed extinct species is selected. This statement
concerns those solutions and does not assert their existence or uniqueness.

Source: A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", Journal of Mathematical Biology 80 (2020), 1323–1351,
https://doi.org/10.1007/s00285-019-01464-y; arXiv:1810.00954v2, Definition 3.1,
equation (4.3), Theorem 4.1, and Appendix A, Theorem A.1 (the conclusion as Theorem A.1 states
it). -/
public theorem_wanted competitive_exclusion_linear_noise
    (n m : ℕ) [NeZero n] [NeZero m] (hmore : m < n)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (hcovariance : Γ.transpose * Γ = σ) (B : ℝ≥0 → Ω → Fin n → ℝ)
    (hBrownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P)
    (hindependent : iIndepFun (fun i ω => fun t => B t ω i) P)
    (hadapted : Adapted 𝓕 B)
    (hincrements : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hrows : ∀ i, 0 < ∑ j, b i j)
    (Rbar : Fin m → ℝ) (F R : Fin m → (Fin n → ℝ) → ℝ)
    (hresources : ∀ j x, R j x = Rbar j - F j x)
    (hFnonneg : ∀ j x, x ∈ nonnegativePopulation n → 0 ≤ F j x)
    (hFzero : ∀ j, F j 0 = 0)
    (hFunbounded : ∀ j (A : ℝ), ∃ x, x ∈ nonnegativePopulation n ∧ A < F j x)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity n) atBot)
    (rmin rmax : ℝ) (hrmin : 0 < rmin)
    (hcomparable : ∀ j,
      (rmin : EReal) ≤ Filter.liminf
        (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal)) (populationAtInfinity n) ∧
      Filter.liminf (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal))
        (populationAtInfinity n) ≤ (rmax : EReal))
    (c : Fin n → ℝ) (hc : c ≠ 0) (hnull : ∀ j, ∑ i, c i * b i j = 0)
    (hK : 0 < |correctedDrift n α σ c|)
    (X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ)
    (hsolution : ∀ x₀, (∀ i, 0 < x₀ i) →
      IsLinearNoiseSolution n m P 𝓕 Γ σ B α b R x₀ (X x₀)) :
    ∀ x₀ : Fin n → ℝ, (∀ i, 0 < x₀ i) → ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℝ≥0 => ((Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ) : ℝ) : EReal))
        atTop < 0

/-- **Exponential rate of competitive exclusion under linear environmental white noise.** Under
the hypotheses of `competitive_exclusion_linear_noise`, let $K$ be the absolute value of the
corrected drift $\sum_i c_i (\alpha_i + \sigma_{ii}/2)$ of the direction $c$. Replace $c$ by
$-c$ if needed so that $\sum_i c_i (\alpha_i + \sigma_{ii}/2) = K$, and let $S$ be the sum of
its positive coordinates. Then $S > 0$, $K / S > 0$, and for each initial population $x_0$
with positive entries, almost surely
$\limsup_{t \to \infty} \ln(\min_i X_i(t)) / t \le -K / S$, an extended-real limsup that may
equal $-\infty$. No fixed extinct species is selected. This statement concerns the given
solutions and does not assert their existence or uniqueness.

The source does not state this rate. Its proof of Theorem 4.1 shows that, almost surely,
$\frac1t \sum_i c_i \ln x_i(t) \to -\sum_i c_i (\alpha_i + \sigma_{ii}/2)$ and
$\limsup_{t \to \infty} \ln \|x(t)\| / t \le 0$, and concludes only that the limsup of
$\ln \min_i x_i(t) / t$ is negative; the rate $K / S$ is derived from those two limits.

Source: A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", Journal of Mathematical Biology 80 (2020), 1323–1351,
https://doi.org/10.1007/s00285-019-01464-y; arXiv:1810.00954v2, equation (4.3) and Appendix A,
Theorem A.1 and the proof of Theorem 4.1. -/
public theorem_wanted competitive_exclusion_linear_noise_rate
    (n m : ℕ) [NeZero n] [NeZero m] (hmore : m < n)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) (Γ σ : Matrix (Fin n) (Fin n) ℝ)
    (hcovariance : Γ.transpose * Γ = σ) (B : ℝ≥0 → Ω → Fin n → ℝ)
    (hBrownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P)
    (hindependent : iIndepFun (fun i ω => fun t => B t ω i) P)
    (hadapted : Adapted 𝓕 B)
    (hincrements : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (α : Fin n → ℝ) (b : Matrix (Fin n) (Fin m) ℝ)
    (hb : ∀ i j, 0 ≤ b i j) (hrows : ∀ i, 0 < ∑ j, b i j)
    (Rbar : Fin m → ℝ) (F R : Fin m → (Fin n → ℝ) → ℝ)
    (hresources : ∀ j x, R j x = Rbar j - F j x)
    (hFnonneg : ∀ j x, x ∈ nonnegativePopulation n → 0 ≤ F j x)
    (hFzero : ∀ j, F j 0 = 0)
    (hFunbounded : ∀ j (A : ℝ), ∃ x, x ∈ nonnegativePopulation n ∧ A < F j x)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity n) atBot)
    (rmin rmax : ℝ) (hrmin : 0 < rmin)
    (hcomparable : ∀ j,
      (rmin : EReal) ≤ Filter.liminf
        (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal)) (populationAtInfinity n) ∧
      Filter.liminf (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal))
        (populationAtInfinity n) ≤ (rmax : EReal))
    (c : Fin n → ℝ) (hc : c ≠ 0) (hnull : ∀ j, ∑ i, c i * b i j = 0)
    (hK : 0 < |correctedDrift n α σ c|)
    (X : (Fin n → ℝ) → ℝ≥0 → Ω → Fin n → ℝ)
    (hsolution : ∀ x₀, (∀ i, 0 < x₀ i) →
      IsLinearNoiseSolution n m P 𝓕 Γ σ B α b R x₀ (X x₀)) :
    let c' := orientedDirection n α σ c
    let K := |correctedDrift n α σ c|
    let S := positiveMass n c'
    correctedDrift n α σ c' = K ∧
    0 < S ∧ 0 < K / S ∧
    ∀ x₀ : Fin n → ℝ, (∀ i, 0 < x₀ i) → ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℝ≥0 => ((Real.log (minimumDensity n (X x₀ t ω)) / (t : ℝ) : ℝ) : EReal))
        atTop ≤ ((-(K / S) : ℝ) : EReal)

end WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted
