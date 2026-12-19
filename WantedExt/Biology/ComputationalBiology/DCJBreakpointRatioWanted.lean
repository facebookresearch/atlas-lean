/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ComputationalBiology.RandomDCJBorelLawWanted
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The breakpoint-ratio estimator in the fragile breakage model

For two circular genomes on the same `n` solid regions, write `b = n - c₁` for the number of
breakpoints and `d = n - ∑ℓ cℓ` for their double-cut-and-join distance, where `cℓ` counts cycles
with `ℓ` adjacencies of the starting genome in their breakpoint graph. The ratios `b/n` and `d/n`
converge in probability under `⌊γ n / 2⌋` uniform random double-cut-and-join steps. Their limiting
ratio estimates `γ` without knowing `n`. The short-cycle version divides `b` by the number of
adjacencies in cycles of lengths `2` through `m`.

Source: Nikita Alexeev and Max A. Alekseyev, "Estimation of the true evolutionary distance
under the fragile breakage model", BMC Genomics 18 (Suppl 4) (2017), 356,
doi:10.1186/s12864-017-3733-3, Corollaries 1–2 and equations (3)–(5).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.DCJBreakpointRatioWanted

open Filter Topology
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted (numCycles)
open WantedExt.Biology.ComputationalBiology.RandomDCJBorelLawWanted
open scoped BigOperators

/-- The limiting fraction $1 - e^{-\gamma}$ of broken adjacencies at rate $\gamma > 0$. -/
noncomputable def breakpointFractionLimit (γ : ℝ) : ℝ := 1 - Real.exp (-γ)

/-- The limiting normalized double-cut-and-join distance $1 - \sum_{\ell \ge 1} p_\ell/\ell$ at
rate $\gamma > 0$, where $p_\ell$ is the Borel weight for length $\ell$. -/
noncomputable def distanceFractionLimit (γ : ℝ) : ℝ :=
  1 - ∑' j : ℕ, borelWeight γ (j + 1) / ((j : ℝ) + 1)

/-- The asymptotic ratio $(1 - \sum_{\ell \ge 1} p_\ell/\ell)/(1 - e^{-\gamma})$ of
double-cut-and-join distance to breakpoints at rate $\gamma > 0$ (`distanceFractionLimit` over
`breakpointFractionLimit`), where $p_\ell$ is the Borel weight for length $\ell$.
The same quotient for $\gamma < 0$; the value at $\gamma = 0$ is the right limit $1/2$. -/
noncomputable def distanceBreakpointRatio (γ : ℝ) : ℝ :=
  if γ = 0 then 1 / 2 else distanceFractionLimit γ / breakpointFractionLimit γ

/-- The function $f_m(\gamma) = (1 - e^{-\gamma}) / \sum_{\ell=2}^{m} p_\ell$, where $p_\ell$
is the Borel weight for length $\ell$: for $\gamma > 0$ and $m \ge 2$, the limiting ratio of all
broken adjacencies to adjacencies in cycles of lengths $2$ through $m$. Division is totalized in
Lean at a zero denominator. -/
noncomputable def shortCycleBreakpointRatio (m : ℕ) (γ : ℝ) : ℝ :=
  breakpointFractionLimit γ / ∑ ℓ ∈ Finset.Icc 2 m, borelWeight γ ℓ

/-- Given an observed breakpoint count $b$ and a positive rate $\gamma$ found by inverting a ratio,
the estimated number of fragile regions $\hat n = b / (1 - e^{-\gamma})$ and the estimated
true number of operations $\hat k = \gamma \hat n / 2$, as the pair $(\hat n, \hat k)$. The
estimates are real, before any rounding. -/
noncomputable def fragileBreakageEstimates (b γ : ℝ) : ℝ × ℝ :=
  let nEst := b / breakpointFractionLimit γ
  (nEst, γ * nEst / 2)

/-- Convergence in probability, as $n \to \infty$, of a real statistic $X_n$ of
$\lfloor \gamma n / 2 \rfloor$ random DCJs from a genome $P_n$ on $n$ solid regions to a real
number $L$: for every $\varepsilon > 0$, the probability under `randomDCJs` (the uniform
probability on the DCJ scenarios of length $\lfloor \gamma n / 2 \rfloor$ from $P_n$) that
$|X_n - L| > \varepsilon$ tends to $0$. The finite scenario spaces may differ for different $n$. -/
def ConvergesInProbability {P : (n : ℕ) → SimpleGraph (Fin (2 * n))} (γ : ℝ)
    (stat : (n : ℕ) → DCJScenario (P n) ⌊γ * n / 2⌋₊ → ℝ) (lim : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => randomDCJs (P n) ⌊γ * n / 2⌋₊ {ω | ε < |stat n ω - lim|}) atTop (𝓝 0)

/-- **Estimating the true DCJ distance from the ratio of DCJ distance to breakpoints.**
For each `n`, start at a circular genome with `n` adjacencies, and choose a uniform scenario of
`⌊γ n / 2⌋` double-cut-and-join operations, with fixed `γ > 0`. For its final genome, let `cℓ`
count the alternating cycles with `ℓ` adjacencies of the starting genome. The breakpoint count is
`b = n - c₁`, and the DCJ distance `d` is `n` minus the total number of cycles. Write
`pℓ = exp(-γ ℓ) (γ ℓ)^(ℓ-1) / ℓ!` for the Borel weights. Then `b/n` and `d/n` converge in
probability to `1 - exp(-γ)` and `1 - ∑_{ℓ≥1} pℓ/ℓ`, respectively, and `d/b` converges in
probability to the quotient of those limits. For each `m ≥ 2`, the ratio of `b` to the number of
adjacencies in cycles of lengths `2` through `m` also converges in probability to the corresponding
ratio of limiting fractions. The ratios use Lean's zero value for division by zero at finite `n`.

The distance-to-breakpoints ratio, extended at rate zero by `1/2`, is strictly increasing and
takes each value in `[1/2, 1)` once, with positive rate for values in `(1/2, 1)`. The short-cycle
ratio is strictly increasing for positive rates and each `m ≥ 2`, so an observation in its image
has a unique positive rate. The statement does not assert that an arbitrary short-cycle
observation is in that image. Use `fragileBreakageEstimates` with a positive estimated rate.

Source: Alexeev and Alekseyev, BMC Genomics 18 (Suppl 4) (2017), 356,
doi:10.1186/s12864-017-3733-3, Corollaries 1–2 and the estimation algorithm, equations (3)–(5).
Figures 5–6 illustrate monotonicity; the article does not prove it there. The endpoint `1` in the
estimation discussion for the first ratio is a limiting value, not an attained one. The
simulation accuracies are not asserted here. -/
theorem_wanted dcj_distance_breakpoint_ratio
    (P : (n : ℕ) → SimpleGraph (Fin (2 * n))) (hP : ∀ n, IsCircularGenome (P n)) :
    (∀ γ : ℝ, 0 < γ →
      let B (n : ℕ) (ω : DCJScenario (P n) ⌊γ * n / 2⌋₊) : ℝ :=
        n - (numCyclesOfLength (P n) (ω.genome (Fin.last _)) 1 : ℝ)
      let D (n : ℕ) (ω : DCJScenario (P n) ⌊γ * n / 2⌋₊) : ℝ :=
        n - (numCycles (P n) (ω.genome (Fin.last _)) : ℝ)
      ConvergesInProbability γ (fun n ω => B n ω / n) (breakpointFractionLimit γ) ∧
      ConvergesInProbability γ (fun n ω => D n ω / n) (distanceFractionLimit γ) ∧
      ConvergesInProbability γ (fun n ω => D n ω / B n ω) (distanceBreakpointRatio γ) ∧
      ∀ m : ℕ, 2 ≤ m → ConvergesInProbability γ (fun n ω => B n ω /
        ∑ ℓ ∈ Finset.Icc 2 m, ℓ * (numCyclesOfLength (P n) (ω.genome (Fin.last _)) ℓ : ℝ))
        (shortCycleBreakpointRatio m γ)) ∧
    StrictMonoOn distanceBreakpointRatio (Set.Ici 0) ∧
    Set.BijOn distanceBreakpointRatio (Set.Ici 0) (Set.Ico (1 / 2) 1) ∧
    ∀ m : ℕ, 2 ≤ m → StrictMonoOn (shortCycleBreakpointRatio m) (Set.Ioi 0)

end WantedExt.Biology.ComputationalBiology.DCJBreakpointRatioWanted
