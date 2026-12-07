/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Beta approximation of the two-allele Moran stationary law

The definitions follow J. Fulman, "Beta approximation for the two alleles Moran model by Stein's
method", Statistics and Probability Letters 208 (2024), 110051.
-/

@[expose] public section

namespace WantedExt.Biology.MoranBetaApproximationWanted

open MeasureTheory ProbabilityTheory

/-- Downward transition probability `p(i,i-1) = (i(2n-i)(1-v) + u·i^2)/(2n)^2` of Ewens' two-allele
Moran chain on `{0, …, 2n}`, counting copies of one allele, with mutation probabilities `u` (away
from it) and `v` (toward it), for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)). At `i = 0` the
formula gives `0`, as there is no state below `0`. -/
noncomputable def moranDown (n : ℕ) (u v : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  ((i : ℝ) * (2 * (n : ℝ) - (i : ℝ)) * (1 - v) + u * (i : ℝ) ^ 2)
    / (2 * (n : ℝ)) ^ 2

/-- Upward transition probability `p(i,i+1) = (i(2n-i)(1-u) + v·(2n-i)^2)/(2n)^2` of Ewens'
two-allele Moran chain, with mutation probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in
Fulman (2024)). At `i = 2n` the formula gives `0`, as there is no state above `2n`. -/
noncomputable def moranUp (n : ℕ) (u v : ℝ) (i : Fin (2 * n + 1)) : ℝ :=
  ((i : ℝ) * (2 * (n : ℝ) - (i : ℝ)) * (1 - u)
    + v * (2 * (n : ℝ) - (i : ℝ)) ^ 2) / (2 * (n : ℝ)) ^ 2

/-- One-step transition probability `p(i,j)` of Ewens' two-allele Moran chain, with mutation
probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)): `moranDown` one step
below `i`, `moranUp` one step above `i`, `1 - p(i,i-1) - p(i,i+1)` at `i` itself, and `0` elsewhere,
so rows sum to one by construction. -/
noncomputable def moranStep (n : ℕ) (u v : ℝ) (i j : Fin (2 * n + 1)) : ℝ :=
  if (j : ℕ) + 1 = (i : ℕ) then moranDown n u v i
  else if (i : ℕ) + 1 = (j : ℕ) then moranUp n u v i
  else if j = i then 1 - moranDown n u v i - moranUp n u v i
  else 0

/-- Stationarity of a finite measure `π` under one step of Ewens' two-allele Moran chain, with
mutation probabilities `u` and `v` for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)): for every `j`,
`∑ i, π({i}) p(i,j) = π({j})`. -/
def moranStationary (n : ℕ) (u v : ℝ) (π : Measure (Fin (2 * n + 1))) : Prop :=
  ∀ j, ∑ i, π.real {i} * moranStep n u v i j = π.real {j}

/-- The law of `W = I/(2n)` for `I ~ π`, the pushforward of `π` under `i ↦ i/(2n)`. -/
noncomputable def lawW (n : ℕ) (π : Measure (Fin (2 * n + 1))) : Measure ℝ :=
  π.map fun (i : Fin (2 * n + 1)) => (i : ℝ) / (2 * (n : ℝ))

/-- Membership in the Stein test-function class `H₂`: `h` is differentiable on `ℝ` with Lipschitz
continuous derivative, and the essential-supremum norms of `h'` and `h''` are at most `1`. Since
`h'` is Lipschitz, `h''` exists Lebesgue almost everywhere; `h''` is taken to be `0` where it does
not exist. -/
def memSmoothTest (h : ℝ → ℝ) : Prop :=
  Differentiable ℝ h ∧
  (∃ L, LipschitzWith L (deriv h)) ∧
  (∀ᵐ x ∂(volume : Measure ℝ), ‖deriv h x‖ ≤ 1) ∧
  (∀ᵐ x ∂(volume : Measure ℝ), ‖deriv (deriv h) x‖ ≤ 1)

/-- The smooth (`d₂`) metric `d₂(μ,ν) = sup_{h ∈ H₂} |∫ h dμ - ∫ h dν|`. Fulman (2024), following
Döbler and Peccati, defines `d₂(X,Y) = sup_{h ∈ H₂} |E h(X) - E h(Y)|` for random variables `X` and
`Y`. Here the supremum is taken in the reals, with value `0` when the set is unbounded above, and
the integral of a non-integrable `h` is `0`. -/
noncomputable def smoothDist2 (μ ν : Measure ℝ) : ℝ :=
  sSup ((fun h : ℝ → ℝ => |∫ x, h x ∂μ - ∫ x, h x ∂ν|) '' {h | memSmoothTest h})

/-- Döbler's Beta–Stein constant `C(a,b)` (Döbler (2015), Theorem 4.4, as specialised in Fulman
(2024), Theorem 2.1): `4` for `a = b` with `0 < a < 1`, `2a√π·Γ(a)/Γ(a+1/2)` for `a = b` with
`a ≥ 1`, and for `a ≠ b` the value `2(a+b)` times `Γ(a)Γ(b)/Γ(a+b)` if `a, b ≤ 1`, `a⁻¹` if
`a ≤ 1 < b`, `b⁻¹` if `b ≤ 1 < a`, and `a⁻¹b⁻¹·Γ(a+b)/(Γ(a)Γ(b))` if `a, b > 1`. For `a, b > 0`
every case agrees with the source; for `a = b ≤ 0` the value is `0`. -/
noncomputable def doblerBetaConst (a b : ℝ) : ℝ :=
  if a = b then
    if 0 < a ∧ a < 1 then 4
    else if 1 ≤ a then
      2 * a * Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2)
    else 0
  else
    2 * (a + b) *
      (if a ≤ 1 ∧ b ≤ 1 then Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)
        else if a ≤ 1 ∧ 1 < b then a⁻¹
        else if 1 < a ∧ b ≤ 1 then b⁻¹
        else a⁻¹ * b⁻¹ * (Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b)))

/-- The explicit constant `K(a,b) = ((9a+6b)·C(a,b) + C(a+1,b+1) + (a+b)·C(a+1,b+1)·C(a,b))/12` with
Döbler's Beta–Stein constants, which bounds `n·d₂(W, Beta(a,b))` from above (Fulman, Theorem 1.1;
see `moran_beta_approximation_rate`). -/
noncomputable def moranBetaConst (a b : ℝ) : ℝ :=
  ((9 * a + 6 * b) * doblerBetaConst a b + doblerBetaConst (a + 1) (b + 1)
    + (a + b) * doblerBetaConst (a + 1) (b + 1) * doblerBetaConst a b) / 12

/-- **Beta approximation of the two-allele Moran stationary law, with sharp rate `1/n`.**
Let `π` be a stationary probability law of Ewens' two-allele Moran chain on
`{0, …, 2n}` with mutation scaled as `v = a/(2n)` and `u = b/(2n)` for fixed `a, b > 0`,
let `I ~ π` and `W = I/(2n)`. Then `E[W] = a/(a+b)`,
`Var(W) = 2abn/((a+b)^2·(2n + a(2n-1) + b(2n-1)))`, and the smooth distance of `W` to a
`Beta(a,b)` law (Mathlib's `ProbabilityTheory.betaMeasure`) satisfies
`d₂(W, Beta(a,b)) ≤ K(a,b)/n` and `d₂(W, Beta(a,b)) ≥ ab/(4n(a+b)(1+a+b)^2)`, so the
rate `1/n` is sharp.

The hypotheses `0 < a ≤ 2n` and `0 < b ≤ 2n` are the source's `0 ≤ u, v ≤ 1` under the
scaling (with strict positivity from `a, b > 0`); they force `n ≥ 1`, make every
transition probability nonnegative, and make the chain irreducible, so the stationarity
hypothesis pins down the unique stationary law.

Source: Jason Fulman, "Beta approximation for the two alleles Moran model by Stein's
method", Statistics and Probability Letters 208 (2024), 110051,
https://doi.org/10.1016/j.spl.2024.110051. Numbering as in the preprint
arXiv:2307.13835v1, https://arxiv.org/abs/2307.13835v1: Theorem 1.1, Theorem 2.1
(Döbler), Corollary 2.3 and Proposition 2.4. -/
theorem_wanted moran_beta_approximation_rate (n : ℕ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ha2 : a ≤ 2 * (n : ℝ)) (hb2 : b ≤ 2 * (n : ℝ))
    (π : Measure (Fin (2 * n + 1))) [IsProbabilityMeasure π]
    (hstat : moranStationary n (b / (2 * (n : ℝ))) (a / (2 * (n : ℝ))) π) :
    (∫ i, (i : ℝ) / (2 * (n : ℝ)) ∂π = a / (a + b)) ∧
    (variance (fun (i : Fin (2 * n + 1)) => (i : ℝ) / (2 * (n : ℝ))) π =
      2 * a * b * (n : ℝ) / ((a + b) ^ 2
        * (2 * (n : ℝ) + a * (2 * (n : ℝ) - 1) + b * (2 * (n : ℝ) - 1)))) ∧
    (smoothDist2 (lawW n π) (betaMeasure a b) ≤ moranBetaConst a b / (n : ℝ)) ∧
    (a * b / (4 * (n : ℝ) * (a + b) * (1 + a + b) ^ 2)
      ≤ smoothDist2 (lawW n π) (betaMeasure a b))

end WantedExt.Biology.MoranBetaApproximationWanted
