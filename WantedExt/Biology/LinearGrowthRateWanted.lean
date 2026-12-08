/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt

/-! # Linear growth rate in a viscoelastic airway film -/

@[expose] public section

namespace WantedExt.Biology.LinearGrowthRateWanted

/-- Wave-number factor `s(k) = k ^ 2 * (1 - k ^ 2)` of a real wave number `k`, as it enters the
linearized dispersion relation (36)–(38) of D. Halpern, H. Fujioka and J. B. Grotberg,
Physics of Fluids 22(1) (2010), 011901, Section 4. -/
def waveNumberFactor (k : ℝ) : ℝ :=
  k ^ 2 * (1 - k ^ 2)

/-- Selected linear growth rate of the viscoelastic airway film model at Weissenberg number `We`,
solvent viscosity fraction `μs` and wave number `k`, for any real arguments. With
`s = waveNumberFactor k = k ^ 2 * (1 - k ^ 2)`, it is the Maxwell formula `s / (3 - We * s)` when
`μs = 0`, and otherwise the plus-square-root branch
`(-(3 - s * We) + √((3 - s * We) ^ 2 + 12 * (We * μs) * s)) / (6 * (We * μs))`.
The definition is total: where the quantity under the root is negative, `Real.sqrt` gives `0`,
and where a denominator vanishes, the division gives `0`; `linear_growth_rate` states the domains
on which the formulas are asserted. Halpern, Fujioka and Grotberg (2010), Section 4,
Equations (37) (for `λ₂ = We * μs ≠ 0`) and (38) (the Maxwell case `λ₂ = 0`). -/
noncomputable def linearGrowthRate (We μs k : ℝ) : ℝ :=
  let s := waveNumberFactor k
  if μs = 0 then s / (3 - We * s)
  else (-(3 - s * We) + Real.sqrt ((3 - s * We) ^ 2 + 12 * (We * μs) * s)) /
    (6 * (We * μs))

/-- For `We > 0`, solvent viscosity fraction `μs ∈ [0, 1]`, and retardation parameter
`λ₂ = We * μs`, one has `λ₂ > 0` exactly when `μs > 0`. On the respective formula domains
below, for every wave number `k > 0`, the selected linear growth rate satisfies
`3 * λ₂ * g² + (3 - s(k) * We) * g - s(k) = 0`, where `s(k) = k² * (1 - k²)`.
When `μs > 0`, it equals `(-(3 - s(k) * We) + √((3 - s(k) * We) ^ 2 + 12 * λ₂ * s(k))) / (6 * λ₂)`,
the plus-square-root branch, provided the radicand `(3 - s(k) * We) ^ 2 + 12 * λ₂ * s(k)` is
nonnegative. When `μs = 0`, one has `λ₂ = 0` and it is the Maxwell formula
`s(k) / (3 - We * s(k))`, provided the denominator is nonzero.

These are the rates for the normal-mode interface disturbance
`R = 1 + ε * (A * exp(g * t + i * k * z) - 1)`, linearized as the film-thickness
parameter `ε → 0`, for an Oldroyd-B liquid layer in a rigid tube with a passive air core.

Source: D. Halpern, H. Fujioka and J. B. Grotberg, "The effect of viscoelasticity on the
stability of a pulmonary airway liquid layer", Physics of Fluids 22(1) (2010), 011901,
https://doi.org/10.1063/1.3294573, https://pmc.ncbi.nlm.nih.gov/articles/PMC2821416/;
Sections 2 and 3B (model and `λ₂ = We * μs`), Section 4, Equations (35)–(38)
(normal mode, dispersion relation, selected root and Maxwell case).
The parameter ranges and the two formula-domain restrictions are imposed here. -/
public theorem_wanted linear_growth_rate {We μs lambda2 : ℝ}
    (hWe : 0 < We) (hμs_nonneg : 0 ≤ μs) (hμs_le_one : μs ≤ 1)
    (hretardation : lambda2 = We * μs) :
    (0 < lambda2 ↔ 0 < μs) ∧
    (∀ k : ℝ, 0 < k → 0 < μs →
      0 ≤ (3 - waveNumberFactor k * We) ^ 2 + 12 * lambda2 * waveNumberFactor k →
      linearGrowthRate We μs k =
          (-(3 - waveNumberFactor k * We) +
            Real.sqrt ((3 - waveNumberFactor k * We) ^ 2 +
              12 * lambda2 * waveNumberFactor k)) / (6 * lambda2) ∧
        3 * lambda2 * (linearGrowthRate We μs k) ^ 2 +
          (3 - waveNumberFactor k * We) * linearGrowthRate We μs k -
          waveNumberFactor k = 0) ∧
    (μs = 0 → lambda2 = 0 ∧
      ∀ k : ℝ, 0 < k → 3 - We * waveNumberFactor k ≠ 0 →
        linearGrowthRate We μs k = waveNumberFactor k / (3 - We * waveNumberFactor k) ∧
          3 * lambda2 * (linearGrowthRate We μs k) ^ 2 +
            (3 - waveNumberFactor k * We) * linearGrowthRate We μs k -
            waveNumberFactor k = 0)

end WantedExt.Biology.LinearGrowthRateWanted
