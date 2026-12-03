/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Domains.Biology.Epidemiology.SEIRGlobalStability
import Domains.Biology.Epidemiology.SISVaccination
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Lyapunov function for the normalized SIRS model with disease mortality

The normalized SIRS model with disease mortality follows the infectious and recovered fractions `I`
and `R` of a population whose size `N` changes as `N' = (g - δ I) N`, where `g = θ - ζ` is the birth
rate minus the natural death rate and `δ` is the disease death rate. With transmission rate `𝓑`,
recovery rate `γ` and waning-immunity rate `ψ`, the fractions solve

  `I' = (𝓑 S + δ I - σ) I`,   `R' = γ I - ω R + δ R I`,   `S = 1 - I - R`,

with `σ = g + γ + ζ + δ` and `ω = g + ψ + ζ` (`Parameters`, `IsSolution`). The main theorem
assumes the birth rate `θ` nonnegative, `0 < δ < γ`, `δ < ω` and `σ < 𝓑`: the source's Assumption 3
with `𝓑` in place of its smallest transmission rate, and `θ ≥ 0`, which gives `σ = θ + γ + δ > δ`.
The natural death rate `ζ` cancels from `σ` and from `ω = θ + ψ`, and neither `ζ` nor `ψ` needs a
sign. Each lemma below states the hypotheses it uses.

* **Endemic equilibrium.** `Î = (b - √Δ) / (2 δ (𝓑 - δ))` and `R̂ = (1 - σ / 𝓑) - (1 - δ / 𝓑) Î`
  (`endemicI`, `endemicR`), with `b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)` and
  `Δ = b² - 4 δ ω (𝓑 - δ) (𝓑 - σ)`. Eliminating `R` from the equilibrium equations
  `𝓑 - σ = 𝓑 (I + R) - δ I` and `0 = γ I - ω R + δ R I` leaves the quadratic
  `δ (𝓑 - δ) I² - b I + ω (𝓑 - σ)`, which is positive at `I = 0` and negative at `I = 1`. So
  `Δ > 0` (`discriminant_pos`), the smaller root `Î` lies in `(0, 1)` (`endemicI_pos`,
  `endemicI_lt_one`), `(Î, R̂)` is the only solution of the equilibrium equations with `I ≤ 1`
  (`eq_endemic_of_eq`), `R̂ > 0` (`endemicR_pos`) and `Î + R̂ < 1` (`endemic_add_lt_one`).
* **Lyapunov function.** For `a = 𝓑 / (γ + δ R̂)` (`lyapunovWeight`) and
  `V(I, R) = (I - Î) + Î log (Î / I) + (a / 2) (R - R̂)²` (`lyapunov`),
  `(1 - Î / I) I' + a (R - R̂) R' = -(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²` for `I ≠ 0`, where
  `I'` and `R'` are the right-hand sides of the model at `(I, R)`. This identity
  (`orbital_identity`) uses only the equilibrium equations and `γ + δ R̂ ≠ 0`: the weight `a`
  cancels the cross terms. Along a solution it is the derivative of `V`
  (`IsSolution.hasDerivWithinAt_lyapunov`).
* **Global stability.** Under the hypotheses of the main theorem, the half-strip
  `(0, 1] × [0, ∞)` is forward invariant (`IsSolution.mem_Ioc_Ici`). The field points into each box
  `[0, 1] × [0, M]` with `γ ≤ M (ω - δ)`, so solutions starting there stay there
  (`IsSolution.mem_box`, through `MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward`), and then
  `I t ≥ e^{-(𝓑 M + σ) t} I 0` (`IsSolution.exp_mul_le_infected`). The square `(0, 1] × [0, 1]`
  is not used as the invariant region: at `(1, 1)` the rate of `R` is `γ + δ - ω`, which is
  positive when `γ + δ > ω`. On the half-strip
  the derivative of `V` is `≤ 0`, so `V` never exceeds its initial value (`IsSolution.lyapunov_le`),
  which keeps `I` away from `0`. Then the derivative is at most `-κ V` for some `κ > 0`, so
  `V → 0` by `le_exp_mul_of_hasDerivWithinAt_Ici`, and `(I, R) → (Î, R̂)`
  (`IsSolution.tendsto_endemic`). As `V` is continuous at `(Î, R̂)`, where it vanishes, the
  equilibrium is Lyapunov stable (`endemic_lyapunovStable`). Solutions exist from every state in
  `[0, 1] × [0, ∞)` (`exists_isSolution`, through
  `MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`).

The scalar Volterra function `g(a, x) = x - a - a log (x / a)` and its bounds come from
`MathlibExt.Biology.Epidemiology.SEIRVital` (`V = g(Î, I) + (a / 2) (R - R̂)²`) and
`MathlibExt.Biology.Epidemiology.SISVaccination.volterra_le_sq_div`.

## Main results

* `lyapunov_function`: under these hypotheses, `(Î, R̂)` is the unique solution of the equilibrium
  equations in `(0, 1] × [0, 1]`, with `Δ > 0` and `Î + R̂ ≤ 1`; along every solution with `I > 0`,
  `V` has derivative `-(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²`, which is `≤ 0` on
  `(0, 1] × [0, 1]` and vanishes there only at `(Î, R̂)`; solutions exist from every state in
  `(0, 1] × [0, 1]`; and `(Î, R̂)` is Lyapunov stable and attracts every solution starting in
  `(0, 1] × [0, 1]`.

## References

* J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible disease
  death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953: Section III.A
  (the model (7) and Assumption 3), Section III.C ((10)–(13)), Section III.D ((14), (15) and
  Remark 3) and the Appendix.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRSDiseaseMortality

/-- **Parameters of the normalized SIRS model with disease mortality.** The birth rate `θ`, the
natural death rate `ζ`, the recovery rate `γ`, the waning-immunity rate `ψ` and the disease death
rate `δ`. The model uses them through `g = θ - ζ`, `σ = g + γ + ζ + δ` and `ω = g + ψ + ζ`
(`Parameters.g`, `Parameters.σ`, `Parameters.ω`). Any real values are allowed.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible
disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953,
Section III.A (the rates `θ`, `ζ`, `γ`, `ψ` and `δ`, with `g := θ - ζ`, `σ := g + σ̄`,
`σ̄ := γ + ζ + δ`, `ω := g + ω̄` and `ω̄ := ψ + ζ`). -/
structure Parameters where
  /-- The birth rate `θ`. -/
  θ : ℝ
  /-- The natural death rate `ζ`. -/
  ζ : ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The waning-immunity rate `ψ`. -/
  ψ : ℝ
  /-- The disease death rate `δ`. -/
  δ : ℝ

namespace Parameters

-- The birth rate minus the natural death rate, `g = θ - ζ`.
def g (P : Parameters) : ℝ := P.θ - P.ζ

-- The rate `σ = g + γ + ζ + δ`.
def σ (P : Parameters) : ℝ := P.g + P.γ + P.ζ + P.δ

-- The rate `ω = g + ψ + ζ`.
def ω (P : Parameters) : ℝ := P.g + P.ψ + P.ζ

-- `σ = θ + γ + δ`: the natural death rate cancels (any real parameters).
theorem σ_eq (P : Parameters) : P.σ = P.θ + P.γ + P.δ := by
  simp only [σ, g]; ring

end Parameters

variable (P : Parameters) (𝓑 : ℝ)

-- The coefficient `b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)` of the equilibrium quadratic
-- `δ (𝓑 - δ) I² - b I + ω (𝓑 - σ)`.
def bCoeff : ℝ := P.γ * 𝓑 + P.ω * (𝓑 - P.δ) + P.δ * (𝓑 - P.σ)

-- The discriminant `Δ = b ^ 2 - 4 δ ω (𝓑 - δ) (𝓑 - σ)` of the equilibrium quadratic, Mathlib's
-- `discrim` of its coefficients.
def discriminant : ℝ := discrim (P.δ * (𝓑 - P.δ)) (-bCoeff P 𝓑) (P.ω * (𝓑 - P.σ))

/-- **Endemic infectious fraction of the normalized SIRS model with disease mortality.** For
parameters `P` and a transmission rate `𝓑`, `Î = (b - √Δ) / (2 δ (𝓑 - δ))`, where
`b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)` (`bCoeff`) and `Δ = b² - 4 δ ω (𝓑 - δ) (𝓑 - σ)`
(`discriminant`). The definition takes any real parameters and `𝓑`, with Lean's conventions
`√x = 0` for `x < 0` and `x / 0 = 0`.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible
disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953,
Section III.D, equation (15) (`Î_𝓑`, with `b_𝓑` and `∆`). -/
noncomputable def endemicI : ℝ := (bCoeff P 𝓑 - √(discriminant P 𝓑)) / (2 * P.δ * (𝓑 - P.δ))

/-- **Endemic recovered fraction of the normalized SIRS model with disease mortality.** For
parameters `P` and a transmission rate `𝓑`, `R̂ = (1 - σ / 𝓑) - (1 - δ / 𝓑) Î`, where
`Î = endemicI P 𝓑`. The definition takes any real parameters and `𝓑`, with Lean's convention
`x / 0 = 0`.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible
disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953,
Section III.D, equation (15) (`R̂_𝓑`). -/
noncomputable def endemicR : ℝ := (1 - P.σ / 𝓑) - (1 - P.δ / 𝓑) * endemicI P 𝓑

section Equilibrium

variable {P 𝓑}

-- `σ > δ` when `θ ≥ 0` and `γ > 0`.
theorem delta_lt_sigma (hθ : 0 ≤ P.θ) (hγ : 0 < P.γ) : P.δ < P.σ := by
  rw [P.σ_eq]; linarith

-- The value at `I = 1` of the equilibrium quadratic `δ (𝓑 - δ) I² - b I + ω (𝓑 - σ)` is
-- `-γ 𝓑 - (ω - δ) (σ - δ)` (any real parameters and `𝓑`).
private theorem quad_one :
    P.δ * (𝓑 - P.δ) - bCoeff P 𝓑 + P.ω * (𝓑 - P.σ) =
      -(P.γ * 𝓑) - (P.ω - P.δ) * (P.σ - P.δ) := by
  simp only [bCoeff]; ring

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`, the equilibrium quadratic is negative at `I = 1`.
private theorem quad_one_neg (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) :
    P.δ * (𝓑 - P.δ) - bCoeff P 𝓑 + P.ω * (𝓑 - P.σ) < 0 := by
  rw [quad_one]
  nlinarith [mul_pos (sub_pos.2 hδω) (sub_pos.2 hδσ), mul_nonneg hγ (hδ.trans (hδσ.trans hB)).le]

-- `Δ = b ^ 2 - 4 (δ (𝓑 - δ)) (ω (𝓑 - σ))` (any real parameters and `𝓑`).
private theorem discriminant_eq :
    discriminant P 𝓑 = bCoeff P 𝓑 ^ 2 - 4 * (P.δ * (𝓑 - P.δ)) * (P.ω * (𝓑 - P.σ)) := by
  simp only [discriminant, discrim]; ring

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: `Δ > 0`.
theorem discriminant_pos (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 ≤ P.γ)
    (hB : P.σ < 𝓑) : 0 < discriminant P 𝓑 := by
  have hA : 0 < P.δ * (𝓑 - P.δ) := mul_pos hδ (by linarith)
  have hC : 0 < P.ω * (𝓑 - P.σ) := mul_pos (by linarith) (by linarith)
  have h1 := quad_one_neg hδ hδω hδσ hγ hB
  have hb : P.δ * (𝓑 - P.δ) + P.ω * (𝓑 - P.σ) < bCoeff P 𝓑 := by linarith
  rw [discriminant_eq]
  nlinarith [sq_nonneg (P.δ * (𝓑 - P.δ) - P.ω * (𝓑 - P.σ))]

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: `√Δ < b`.
private theorem sqrt_discriminant_lt (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) : √(discriminant P 𝓑) < bCoeff P 𝓑 := by
  have hA : 0 < P.δ * (𝓑 - P.δ) := mul_pos hδ (by linarith)
  have hC : 0 < P.ω * (𝓑 - P.σ) := mul_pos (by linarith) (by linarith)
  have h1 := quad_one_neg hδ hδω hδσ hγ hB
  have hb : 0 < bCoeff P 𝓑 := by linarith
  rw [Real.sqrt_lt' hb, discriminant_eq]
  nlinarith [mul_pos hA hC]

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: `|b - 2 δ (𝓑 - δ)| < √Δ`, as the equilibrium
-- quadratic is negative at `I = 1`.
private theorem abs_sub_lt_sqrt_discriminant (hδ : 0 < P.δ) (hδω : P.δ < P.ω)
    (hδσ : P.δ < P.σ) (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) :
    |bCoeff P 𝓑 - 2 * (P.δ * (𝓑 - P.δ))| < √(discriminant P 𝓑) := by
  have hA : 0 < P.δ * (𝓑 - P.δ) := mul_pos hδ (by linarith)
  have h1 := quad_one_neg hδ hδω hδσ hγ hB
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rw [discriminant_eq]
  nlinarith

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: `0 < Î`.
theorem endemicI_pos (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 ≤ P.γ)
    (hB : P.σ < 𝓑) : 0 < endemicI P 𝓑 := by
  have hA : 0 < 2 * P.δ * (𝓑 - P.δ) := by
    have := mul_pos hδ (sub_pos.2 (hδσ.trans hB)); linarith
  have := sqrt_discriminant_lt hδ hδω hδσ hγ hB
  exact div_pos (by linarith) hA

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: `Î < 1`.
theorem endemicI_lt_one (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 ≤ P.γ)
    (hB : P.σ < 𝓑) : endemicI P 𝓑 < 1 := by
  have hA : 0 < 2 * P.δ * (𝓑 - P.δ) := by
    have := mul_pos hδ (sub_pos.2 (hδσ.trans hB)); linarith
  have := (abs_lt.1 (abs_sub_lt_sqrt_discriminant hδ hδω hδσ hγ hB)).2
  rw [endemicI, div_lt_one hA]
  linarith

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: the roots of the equilibrium quadratic
-- `δ (𝓑 - δ) I² - b I + ω (𝓑 - σ)` are `(b + √Δ) / (2 δ (𝓑 - δ))` and `Î`
-- (Mathlib's `quadratic_eq_zero_iff`).
private theorem quad_eq_zero_iff (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) (I : ℝ) :
    P.δ * (𝓑 - P.δ) * I ^ 2 - bCoeff P 𝓑 * I + P.ω * (𝓑 - P.σ) = 0 ↔
      I = (bCoeff P 𝓑 + √(discriminant P 𝓑)) / (2 * P.δ * (𝓑 - P.δ)) ∨ I = endemicI P 𝓑 := by
  have hA : P.δ * (𝓑 - P.δ) ≠ 0 := (mul_pos hδ (sub_pos.2 (hδσ.trans hB))).ne'
  have hs : discriminant P 𝓑 = √(discriminant P 𝓑) * √(discriminant P 𝓑) :=
    (Real.mul_self_sqrt (discriminant_pos hδ hδω hδσ hγ hB).le).symm
  have e : P.δ * (𝓑 - P.δ) * I ^ 2 - bCoeff P 𝓑 * I + P.ω * (𝓑 - P.σ) =
      P.δ * (𝓑 - P.δ) * (I * I) + -bCoeff P 𝓑 * I + P.ω * (𝓑 - P.σ) := by ring
  rw [e, quadratic_eq_zero_iff hA hs, neg_neg, endemicI, ← mul_assoc, sub_eq_add_neg]

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: the larger root `(b + √Δ) / (2 δ (𝓑 - δ))` of the
-- equilibrium quadratic exceeds `1`.
private theorem one_lt_large_root (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) :
    1 < (bCoeff P 𝓑 + √(discriminant P 𝓑)) / (2 * P.δ * (𝓑 - P.δ)) := by
  have hA : 0 < 2 * P.δ * (𝓑 - P.δ) := by
    have := mul_pos hδ (sub_pos.2 (hδσ.trans hB)); linarith
  have := (abs_lt.1 (abs_sub_lt_sqrt_discriminant hδ hδω hδσ hγ hB)).1
  rw [one_lt_div hA]
  linarith

-- For `𝓑 ≠ 0`: `𝓑 R̂ = (𝓑 - σ) - (𝓑 - δ) Î`.
private theorem mul_endemicR (hB0 : 𝓑 ≠ 0) :
    𝓑 * endemicR P 𝓑 = (𝓑 - P.σ) - (𝓑 - P.δ) * endemicI P 𝓑 := by
  rw [endemicR]; field_simp

-- A pair `(I, R)` with `𝓑 R = (𝓑 - σ) - (𝓑 - δ) I` that solves the second equilibrium equation
-- `0 = γ I - ω R + δ R I` is a root of the equilibrium quadratic (any real parameters, `𝓑`, `I`
-- and `R`).
private theorem quad_of_eq {I R : ℝ} (hR : 𝓑 * R = (𝓑 - P.σ) - (𝓑 - P.δ) * I)
    (h2 : 0 = P.γ * I - P.ω * R + P.δ * R * I) :
    P.δ * (𝓑 - P.δ) * I ^ 2 - bCoeff P 𝓑 * I + P.ω * (𝓑 - P.σ) = 0 := by
  have e : 𝓑 * (P.γ * I - P.ω * R + P.δ * R * I) = P.γ * 𝓑 * I + (P.δ * I - P.ω) * (𝓑 * R) := by
    ring
  rw [hR, ← h2, mul_zero] at e
  simp only [bCoeff]
  linear_combination e

-- For `𝓑 ≠ 0`: the endemic equilibrium solves the first equilibrium equation
-- `𝓑 - σ = 𝓑 (I + R) - δ I`.
theorem endemic_eq_infected (hB0 : 𝓑 ≠ 0) :
    𝓑 - P.σ = 𝓑 * (endemicI P 𝓑 + endemicR P 𝓑) - P.δ * endemicI P 𝓑 := by
  linear_combination -(mul_endemicR (P := P) hB0)

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: the endemic equilibrium solves the second
-- equilibrium equation `0 = γ I - ω R + δ R I`.
theorem endemic_eq_recovered (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) :
    0 = P.γ * endemicI P 𝓑 - P.ω * endemicR P 𝓑 + P.δ * endemicR P 𝓑 * endemicI P 𝓑 := by
  have hB0 : 𝓑 ≠ 0 := (hδ.trans (hδσ.trans hB)).ne'
  have hq := (quad_eq_zero_iff hδ hδω hδσ hγ hB _).2 (Or.inr rfl)
  have e : 𝓑 * (P.γ * endemicI P 𝓑 - P.ω * endemicR P 𝓑 + P.δ * endemicR P 𝓑 * endemicI P 𝓑) =
      P.γ * 𝓑 * endemicI P 𝓑 + (P.δ * endemicI P 𝓑 - P.ω) * (𝓑 * endemicR P 𝓑) := by ring
  rw [mul_endemicR hB0] at e
  have h0 : 𝓑 * (P.γ * endemicI P 𝓑 - P.ω * endemicR P 𝓑 + P.δ * endemicR P 𝓑 * endemicI P 𝓑) =
      0 := by
    rw [e]; simp only [bCoeff] at hq; linear_combination -hq
  exact ((mul_eq_zero.1 h0).resolve_left hB0).symm

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: `0 < R̂`.
theorem endemicR_pos (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ)
    (hB : P.σ < 𝓑) : 0 < endemicR P 𝓑 := by
  have hI := endemicI_pos hδ hδω hδσ hγ.le hB
  have hI1 := endemicI_lt_one hδ hδω hδσ hγ.le hB
  have h2 := endemic_eq_recovered hδ hδω hδσ hγ.le hB
  have hpos : 0 < P.ω - P.δ * endemicI P 𝓑 := by nlinarith
  have e : endemicR P 𝓑 * (P.ω - P.δ * endemicI P 𝓑) = P.γ * endemicI P 𝓑 := by linarith
  have hγI : 0 < P.γ * endemicI P 𝓑 := mul_pos hγ hI
  exact pos_of_mul_pos_left (e ▸ hγI) hpos.le

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: `Î + R̂ < 1`.
theorem endemic_add_lt_one (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 ≤ P.γ) (hB : P.σ < 𝓑) : endemicI P 𝓑 + endemicR P 𝓑 < 1 := by
  have hB0 : 0 < 𝓑 := hδ.trans (hδσ.trans hB)
  have hI1 := endemicI_lt_one hδ hδω hδσ hγ hB
  have h1 := endemic_eq_infected (P := P) hB0.ne'
  have : 𝓑 * (endemicI P 𝓑 + endemicR P 𝓑) < 𝓑 * 1 := by nlinarith
  exact lt_of_mul_lt_mul_left this hB0.le

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ ≥ 0`: a solution `(I, R)` of the equilibrium equations with
-- `I ≤ 1` is `(Î, R̂)` (no condition on the sign of `I` or on `R`).
theorem eq_endemic_of_eq (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 ≤ P.γ)
    (hB : P.σ < 𝓑) {I R : ℝ} (hI1 : I ≤ 1)
    (h1 : 𝓑 - P.σ = 𝓑 * (I + R) - P.δ * I) (h2 : 0 = P.γ * I - P.ω * R + P.δ * R * I) :
    I = endemicI P 𝓑 ∧ R = endemicR P 𝓑 := by
  have hB0 : 0 < 𝓑 := hδ.trans (hδσ.trans hB)
  have hR : 𝓑 * R = (𝓑 - P.σ) - (𝓑 - P.δ) * I := by linarith
  have hIeq : I = endemicI P 𝓑 := by
    rcases (quad_eq_zero_iff hδ hδω hδσ hγ hB I).1 (quad_of_eq hR h2) with h | h
    · have := one_lt_large_root hδ hδω hδσ hγ hB
      linarith
    · exact h
  refine ⟨hIeq, ?_⟩
  have hR' := mul_endemicR (P := P) hB0.ne'
  rw [← hIeq, ← hR] at hR'
  exact (mul_left_cancel₀ hB0.ne' hR').symm

end Equilibrium

/-! ### The model and the Lyapunov function -/

/-- **Solution of the normalized SIRS model with disease mortality.** For parameters `P` and a
transmission rate `𝓑`, the infectious and recovered fractions `I` and `R` solve the model on
`t ≥ 0`: at every `t ≥ 0`, `I' = (𝓑 S + δ I - σ) I` and `R' = γ I - ω R + δ R I`, where
`S = 1 - I - R` is the susceptible fraction, `σ = g + γ + ζ + δ`, `ω = g + ψ + ζ` and
`g = θ - ζ`. Derivatives are taken within `[0, ∞)`, so the one at `t = 0` is a right derivative.
The definition takes any real parameters and `𝓑`, and does not require `I` or `R` to lie in
`[0, 1]`.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible
disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953,
Section III.A, the model (7a)–(7b), with `S = 1 - I - R` for the fractions of the population.
The time domain `t ≥ 0` and the right derivative at `t = 0` are not stated in the cited
source. -/
structure IsSolution (I R : ℝ → ℝ) : Prop where
  /-- The infectious fraction changes at rate `(𝓑 S + δ I - σ) I`, with `S = 1 - I - R`. -/
  infected : ∀ t, 0 ≤ t →
    HasDerivWithinAt I ((𝓑 * (1 - I t - R t) + P.δ * I t - P.σ) * I t) (Ici 0) t
  /-- The recovered fraction changes at rate `γ I - ω R + δ R I`. -/
  recovered : ∀ t, 0 ≤ t →
    HasDerivWithinAt R (P.γ * I t - P.ω * R t + P.δ * R t * I t) (Ici 0) t

-- The weight `a = 𝓑 / (γ + δ R̂)` of the quadratic term of the Lyapunov function
-- (with `x / 0 = 0`).
noncomputable def lyapunovWeight : ℝ := 𝓑 / (P.γ + P.δ * endemicR P 𝓑)

/-- **Lyapunov function of the normalized SIRS model with disease mortality.** For parameters `P`
and a transmission rate `𝓑`, with `Î = endemicI P 𝓑`, `R̂ = endemicR P 𝓑` and
`a = 𝓑 / (γ + δ R̂)` (`lyapunovWeight`), `V(I, R) = (I - Î) + Î log (Î / I) + (a / 2) (R - R̂)²`.
The definition takes any real `I` and `R`, with Lean's conventions `x / 0 = 0`, `log 0 = 0` and
`log x = log |x|`.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible
disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953,
Section III.C, equation (12), with `a := β* / (γ + δ R*)`. The point `(I*, R*)` of (12) is taken
here, at `β* = 𝓑`, to be `(Î_𝓑, R̂_𝓑)` from equation (15) of Section III.D. -/
noncomputable def lyapunov (I R : ℝ) : ℝ :=
  (I - endemicI P 𝓑) + endemicI P 𝓑 * Real.log (endemicI P 𝓑 / I) +
    lyapunovWeight P 𝓑 / 2 * (R - endemicR P 𝓑) ^ 2

section Lyapunov

variable {P 𝓑}

open MathlibExt.Biology.Epidemiology.SEIRVital in
-- `V(I, R) = g(Î, I) + (a / 2) (R - R̂)²` with the Volterra function
-- `g(a, x) = x - a - a log (x / a)` (any real parameters, `𝓑`, `I` and `R`).
private theorem lyapunov_eq_volterra (I R : ℝ) :
    lyapunov P 𝓑 I R =
      volterra (endemicI P 𝓑) I + lyapunovWeight P 𝓑 / 2 * (R - endemicR P 𝓑) ^ 2 := by
  rw [lyapunov, volterra, ← inv_div, Real.log_inv]
  ring

-- The orbital-derivative identity (any real parameters and `𝓑`): for `Is`, `Rs` solving the
-- equilibrium equations at `𝓑`, with `γ + δ Rs ≠ 0` and weight `a = 𝓑 / (γ + δ Rs)`, and for any
-- `I ≠ 0` and `R`, `(1 - Is / I) I' + a (R - Rs) R' = -(𝓑 - δ) (I - Is)² - a (ω - δ I) (R - Rs)²`,
-- where `I'` and `R'` are the right-hand sides of the model at `(I, R)`.
theorem orbital_identity {Is Rs I R : ℝ} (h1 : 𝓑 - P.σ = 𝓑 * (Is + Rs) - P.δ * Is)
    (h2 : 0 = P.γ * Is - P.ω * Rs + P.δ * Rs * Is) (hden : P.γ + P.δ * Rs ≠ 0) (hI : I ≠ 0) :
    (1 - Is / I) * ((𝓑 * (1 - I - R) + P.δ * I - P.σ) * I) +
        𝓑 / (P.γ + P.δ * Rs) * (R - Rs) * (P.γ * I - P.ω * R + P.δ * R * I) =
      -(𝓑 - P.δ) * (I - Is) ^ 2 - 𝓑 / (P.γ + P.δ * Rs) * (P.ω - P.δ * I) * (R - Rs) ^ 2 := by
  set a := 𝓑 / (P.γ + P.δ * Rs) with ha_def
  have ha : a * (P.γ + P.δ * Rs) = 𝓑 := div_mul_cancel₀ 𝓑 hden
  have e1 : (1 - Is / I) * ((𝓑 * (1 - I - R) + P.δ * I - P.σ) * I) =
      (I - Is) * (𝓑 * (1 - I - R) + P.δ * I - P.σ) := by
    field_simp
  rw [e1]
  linear_combination (I - Is) * h1 - a * (R - Rs) * h2 + (I - Is) * (R - Rs) * ha

end Lyapunov

/-! ### Forward invariance and existence -/

section Invariance

variable {P 𝓑}

-- The vector field of the model on `Fin 2 → ℝ` (coordinate `0` is `I`, coordinate `1` is `R`).
private def field (P : Parameters) (𝓑 : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(𝓑 * (1 - y 0 - y 1) + P.δ * y 0 - P.σ) * y 0, P.γ * y 0 - P.ω * y 1 + P.δ * y 1 * y 0]

-- The field is `C¹` (any real parameters and `𝓑`).
private theorem contDiff_field : ContDiff ℝ 1 (field P 𝓑) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simp only [field, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [field, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

-- The corners `(0, 0)` and `(1, M)` of the box `[0, 1] × [0, M]`.
private def boxLo : Fin 2 → ℝ := ![0, 0]
private def boxHi (M : ℝ) : Fin 2 → ℝ := ![1, M]

-- Membership in the box `[0, 1] × [0, M]`, coordinate by coordinate.
private theorem mem_box_iff {M : ℝ} {y : Fin 2 → ℝ} :
    y ∈ Icc boxLo (boxHi M) ↔ (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ M) := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, boxLo, boxHi, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  tauto

-- For `M ≥ 0` the box is nonempty: `(0, 0) ≤ (1, M)`.
private theorem boxLo_le {M : ℝ} (hM : 0 ≤ M) : boxLo ≤ boxHi M := by
  simp only [Pi.le_def, Fin.forall_fin_two, boxLo, boxHi, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨zero_le_one, hM⟩

-- For `𝓑 ≥ 0`, `δ ≥ 0`, `γ ≥ 0`, `δ ≤ σ`, `M ≥ 0` and `γ ≤ M (ω - δ)`, the field points into the
-- box `[0, 1] × [0, M]` on its faces.
private theorem field_inward (hB : 0 ≤ 𝓑) (hδ : 0 ≤ P.δ) (hγ : 0 ≤ P.γ) (hδσ : P.δ ≤ P.σ)
    {M : ℝ} (hM : 0 ≤ M) (hγM : P.γ ≤ M * (P.ω - P.δ)) :
    ∀ y ∈ Icc boxLo (boxHi M), ∀ i,
      (y i = boxLo i → 0 ≤ field P 𝓑 y i) ∧ (y i = boxHi M i → field P 𝓑 y i ≤ 0) := by
  intro y hy i
  rw [mem_box_iff] at hy
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hy
  fin_cases i <;>
    simp only [field, boxLo, boxHi, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine ⟨fun h => by rw [h]; simp, fun h => ?_⟩
    rw [h]
    nlinarith [mul_nonneg hB h2]
  · refine ⟨fun h => by rw [h]; nlinarith, fun h => ?_⟩
    rw [h]
    nlinarith [mul_nonneg hγ (sub_nonneg.2 h1), mul_nonneg (mul_nonneg hδ hM) (sub_nonneg.2 h1)]

-- A solution on `[0, ∞)` is an integral curve of `field` on every `[0, b]`, as a map to
-- `Fin 2 → ℝ` (any real parameters, `𝓑` and `b`).
private theorem IsSolution.isIntegralCurveOn {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R) (b : ℝ) :
    IsIntegralCurveOn (fun t => ![I t, R t]) (fun _ => field P 𝓑) (Icc 0 b) := by
  intro t ht
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · simpa [field] using (h.infected t ht.1).mono Icc_subset_Ici_self
  · simpa [field] using (h.recovered t ht.1).mono Icc_subset_Ici_self

-- For `𝓑 ≥ 0`, `δ ≥ 0`, `γ ≥ 0`, `δ ≤ σ`, `M ≥ 0` and `γ ≤ M (ω - δ)`: a solution starting in
-- `[0, 1] × [0, M]` stays there for all `t ≥ 0`.
theorem IsSolution.mem_box {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R) (hB : 0 ≤ 𝓑) (hδ : 0 ≤ P.δ)
    (hγ : 0 ≤ P.γ) (hδσ : P.δ ≤ P.σ) {M : ℝ} (hM : 0 ≤ M) (hγM : P.γ ≤ M * (P.ω - P.δ))
    (hI0 : 0 ≤ I 0) (hI1 : I 0 ≤ 1) (hR0 : 0 ≤ R 0) (hRM : R 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    (0 ≤ I t ∧ I t ≤ 1) ∧ (0 ≤ R t ∧ R t ≤ M) := by
  have hF : LocallyLipschitz (field P 𝓑) := contDiff_field.locallyLipschitz
  have hx₀ : (fun t => ![I t, R t]) 0 ∈ Icc boxLo (boxHi M) := by
    rw [mem_box_iff]; simpa using ⟨⟨hI0, hI1⟩, hR0, hRM⟩
  have hmaps := MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward (boxLo_le hM) hF
    (field_inward hB hδ hγ hδσ hM hγM) (h.isIntegralCurveOn t) hx₀
  have := mem_box_iff.1 (hmaps ⟨ht, le_rfl⟩)
  simpa using this

-- For `𝓑 ≥ 0`, `δ ≥ 0`, `γ ≥ 0`, `δ ≤ σ`, `M ≥ 0` and `γ ≤ M (ω - δ)`: a solution starting in
-- `[0, 1] × [0, M]` has `I t ≥ e^{-(𝓑 M + σ) t} I 0` for all `t ≥ 0`.
theorem IsSolution.exp_mul_le_infected {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R) (hB : 0 ≤ 𝓑)
    (hδ : 0 ≤ P.δ) (hγ : 0 ≤ P.γ) (hδσ : P.δ ≤ P.σ) {M : ℝ} (hM : 0 ≤ M)
    (hγM : P.γ ≤ M * (P.ω - P.δ)) (hI0 : 0 ≤ I 0) (hI1 : I 0 ≤ 1) (hR0 : 0 ≤ R 0)
    (hRM : R 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) : Real.exp (-(𝓑 * M + P.σ) * t) * I 0 ≤ I t := by
  have hbox := fun τ (hτ : 0 ≤ τ) =>
    h.mem_box hB hδ hγ hδσ hM hγM hI0 hI1 hR0 hRM hτ
  have key := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun τ => -I τ)
    (u' := fun τ => -((𝓑 * (1 - I τ - R τ) + P.δ * I τ - P.σ) * I τ)) (a := 𝓑 * M + P.σ)
    (fun τ hτ => (h.infected τ hτ).neg) (fun τ hτ => by
      obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := hbox τ hτ
      have hc : 0 ≤ 𝓑 * (1 - I τ - R τ) + P.δ * I τ - P.σ + (𝓑 * M + P.σ) := by
        nlinarith [mul_nonneg hB (by linarith : (0 : ℝ) ≤ 1 - I τ - R τ + M), mul_nonneg hδ h0]
      nlinarith [mul_nonneg hc h0]) ht
  rw [mul_neg] at key
  linarith

-- For `𝓑 ≥ 0`, `δ ≥ 0`, `γ ≥ 0`, `δ ≤ σ` and `δ < ω`: from every `(I₀, R₀) ∈ [0, 1] × [0, ∞)`
-- there is a solution on `[0, ∞)`.
theorem exists_isSolution (hB : 0 ≤ 𝓑) (hδ : 0 ≤ P.δ) (hγ : 0 ≤ P.γ) (hδσ : P.δ ≤ P.σ)
    (hδω : P.δ < P.ω) {I₀ R₀ : ℝ} (hI0 : 0 ≤ I₀) (hI1 : I₀ ≤ 1) (hR0 : 0 ≤ R₀) :
    ∃ I R : ℝ → ℝ, IsSolution P 𝓑 I R ∧ I 0 = I₀ ∧ R 0 = R₀ := by
  set M := R₀ + P.γ / (P.ω - P.δ) with hM_def
  have hωδ : 0 < P.ω - P.δ := sub_pos.2 hδω
  have hM : 0 ≤ M := add_nonneg hR0 (div_nonneg hγ hωδ.le)
  have hγM : P.γ ≤ M * (P.ω - P.δ) := by
    rw [hM_def, add_mul, div_mul_cancel₀ _ hωδ.ne']
    nlinarith [mul_nonneg hR0 hωδ.le]
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc boxLo (boxHi M)))
    (contDiff_field (P := P) (𝓑 := 𝓑)).locallyLipschitz.locallyLipschitzOn
  have hx₀ : ![I₀, R₀] ∈ Icc boxLo (boxHi M) := by
    rw [mem_box_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨⟨hI0, hI1⟩, hR0, by rw [hM_def]; linarith [div_nonneg hγ hωδ.le]⟩
  obtain ⟨x, hx0, -, hx⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    (boxLo_le hM) hK (field_inward hB hδ hγ hδσ hM hγM) 0 hx₀
  refine ⟨fun t => x t 0, fun t => x t 1, ⟨fun t ht => ?_, fun t ht => ?_⟩, ?_, ?_⟩
  · have := (hasDerivAt_pi.1 (hx t ht) 0).hasDerivWithinAt (s := Ici 0)
    simpa [field] using this
  · have := (hasDerivAt_pi.1 (hx t ht) 1).hasDerivWithinAt (s := Ici 0)
    simpa [field] using this
  · simp [hx0]
  · simp [hx0]

end Invariance

/-! ### Stability of the endemic equilibrium -/

section Stability

variable {P 𝓑}

open MathlibExt.Biology.Epidemiology.SEIRVital

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: `γ + δ R̂ > 0`.
private theorem lyapunovWeight_den_pos (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 < P.γ) (hB : P.σ < 𝓑) : 0 < P.γ + P.δ * endemicR P 𝓑 := by
  have := endemicR_pos hδ hδω hδσ hγ hB
  positivity

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: the weight `a = 𝓑 / (γ + δ R̂)` is positive.
theorem lyapunovWeight_pos (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ)
    (hB : P.σ < 𝓑) : 0 < lyapunovWeight P 𝓑 :=
  div_pos (hδ.trans (hδσ.trans hB)) (lyapunovWeight_den_pos hδ hδω hδσ hγ hB)

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`, and any real `I` and `R`: `g(Î, I) ≤ V(I, R)`.
private theorem volterra_le_lyapunov (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 < P.γ) (hB : P.σ < 𝓑) (I R : ℝ) :
    volterra (endemicI P 𝓑) I ≤ lyapunov P 𝓑 I R := by
  rw [lyapunov_eq_volterra]
  have := lyapunovWeight_pos hδ hδω hδσ hγ hB
  have : 0 ≤ lyapunovWeight P 𝓑 / 2 * (R - endemicR P 𝓑) ^ 2 := by positivity
  linarith

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: along a solution at `𝓑`, at every `t ≥ 0` with
-- `I t ≠ 0`, `V(I, R)` has derivative `-(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²` within `[0, ∞)`.
theorem IsSolution.hasDerivWithinAt_lyapunov {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R)
    (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ) (hB : P.σ < 𝓑)
    {t : ℝ} (ht : 0 ≤ t) (hIt : I t ≠ 0) :
    HasDerivWithinAt (fun τ => lyapunov P 𝓑 (I τ) (R τ))
      (-(𝓑 - P.δ) * (I t - endemicI P 𝓑) ^ 2 -
        lyapunovWeight P 𝓑 * (P.ω - P.δ * I t) * (R t - endemicR P 𝓑) ^ 2) (Ici 0) t := by
  have hIs := (endemicI_pos hδ hδω hδσ hγ.le hB).ne'
  have hden := (lyapunovWeight_den_pos hδ hδω hδσ hγ hB).ne'
  have hV : (fun τ => lyapunov P 𝓑 (I τ) (R τ)) =
      fun τ => volterra (endemicI P 𝓑) (I τ) + lyapunovWeight P 𝓑 / 2 * (R τ - endemicR P 𝓑) ^ 2 :=
    funext fun τ => lyapunov_eq_volterra _ _
  rw [hV]
  have h1 := (hasDerivAt_volterra hIs hIt).comp_hasDerivWithinAt t (h.infected t ht)
  have h2 :=
    (((h.recovered t ht).sub_const (endemicR P 𝓑)).pow 2).const_mul (lyapunovWeight P 𝓑 / 2)
  have h3 := h1.add h2
  have hfun : (volterra (endemicI P 𝓑) ∘ I +
      fun y => lyapunovWeight P 𝓑 / 2 * ((fun x => R x - endemicR P 𝓑) ^ 2) y) =
      fun τ => volterra (endemicI P 𝓑) (I τ) +
        lyapunovWeight P 𝓑 / 2 * (R τ - endemicR P 𝓑) ^ 2 := rfl
  rw [hfun] at h3
  convert h3 using 1
  have hid := orbital_identity (R := R t)
    (endemic_eq_infected (P := P) (hδ.trans (hδσ.trans hB)).ne')
    (endemic_eq_recovered hδ hδω hδσ hγ.le hB) hden hIt
  simp only [lyapunovWeight]
  norm_num
  linear_combination -hid

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: a solution starting in `(0, 1] × [0, ∞)` stays in
-- `(0, 1] × [0, ∞)`.
theorem IsSolution.mem_Ioc_Ici {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R) (hδ : 0 < P.δ)
    (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ) (hB : P.σ < 𝓑) (hI0 : 0 < I 0)
    (hI1 : I 0 ≤ 1) (hR0 : 0 ≤ R 0) {t : ℝ} (ht : 0 ≤ t) : (0 < I t ∧ I t ≤ 1) ∧ 0 ≤ R t := by
  have hB0 : 0 ≤ 𝓑 := (hδ.trans (hδσ.trans hB)).le
  have hωδ : 0 < P.ω - P.δ := sub_pos.2 hδω
  set M := R 0 + P.γ / (P.ω - P.δ) with hM_def
  have hM : 0 ≤ M := add_nonneg hR0 (div_nonneg hγ.le hωδ.le)
  have hγM : P.γ ≤ M * (P.ω - P.δ) := by
    rw [hM_def, add_mul, div_mul_cancel₀ _ hωδ.ne']
    nlinarith [mul_nonneg hR0 hωδ.le]
  have hRM : R 0 ≤ M := by rw [hM_def]; linarith [div_nonneg hγ.le hωδ.le]
  have hbox := h.mem_box hB0 hδ.le hγ.le hδσ.le hM hγM hI0.le hI1 hR0 hRM ht
  have hexp := h.exp_mul_le_infected hB0 hδ.le hγ.le hδσ.le hM hγM hI0.le hI1 hR0 hRM ht
  exact ⟨⟨(mul_pos (Real.exp_pos _) hI0).trans_le hexp, hbox.1.2⟩, hbox.2.1⟩

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: along a solution starting in `(0, 1] × [0, ∞)`, and
-- for any real `κ` such that the derivative `-(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²` of `V` is
-- at most `-κ V` at `(I τ, R τ)` for every `τ ≥ 0`, `V(I t, R t) ≤ e^{-κ t} V(I 0, R 0)` for all
-- `t ≥ 0`.
private theorem IsSolution.lyapunov_le_exp {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R)
    (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ) (hB : P.σ < 𝓑)
    (hI0 : 0 < I 0) (hI1 : I 0 ≤ 1) (hR0 : 0 ≤ R 0) {κ : ℝ}
    (hκ : ∀ τ, 0 ≤ τ → -(𝓑 - P.δ) * (I τ - endemicI P 𝓑) ^ 2 -
      lyapunovWeight P 𝓑 * (P.ω - P.δ * I τ) * (R τ - endemicR P 𝓑) ^ 2 ≤
        -κ * lyapunov P 𝓑 (I τ) (R τ)) {t : ℝ} (ht : 0 ≤ t) :
    lyapunov P 𝓑 (I t) (R t) ≤ Real.exp (-κ * t) * lyapunov P 𝓑 (I 0) (R 0) :=
  le_exp_mul_of_hasDerivWithinAt_Ici (u := fun τ => lyapunov P 𝓑 (I τ) (R τ))
    (fun _ hτ => h.hasDerivWithinAt_lyapunov hδ hδω hδσ hγ hB hτ
      ((h.mem_Ioc_Ici hδ hδω hδσ hγ hB hI0 hI1 hR0 hτ).1.1.ne')) hκ ht

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: along a solution starting in `(0, 1] × [0, ∞)`, `V`
-- does not increase: `V(I t, R t) ≤ V(I 0, R 0)` for `t ≥ 0`.
theorem IsSolution.lyapunov_le {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R) (hδ : 0 < P.δ)
    (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ) (hB : P.σ < 𝓑) (hI0 : 0 < I 0)
    (hI1 : I 0 ≤ 1) (hR0 : 0 ≤ R 0) {t : ℝ} (ht : 0 ≤ t) :
    lyapunov P 𝓑 (I t) (R t) ≤ lyapunov P 𝓑 (I 0) (R 0) := by
  have ha := lyapunovWeight_pos hδ hδω hδσ hγ hB
  have := h.lyapunov_le_exp hδ hδω hδσ hγ hB hI0 hI1 hR0 (κ := 0) (fun τ hτ => by
    have hb := h.mem_Ioc_Ici hδ hδω hδσ hγ hB hI0 hI1 hR0 hτ
    have h1 : 0 ≤ (𝓑 - P.δ) * (I τ - endemicI P 𝓑) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ lyapunovWeight P 𝓑 * (P.ω - P.δ * I τ) * (R τ - endemicR P 𝓑) ^ 2 :=
      mul_nonneg (mul_nonneg ha.le (by nlinarith)) (sq_nonneg _)
    nlinarith) ht
  simpa using this

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: every solution starting in `(0, 1] × [0, ∞)` converges
-- to the endemic equilibrium `(Î, R̂)`.
theorem IsSolution.tendsto_endemic {I R : ℝ → ℝ} (h : IsSolution P 𝓑 I R) (hδ : 0 < P.δ)
    (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ) (hγ : 0 < P.γ) (hB : P.σ < 𝓑) (hI0 : 0 < I 0)
    (hI1 : I 0 ≤ 1) (hR0 : 0 ≤ R 0) :
    Tendsto (fun t => (I t, R t)) atTop (𝓝 (endemicI P 𝓑, endemicR P 𝓑)) := by
  have hIs := endemicI_pos hδ hδω hδσ hγ.le hB
  have hIs1 := endemicI_lt_one hδ hδω hδσ hγ.le hB
  have ha := lyapunovWeight_pos hδ hδω hδσ hγ hB
  have hbd := fun τ (hτ : 0 ≤ τ) => h.mem_Ioc_Ici hδ hδω hδσ hγ hB hI0 hI1 hR0 hτ
  set C := lyapunov P 𝓑 (I 0) (R 0) with hC_def
  set m := endemicI P 𝓑 * Real.exp (-(C + endemicI P 𝓑) / endemicI P 𝓑) with hm_def
  have hm : 0 < m := mul_pos hIs (Real.exp_pos _)
  -- A sublevel bound on `V` keeps `I` above `m`.
  have hlow : ∀ τ, 0 ≤ τ → m ≤ I τ := fun τ hτ =>
    le_of_volterra_le hIs (hbd τ hτ).1.1
      ((volterra_le_lyapunov hδ hδω hδσ hγ hB _ _).trans
        (h.lyapunov_le hδ hδω hδσ hγ hB hI0 hI1 hR0 hτ))
  set κ := min ((𝓑 - P.δ) * m) (2 * (P.ω - P.δ)) with hκ_def
  have hBδ : 0 < 𝓑 - P.δ := by linarith
  have hκ : 0 < κ := lt_min (mul_pos hBδ hm) (by linarith)
  -- On the visited states, the derivative of `V` is at most `-κ V`.
  have hdec : ∀ τ, 0 ≤ τ → lyapunov P 𝓑 (I τ) (R τ) ≤ Real.exp (-κ * τ) * C :=
    fun τ hτ => h.lyapunov_le_exp hδ hδω hδσ hγ hB hI0 hI1 hR0 (κ := κ) (fun s hs => by
      obtain ⟨⟨hx0, hx1⟩, -⟩ := hbd s hs
      have hmx := hlow s hs
      have hvol := MathlibExt.Biology.Epidemiology.SISVaccination.volterra_le_sq_div hIs hx0
      set q := (I s - endemicI P 𝓑) ^ 2 / I s with hq_def
      have hq : q * I s = (I s - endemicI P 𝓑) ^ 2 := div_mul_cancel₀ _ hx0.ne'
      have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) hx0.le
      have hκ1 : κ ≤ (𝓑 - P.δ) * m := min_le_left _ _
      have hκ2 : κ ≤ 2 * (P.ω - P.δ) := min_le_right _ _
      have e1 : κ * q ≤ (𝓑 - P.δ) * (I s - endemicI P 𝓑) ^ 2 := by
        calc κ * q ≤ (𝓑 - P.δ) * m * q := mul_le_mul_of_nonneg_right hκ1 hq0
          _ ≤ (𝓑 - P.δ) * I s * q := by
            apply mul_le_mul_of_nonneg_right _ hq0
            exact mul_le_mul_of_nonneg_left hmx hBδ.le
          _ = (𝓑 - P.δ) * (I s - endemicI P 𝓑) ^ 2 := by rw [← hq]; ring
      have e2 : κ * (lyapunovWeight P 𝓑 / 2 * (R s - endemicR P 𝓑) ^ 2) ≤
          lyapunovWeight P 𝓑 * (P.ω - P.δ * I s) * (R s - endemicR P 𝓑) ^ 2 := by
        have h3 : κ * (lyapunovWeight P 𝓑 / 2) ≤ lyapunovWeight P 𝓑 * (P.ω - P.δ * I s) := by
          nlinarith [mul_le_mul_of_nonneg_left hx1 hδ.le]
        have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (R s - endemicR P 𝓑))
        linarith
      rw [lyapunov_eq_volterra]
      nlinarith [mul_le_mul_of_nonneg_left hvol hκ.le]) hτ
  have hexp : Tendsto (fun τ => Real.exp (-κ * τ) * C) atTop (𝓝 0) := by
    have he : Tendsto (fun τ => Real.exp (-κ * τ)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
      refine this.congr fun τ => ?_
      simp [neg_mul]
    simpa using he.mul_const C
  -- `(f τ - c)² ≤ k e^{-κ τ} C` for `τ ≥ 0` forces `f → c`.
  have conv : ∀ (f : ℝ → ℝ) (c k : ℝ),
      (∀ τ, 0 ≤ τ → (f τ - c) ^ 2 ≤ k * (Real.exp (-κ * τ) * C)) → Tendsto f atTop (𝓝 c) := by
    intro f c k hf
    have hg : Tendsto (fun τ => √(k * (Real.exp (-κ * τ) * C))) atTop (𝓝 0) := by
      simpa using (hexp.const_mul k).sqrt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (hf τ hτ)
  refine (conv I _ 2 fun τ hτ => ?_).prodMk_nhds (conv R _ (2 / lyapunovWeight P 𝓑) fun τ hτ => ?_)
  · obtain ⟨⟨hx0, hx1⟩, -⟩ := hbd τ hτ
    have h1 := sq_le_volterra hIs hx0 hIs1.le hx1
    have h2 := (volterra_le_lyapunov hδ hδω hδσ hγ hB (I τ) (R τ)).trans (hdec τ hτ)
    nlinarith
  · obtain ⟨⟨hx0, -⟩, -⟩ := hbd τ hτ
    have h1 := hdec τ hτ
    have h2 := volterra_nonneg hIs hx0
    rw [lyapunov_eq_volterra] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith

-- For `0 < δ < ω`, `δ < σ < 𝓑` and `γ > 0`: the endemic equilibrium is Lyapunov stable. For every
-- `ε > 0` there is `η > 0` such that every solution with `dist (I 0, R 0) (Î, R̂) < η` stays within
-- `ε` of `(Î, R̂)` for all `t ≥ 0` (sup distance on `ℝ × ℝ`).
theorem endemic_lyapunovStable (hδ : 0 < P.δ) (hδω : P.δ < P.ω) (hδσ : P.δ < P.σ)
    (hγ : 0 < P.γ) (hB : P.σ < 𝓑) :
    ∀ ε > 0, ∃ η > 0, ∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R →
      dist (I 0, R 0) (endemicI P 𝓑, endemicR P 𝓑) < η →
        ∀ t, 0 ≤ t → dist (I t, R t) (endemicI P 𝓑, endemicR P 𝓑) < ε := by
  have hIs := endemicI_pos hδ hδω hδσ hγ.le hB
  have hIs1 := endemicI_lt_one hδ hδω hδσ hγ.le hB
  have hRs := endemicR_pos hδ hδω hδσ hγ hB
  have ha := lyapunovWeight_pos hδ hδω hδσ hγ hB
  intro ε hε
  -- `V` is continuous at the equilibrium, where it vanishes.
  have hcont : ContinuousAt (fun p : ℝ × ℝ => lyapunov P 𝓑 p.1 p.2)
      (endemicI P 𝓑, endemicR P 𝓑) := by
    unfold lyapunov
    fun_prop (disch := (simp only; first | exact hIs.ne' |
      exact (div_self hIs.ne').symm ▸ one_ne_zero))
  have hV0 : lyapunov P 𝓑 (endemicI P 𝓑) (endemicR P 𝓑) = 0 := by
    simp [lyapunov, div_self hIs.ne']
  set ν := min (ε ^ 2 / 2) (lyapunovWeight P 𝓑 * ε ^ 2 / 2) with hν_def
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  obtain ⟨η₁, hη₁, hη₁V⟩ := Metric.continuousAt_iff.1 hcont ν hν
  set r := min (min (endemicI P 𝓑) (1 - endemicI P 𝓑)) (endemicR P 𝓑) with hr_def
  have hr : 0 < r := lt_min (lt_min hIs (by linarith)) hRs
  refine ⟨min η₁ r, lt_min hη₁ hr, fun I R h hd t ht => ?_⟩
  have hd₁ : dist (I 0, R 0) (endemicI P 𝓑, endemicR P 𝓑) < η₁ := hd.trans_le (min_le_left _ _)
  have hdr : dist (I 0, R 0) (endemicI P 𝓑, endemicR P 𝓑) < r := hd.trans_le (min_le_right _ _)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdr
  obtain ⟨hdI, hdR⟩ := hdr
  have hI0 : 0 < I 0 := by
    have := (abs_lt.1 hdI).1
    have : r ≤ endemicI P 𝓑 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hI1 : I 0 ≤ 1 := by
    have := (abs_lt.1 hdI).2
    have : r ≤ 1 - endemicI P 𝓑 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hR0 : 0 ≤ R 0 := by
    have := (abs_lt.1 hdR).1
    have : r ≤ endemicR P 𝓑 := min_le_right _ _
    linarith
  have hVinit : lyapunov P 𝓑 (I 0) (R 0) < ν := by
    have := hη₁V hd₁
    rw [hV0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hVt := (h.lyapunov_le hδ hδω hδσ hγ hB hI0 hI1 hR0 ht).trans_lt hVinit
  obtain ⟨⟨hx0, hx1⟩, -⟩ := h.mem_Ioc_Ici hδ hδω hδσ hγ hB hI0 hI1 hR0 ht
  have hvol := volterra_le_lyapunov hδ hδω hδσ hγ hB (I t) (R t)
  have hsqI := sq_le_volterra hIs hx0 hIs1.le hx1
  have hν1 : ν ≤ ε ^ 2 / 2 := min_le_left _ _
  have hν2 : ν ≤ lyapunovWeight P 𝓑 * ε ^ 2 / 2 := min_le_right _ _
  have hI : (I t - endemicI P 𝓑) ^ 2 < ε ^ 2 := by nlinarith
  have hR : (R t - endemicR P 𝓑) ^ 2 < ε ^ 2 := by
    have h2 := volterra_nonneg hIs hx0
    have h3 := hVt
    rw [lyapunov_eq_volterra] at h3
    have h4 : lyapunovWeight P 𝓑 * (R t - endemicR P 𝓑) ^ 2 < lyapunovWeight P 𝓑 * ε ^ 2 := by
      nlinarith
    exact lt_of_mul_lt_mul_left h4 ha.le
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨abs_lt_of_sq_lt_sq hI hε.le, abs_lt_of_sq_lt_sq hR hε.le⟩

end Stability

/-! ### The Lyapunov function and global stability -/

/-- **Lyapunov function for the normalized SIRS model with disease mortality.** Let the birth rate
`θ` be nonnegative, `0 < δ < γ`, `δ < ω` and `σ < 𝓑`, where `σ = g + γ + ζ + δ`, `ω = g + ψ + ζ`
and `g = θ - ζ`, for any real natural death rate `ζ` and waning-immunity rate `ψ`. Write
`Î = endemicI P 𝓑 = (b - √Δ) / (2 δ (𝓑 - δ))` and
`R̂ = endemicR P 𝓑 = (1 - σ / 𝓑) - (1 - δ / 𝓑) Î`, with `b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)` and
`Δ = b² - 4 δ ω (𝓑 - δ) (𝓑 - σ)` (`discriminant P 𝓑`); `a = 𝓑 / (γ + δ R̂)` (`lyapunovWeight P 𝓑`);
`V = lyapunov P 𝓑`, so `V(I, R) = (I - Î) + Î log (Î / I) + (a / 2) (R - R̂)²`; and
`W(I, R) = -(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²`. A solution is a pair `(I, R)` with
`IsSolution P 𝓑 I R`: the model's equations at every `t ≥ 0`, with derivatives within `[0, ∞)`.
Then:

1. `Δ > 0`; `(Î, R̂)` lies in `(0, 1] × [0, 1]` and solves `𝓑 - σ = 𝓑 (I + R) - δ I` and
   `0 = γ I - ω R + δ R I`; it is the only solution of these two equations in `(0, 1] × [0, 1]`;
   and `Î + R̂ ≤ 1`.
2. For the transmission rate `β* = 𝓑`, with endemic equilibrium `(Î, R̂)`: along every solution,
   at every time `t ≥ 0` with `I t > 0`, the function `τ ↦ V(I τ, R τ)` has derivative
   `W(I t, R t)` within `[0, ∞)` (a right derivative at `t = 0`).
3. For every `(I, R) ∈ (0, 1] × [0, 1]`, `W(I, R) ≤ 0`, with equality only at `(Î, R̂)`.
4. From every initial state in `(0, 1] × [0, 1]` there is a solution.
5. `(Î, R̂)` is Lyapunov stable: for every `ε > 0` there is `η > 0` such that every solution whose
   initial state lies within distance `η` of `(Î, R̂)` stays within distance `ε` of it at every
   time `t ≥ 0` (the sup distance on `ℝ × ℝ`).
6. Every solution whose initial state lies in `(0, 1] × [0, 1]` converges to `(Î, R̂)`.

Items 5 and 6 make `(Î, R̂)` globally asymptotically stable on `(0, 1] × [0, 1]`.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible
disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953. The
model (7) and Assumption 3 (`δ > 0`, `δ < ω`, `δ < γ`, `σ < β⃗₁`) are in Section III.A, where `θ`
is a birth rate. Item 1 is Remark 3 with the equations (14) and the formulas (15) of
Section III.D, stated there for `𝓑` in `[β⃗₁, β⃗ₙ]`, and proved in the Appendix, which uses
`σ = σ̄ + g > δ` and whose (29) bounds `Δ` below by `(γ 𝓑)² + 2 γ 𝓑 (ω (𝓑 - δ) + δ (𝓑 - σ))`,
so that `Î` is real. Items 2 and 3 are
(10)–(13) of Section III.C, which concludes from them that `V` is a Lyapunov function on
`(0, 1] × [0, 1]`, to establish the asymptotic stability of `(I*, R*)`. Item 4 and the proofs of
items 5 and 6 (Lyapunov's direct method on the forward-invariant set `(0, 1] × [0, ∞)`) are
standard; not stated in the cited source. -/
theorem lyapunov_function (P : Parameters) (hθ : 0 ≤ P.θ) (hδ : 0 < P.δ) (hδω : P.δ < P.ω)
    (hδγ : P.δ < P.γ) {𝓑 : ℝ} (hB : P.σ < 𝓑) :
    (0 < discriminant P 𝓑 ∧
      (0 < endemicI P 𝓑 ∧ endemicI P 𝓑 ≤ 1) ∧ (0 ≤ endemicR P 𝓑 ∧ endemicR P 𝓑 ≤ 1) ∧
      𝓑 - P.σ = 𝓑 * (endemicI P 𝓑 + endemicR P 𝓑) - P.δ * endemicI P 𝓑 ∧
      0 = P.γ * endemicI P 𝓑 - P.ω * endemicR P 𝓑 + P.δ * endemicR P 𝓑 * endemicI P 𝓑 ∧
      (∀ I R : ℝ, 0 < I → I ≤ 1 → 0 ≤ R → R ≤ 1 →
        𝓑 - P.σ = 𝓑 * (I + R) - P.δ * I → 0 = P.γ * I - P.ω * R + P.δ * R * I →
          I = endemicI P 𝓑 ∧ R = endemicR P 𝓑) ∧
      endemicI P 𝓑 + endemicR P 𝓑 ≤ 1) ∧
    (∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R → ∀ t, 0 ≤ t → 0 < I t →
      HasDerivWithinAt (fun τ => lyapunov P 𝓑 (I τ) (R τ))
        (-(𝓑 - P.δ) * (I t - endemicI P 𝓑) ^ 2 -
          lyapunovWeight P 𝓑 * (P.ω - P.δ * I t) * (R t - endemicR P 𝓑) ^ 2) (Ici 0) t) ∧
    (∀ I R : ℝ, 0 < I → I ≤ 1 → 0 ≤ R → R ≤ 1 →
      -(𝓑 - P.δ) * (I - endemicI P 𝓑) ^ 2 -
          lyapunovWeight P 𝓑 * (P.ω - P.δ * I) * (R - endemicR P 𝓑) ^ 2 ≤ 0 ∧
        (-(𝓑 - P.δ) * (I - endemicI P 𝓑) ^ 2 -
            lyapunovWeight P 𝓑 * (P.ω - P.δ * I) * (R - endemicR P 𝓑) ^ 2 = 0 ↔
          I = endemicI P 𝓑 ∧ R = endemicR P 𝓑)) ∧
    (∀ I₀ R₀ : ℝ, 0 < I₀ → I₀ ≤ 1 → 0 ≤ R₀ → R₀ ≤ 1 →
      ∃ I R : ℝ → ℝ, IsSolution P 𝓑 I R ∧ I 0 = I₀ ∧ R 0 = R₀) ∧
    (∀ ε > 0, ∃ η > 0, ∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R →
      dist (I 0, R 0) (endemicI P 𝓑, endemicR P 𝓑) < η →
        ∀ t, 0 ≤ t → dist (I t, R t) (endemicI P 𝓑, endemicR P 𝓑) < ε) ∧
    (∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R → 0 < I 0 → I 0 ≤ 1 → 0 ≤ R 0 → R 0 ≤ 1 →
      Tendsto (fun t => (I t, R t)) atTop (𝓝 (endemicI P 𝓑, endemicR P 𝓑))) := by
  have hγ : 0 < P.γ := hδ.trans hδγ
  have hδσ := delta_lt_sigma hθ hγ
  have hIs := endemicI_pos hδ hδω hδσ hγ.le hB
  have hIs1 := endemicI_lt_one hδ hδω hδσ hγ.le hB
  have hRs := endemicR_pos hδ hδω hδσ hγ hB
  have hsum := endemic_add_lt_one hδ hδω hδσ hγ.le hB
  have ha := lyapunovWeight_pos hδ hδω hδσ hγ hB
  have hBδ : 0 < 𝓑 - P.δ := by linarith
  refine ⟨⟨discriminant_pos hδ hδω hδσ hγ.le hB, ⟨hIs, hIs1.le⟩, ⟨hRs.le, by linarith⟩,
      endemic_eq_infected (hδ.trans (hδσ.trans hB)).ne', endemic_eq_recovered hδ hδω hδσ hγ.le hB,
      fun I R _ hI1 _ _ h1 h2 => eq_endemic_of_eq hδ hδω hδσ hγ.le hB hI1 h1 h2, hsum.le⟩,
    fun I R h t ht hIt => h.hasDerivWithinAt_lyapunov hδ hδω hδσ hγ hB ht hIt.ne',
    fun I R _ hI1 _ _ => ?_,
    fun I₀ R₀ hI0 hI1 hR0 _ => exists_isSolution (hδ.trans (hδσ.trans hB)).le hδ.le hγ.le
      hδσ.le hδω hI0.le hI1 hR0,
    endemic_lyapunovStable hδ hδω hδσ hγ hB,
    fun I R h hI0 hI1 hR0 _ => h.tendsto_endemic hδ hδω hδσ hγ hB hI0 hI1 hR0⟩
  have hωI : 0 < P.ω - P.δ * I := by nlinarith
  have h1 : 0 ≤ (𝓑 - P.δ) * (I - endemicI P 𝓑) ^ 2 := mul_nonneg hBδ.le (sq_nonneg _)
  have h2 : 0 ≤ lyapunovWeight P 𝓑 * (P.ω - P.δ * I) * (R - endemicR P 𝓑) ^ 2 :=
    mul_nonneg (mul_nonneg ha.le hωI.le) (sq_nonneg _)
  refine ⟨by linarith, fun h0 => ?_, fun ⟨hI, hR⟩ => by rw [hI, hR]; ring⟩
  have e1 : (𝓑 - P.δ) * (I - endemicI P 𝓑) ^ 2 = 0 := by linarith
  have e2 : lyapunovWeight P 𝓑 * (P.ω - P.δ * I) * (R - endemicR P 𝓑) ^ 2 = 0 := by linarith
  have e1' := (mul_eq_zero.1 e1).resolve_left hBδ.ne'
  have e2' := (mul_eq_zero.1 e2).resolve_left (mul_pos ha hωI).ne'
  exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e1'),
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e2')⟩

end Domains.Biology.Epidemiology.SIRSDiseaseMortality
