/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The Sunyaev–Zel'dovich spectral distortion -/

open Set Filter Real MeasureTheory
open scoped Topology

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The Kompaneets operator in the limit `T_e ≫ T_γ`, in the variable `y`:
`K[n](x) = x⁻² d/dx (x⁴ dn/dx)`. -/
def cosmoKompaneets (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun s => s ^ 4 * deriv n s) x / x ^ 2

/-- The thermal Sunyaev–Zel'dovich spectral function
`x eˣ (eˣ - 1)⁻² (x coth (x/2) - 4)`, with `coth = cosh/sinh`. -/
def cosmoSZKernel (x : ℝ) : ℝ :=
  x * exp x / (exp x - 1) ^ 2 * (x * (cosh (x / 2) / sinh (x / 2)) - 4)

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Sunyaev–Zel'dovich distortion.** CMB photons with Planck occupation number
`n₀(x) = (eˣ - 1)⁻¹`, `x = hν/(k_B T_γ)`, cross an optically thin cloud of thermal,
non-relativistic electrons with `T_e ≫ T_γ` (Thomson regime); with the Compton parameter
`y = ∫ σ_T n_e (k_B T_e/m_e c²) dl`, the Kompaneets equation reduces to
`∂_y n = x⁻² ∂_x(x⁴ ∂_x n)` (`cosmoKompaneets`), so to first order in `y` the distortion is
`Δn = y K[n₀]`. Then:

* `K[n₀](x) = x eˣ (eˣ - 1)⁻² (x coth (x/2) - 4)` (`cosmoSZKernel`) for `x > 0`, so
  `Δn = y · cosmoSZKernel x` and `ΔI_ν = (2(k_B T_γ)³/(hc)²) y x⁴eˣ(eˣ-1)⁻²(x coth(x/2) - 4)`;
* photon number is conserved: `∫₀^∞ x² Δn dx = 0`;
* the energy density rises by `Δu/u = 4y`: `∫₀^∞ x³ Δn dx = 4y ∫₀^∞ x³ n₀ dx`;
* Rayleigh–Jeans decrement: a temperature shift `δ` changes `n₀` by `-x n₀'(x) δ`, and
  `Δn / (-x n₀') → -2y` as `x → 0⁺`, i.e. `ΔT/T_γ = -2y`;
* `Δn` changes sign exactly once, at the unique root `x₀ ∈ (3.83, 3.84)` of `x coth(x/2) = 4`:
  the kernel is negative on `(0, x₀)` and positive on `(x₀, ∞)` (the null near `217` GHz).

Sources: Ya. B. Zel'dovich and R. A. Sunyaev, "The interaction of matter and radiation in a
hot-model universe", Astrophys. Space Sci. 4 (1969), 301–316; R. A. Sunyaev and Ya. B. Zel'dovich,
"Small-scale fluctuations of relic radiation", Astrophys. Space Sci. 7 (1970), 3–19,
https://doi.org/10.1007/BF00653471; R. A. Sunyaev and Ya. B. Zel'dovich, Comments Astrophys.
Space Phys. 4 (1972), 173; A. S. Kompaneets, Soviet Physics JETP 4 (1957), 730. -/
public theorem_wanted sunyaev_zeldovich_distortion (y : ℝ) :
    let n₀ := fun x : ℝ => 1 / (exp x - 1)
    let Δn := fun x : ℝ => y * cosmoSZKernel x
    (∀ x : ℝ, 0 < x → cosmoKompaneets n₀ x = cosmoSZKernel x) ∧
    ∫ x in Ioi 0, x ^ 2 * Δn x = 0 ∧
    ∫ x in Ioi 0, x ^ 3 * Δn x = 4 * y * ∫ x in Ioi 0, x ^ 3 * n₀ x ∧
    Tendsto (fun x => Δn x / (-x * deriv n₀ x)) (𝓝[>] 0) (𝓝 (-2 * y)) ∧
    ∃! x₀ : ℝ, 0 < x₀ ∧ x₀ * (cosh (x₀ / 2) / sinh (x₀ / 2)) = 4 ∧
      3.83 < x₀ ∧ x₀ < 3.84 ∧
      (∀ x ∈ Ioo 0 x₀, cosmoSZKernel x < 0) ∧ ∀ x ∈ Ioi x₀, 0 < cosmoSZKernel x

end WantedExt.Physics.Cosmology
