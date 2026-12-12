/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Microvascular oxygen transport: the Krogh–Erlang tissue cylinder

Formal target statements for Krogh's tissue cylinder theorem (Krogh 1919, with the radial formula
due to A. K. Erlang). A capillary of radius `rc > 0` supplies a coaxial sleeve of respiring tissue
of outer radius `R > rc`. The tissue has Krogh oxygen permeability `K > 0` (diffusivity times
solubility) and consumes oxygen at the uniform zero-order rate `M > 0`; the oxygen partial
pressure equals `pc` at the capillary wall, and the radial flux vanishes at the outer boundary.
The steady axisymmetric diffusion–consumption boundary value problem

  `(K / r) * d/dr (r * dp/dr) = M` for `rc < r < R`, `p rc = pc`, `dp/dr (R) = 0`

has the unique solution

  `p r = pc - (M / (4 * K)) * (2 * R ^ 2 * log (r / rc) - (r ^ 2 - rc ^ 2))`,

which is strictly decreasing on `[rc, R]` and so attains its minimum at the outer boundary (the
lethal corner). The value there is `pc - (M / (4 * K)) * Φ R` with
`Φ R = 2 * R ^ 2 * log (R / rc) - (R ^ 2 - rc ^ 2)`; it is positive exactly when `R` lies below the
critical radius `Rmax`, the unique root `Rmax > rc` of `Φ Rmax = 4 * K * pc / M`, and it vanishes
exactly at `R = Rmax`.

The differential equation is stated in flux form: for the radial gradient `w = dp/dr`, the function
`s ↦ s * w s` has derivative `r * M / K` at `r`, which for `r > 0` and `K ≠ 0` is the equation
`(K / r) * d/dr (r * w r) = M`. In the uniqueness statement the gradient is a derivative of the
profile within `[rc, R]`, so the outer condition `w R = 0` constrains a one-sided derivative.

Sources:
- A. Krogh, *The number and distribution of capillaries in muscles with calculations of the oxygen
  pressure head necessary for supplying the tissue*, J. Physiol. 52 (1919), 409–415.
- A. S. Popel, *Theory of oxygen transport to tissue*, Crit. Rev. Biomed. Eng. 17 (1989), 257–321.
-/

@[expose] public section

namespace WantedExt.Biology.MicrovascularOxygenTransportWanted

/-- The Krogh–Erlang oxygen partial pressure at radius `r` in a tissue cylinder of capillary
radius `rc` and outer radius `R`, with capillary wall partial pressure `pc`, zero-order oxygen
consumption rate `M` and Krogh oxygen permeability `K`:
`pc - M / (4 * K) * (2 * R ^ 2 * Real.log (r / rc) - (r ^ 2 - rc ^ 2))` (Krogh 1919). -/
noncomputable def kroghErlangPressure (pc M K rc R r : ℝ) : ℝ :=
  pc - M / (4 * K) * (2 * R ^ 2 * Real.log (r / rc) - (r ^ 2 - rc ^ 2))

/-- The radial gradient of the Krogh–Erlang partial pressure at radius `r` in a tissue cylinder of
outer radius `R`, with consumption rate `M` and permeability `K`:
`-(M / (2 * K)) * (R ^ 2 / r - r)`. For `r > 0` it is the derivative in `r` of
`kroghErlangPressure pc M K rc R r`, and it vanishes at `r = R`. -/
noncomputable def kroghErlangGradient (M K R r : ℝ) : ℝ :=
  -(M / (2 * K)) * (R ^ 2 / r - r)

/-- The Krogh–Erlang lethal-corner function of a tissue cylinder of capillary radius `rc` and
outer radius `R`: `2 * R ^ 2 * Real.log (R / rc) - (R ^ 2 - rc ^ 2)`. The Krogh–Erlang partial
pressure at the outer boundary is
`kroghErlangPressure pc M K rc R R = pc - M / (4 * K) * kroghErlangCornerDeficit rc R`. -/
noncomputable def kroghErlangCornerDeficit (rc R : ℝ) : ℝ :=
  2 * R ^ 2 * Real.log (R / rc) - (R ^ 2 - rc ^ 2)

/-- **Krogh's tissue cylinder theorem: the Krogh–Erlang oxygen profile** (Krogh 1919; Popel 1989).
Let a capillary of radius `rc > 0` supply a coaxial tissue cylinder of outer radius `R > rc` with
Krogh oxygen permeability `K > 0`, uniform oxygen consumption rate `M > 0` and capillary wall
partial pressure `pc`. Write `p = kroghErlangPressure pc M K rc R` and
`w = kroghErlangGradient M K R`. Then:

1. (Solution of the equation) for every `r > 0`, `p` has derivative `w r` at `r`, and the flux
   function `s ↦ s * w s` has derivative `r * M / K` at `r`, so `p` satisfies
   `(K / r) * d/dr (r * dp/dr) = M`;
2. (Boundary conditions) `p rc = pc` and `w R = 0`;
3. (Uniqueness) if `v u : ℝ → ℝ` are such that `v` has derivative `u r` within `[rc, R]` at every
   `r ∈ [rc, R]`, the function `s ↦ s * u s` has derivative `r * M / K` at every `r ∈ (rc, R)`,
   `v rc = pc` and `u R = 0`, then `v r = p r` for every `r ∈ [rc, R]`;
4. (Monotonicity) `p` is strictly decreasing on `[rc, R]`;
5. (Lethal corner) `p` attains its minimum over `[rc, R]` at the outer boundary `r = R`. -/
theorem_wanted krogh_erlang_tissue_cylinder_profile
    (pc M K rc R : ℝ) (hrc : 0 < rc) (hrcR : rc < R) (hK : 0 < K) (hM : 0 < M) :
    (∀ r : ℝ, 0 < r →
      HasDerivAt (kroghErlangPressure pc M K rc R) (kroghErlangGradient M K R r) r ∧
      HasDerivAt (fun s => s * kroghErlangGradient M K R s) (r * M / K) r) ∧
    kroghErlangPressure pc M K rc R rc = pc ∧
    kroghErlangGradient M K R R = 0 ∧
    (∀ v u : ℝ → ℝ,
      (∀ r ∈ Set.Icc rc R, HasDerivWithinAt v (u r) (Set.Icc rc R) r) →
      (∀ r ∈ Set.Ioo rc R, HasDerivAt (fun s => s * u s) (r * M / K) r) →
      v rc = pc → u R = 0 →
      ∀ r ∈ Set.Icc rc R, v r = kroghErlangPressure pc M K rc R r) ∧
    StrictAntiOn (kroghErlangPressure pc M K rc R) (Set.Icc rc R) ∧
    IsMinOn (kroghErlangPressure pc M K rc R) (Set.Icc rc R) R

/-- **Krogh–Erlang critical anoxic tissue radius** (Krogh 1919; Popel 1989). Let `rc > 0` be the
capillary radius, `K > 0` the Krogh oxygen permeability, `M > 0` the oxygen consumption rate and
`pc > 0` the capillary wall partial pressure. Then:

1. the lethal-corner function `kroghErlangCornerDeficit rc` is strictly increasing on `[rc, ∞)`;
2. there is a unique `Rmax > rc` with `kroghErlangCornerDeficit rc Rmax = 4 * K * pc / M`, that
   is, `2 * Rmax ^ 2 * Real.log (Rmax / rc) - (Rmax ^ 2 - rc ^ 2) = 4 * K * pc / M`;
3. for every such `Rmax` and every outer radius `R > rc`, the Krogh–Erlang partial pressure at the
   outer boundary of the cylinder of outer radius `R`, `kroghErlangPressure pc M K rc R R`, is
   positive if and only if `R < Rmax`, and is zero if and only if `R = Rmax`. -/
theorem_wanted krogh_erlang_critical_radius
    (pc M K rc : ℝ) (hpc : 0 < pc) (hM : 0 < M) (hK : 0 < K) (hrc : 0 < rc) :
    StrictMonoOn (kroghErlangCornerDeficit rc) (Set.Ici rc) ∧
    (∃! Rmax : ℝ, rc < Rmax ∧ kroghErlangCornerDeficit rc Rmax = 4 * K * pc / M) ∧
    ∀ Rmax : ℝ, rc < Rmax → kroghErlangCornerDeficit rc Rmax = 4 * K * pc / M →
      ∀ R : ℝ, rc < R →
        (0 < kroghErlangPressure pc M K rc R R ↔ R < Rmax) ∧
        (kroghErlangPressure pc M K rc R R = 0 ↔ R = Rmax)

end WantedExt.Biology.MicrovascularOxygenTransportWanted
