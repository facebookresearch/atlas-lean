/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Defs.Basic

/-! # Glomerular filtration Starling balance -/

@[expose] public section

namespace WantedExt.Biology.GlomerularFiltrationWanted

open MeasureTheory Set

/-- Single-nephron glomerular filtration rate: the drop in axial plasma flow `Qp`
from the afferent (`x = 0`) to the efferent (`x = 1`) end of the capillary,
`SNGFR = Qp 0 - Qp 1`. -/
noncomputable def sngfr (Qp : ℝ → ℝ) : ℝ :=
  Qp 0 - Qp 1

/-- Filtration fraction: the share of the entering plasma flow that is filtered,
`FF = SNGFR / Qp 0`. -/
noncomputable def filtrationFraction (Qp : ℝ → ℝ) : ℝ :=
  sngfr Qp / Qp 0

/-- **Deen–Robertson–Brenner Starling balance** (Deen, Robertson and Brenner 1972):
parametrize an idealized glomerular capillary by dimensionless axial distance `x ∈ [0, 1]`
from the afferent to the efferent arteriole. Fix an ultrafiltration coefficient `Kf > 0`,
a constant transcapillary hydrostatic pressure difference `deltaP > 0`, an entering
plasma flow `Qp 0 > 0` and protein concentration `Cp 0 > 0`, and a strictly increasing
`C¹` oncotic pressure law `oncotic : (0, ∞) → (0, ∞)` with `oncotic (Cp 0) < deltaP`.
For a positive axial plasma flow `Qp` on `[0, 1]` satisfying the Starling flux equation
`dQp/dx = -Kf * (deltaP - oncotic (Cp x))` together with protein conservation
`Qp x * Cp x = Qp 0 * Cp 0` (zero protein permeability of the glomerular barrier), the
single-nephron glomerular filtration rate is
`sngfr Qp = Qp 0 - Qp 1 = Kf * ∫₀¹ (deltaP - oncotic (Cp x)) dx`, and the filtration
fraction is `filtrationFraction Qp = sngfr Qp / Qp 0`.

The flux equation is stated with `HasDerivAt` on `[0, 1]`; continuity of `Cp` on
`[0, 1]` is supplied as the source's standard regularity (the source treats the axial
profiles as smooth).

Sources: W. M. Deen, C. R. Robertson, and B. M. Brenner, "A model of glomerular
ultrafiltration in the rat", American Journal of Physiology 223(5) (1972), 1178–1183,
https://doi.org/10.1152/ajplegacy.1972.223.5.1178; J. Keener and J. Sneyd,
Mathematical Physiology II: Systems Physiology, 2nd ed., Springer (2009), Chapter 17,
https://doi.org/10.1007/978-0-387-79388-7. -/
public theorem_wanted deen_robertson_brenner_starling_balance
    (Kf deltaP : ℝ) (Qp Cp oncotic : ℝ → ℝ)
    (hKf : 0 < Kf) (hdeltaP : 0 < deltaP)
    (hQp0 : 0 < Qp 0) (hCp0 : 0 < Cp 0)
    (hOnc0 : oncotic (Cp 0) < deltaP)
    (hOncPos : ∀ C, 0 < C → 0 < oncotic C)
    (hOncMono : StrictMonoOn oncotic (Ioi 0))
    (hOncSmooth : ContDiffOn ℝ 1 oncotic (Ioi 0))
    (hQp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Qp x)
    (hCp : ContinuousOn Cp (Icc (0 : ℝ) 1))
    (hODE : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt Qp (-Kf * (deltaP - oncotic (Cp x))) x)
    (hCons : ∀ x ∈ Icc (0 : ℝ) 1, Qp x * Cp x = Qp 0 * Cp 0) :
    sngfr Qp = Qp 0 - Qp 1 ∧
    sngfr Qp = Kf * ∫ x in (0 : ℝ)..1, (deltaP - oncotic (Cp x)) ∧
    filtrationFraction Qp = sngfr Qp / Qp 0

end WantedExt.Biology.GlomerularFiltrationWanted
