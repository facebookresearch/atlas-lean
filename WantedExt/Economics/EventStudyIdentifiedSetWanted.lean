/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace MathlibExt.Economics.EventStudyIdentifiedSetWanted

/-- **Event-study causal decomposition and the identified set.**
Fix `Tpre ≥ 1` pre-treatment and `Tpost ≥ 1` post-treatment periods. An event-study
parameter is `β : Fin (Tpre + Tpost) → ℝ`, split into pre- and post-treatment blocks
(period `0` is the reference period and carries no coordinate). It satisfies the
_causal decomposition_ when `β = δ + (0, τpost)`, where `τpost : Fin Tpost → ℝ`
collects the post-treatment causal effects, the pre-treatment block `0` is
`τ_pre = 0` (no anticipation), and `δ` is the difference in trends between treated
and comparison units without treatment; vectors are stacked with `Fin.append`. The
_target parameter_ is `θ = l ⬝ᵥ τpost` for a known vector `l : Fin Tpost → ℝ`. Given
a _trend restriction_ `Δ` of admissible trend differences, the _identified set_
`S(β, Δ)` is the set of `θ : ℝ` arising from some `δ ∈ Δ` and `τpost` with
`l ⬝ᵥ τpost = θ` and `β = δ + Fin.append 0 τpost`.

Source: A. Rambachan and J. Roth, "A more credible approach to parallel trends",
_Review of Economic Studies_ 90(5):2555–2591, 2023,
https://doi.org/10.1093/restud/rdad018, Section 2.1 (event-study coefficients),
Section 2.2 with Assumption 1 (the causal decomposition) and the non-staggered
example in 2.2.1, and Section 2.3 with equation (4) (the identified set). -/
def_wanted identifiedSet (Tpre Tpost : ℕ) (hpre : 1 ≤ Tpre) (hpost : 1 ≤ Tpost)
    (l : Fin Tpost → ℝ) (β : Fin (Tpre + Tpost) → ℝ)
    (Δ : Set (Fin (Tpre + Tpost) → ℝ)) :
    {S : Set ℝ // ∀ θ : ℝ, θ ∈ S ↔ ∃ δ ∈ Δ, ∃ τpost : Fin Tpost → ℝ,
      l ⬝ᵥ τpost = θ ∧ β = δ + Fin.append (0 : Fin Tpre → ℝ) τpost}

end MathlibExt.Economics.EventStudyIdentifiedSetWanted
