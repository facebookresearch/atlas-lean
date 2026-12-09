/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic

/-!
# Programmed T-cell expansion and asymptotic memory scaling

Exponential peak expansion and the asymptotic memory pool of the programmed
proliferation T-cell model with fixed expansion duration.
-/

@[expose] public section

namespace WantedExt.Biology.TCellExpansionWanted

/-- **Programmed T-cell expansion and asymptotic memory scaling.** In the
programmed-proliferation T-cell model with fixed expansion duration `Ton`,
peak effector abundance scales exponentially with `Ton` and the resulting
memory pool is a fixed fraction of the effector peak.

More precisely, with `E` the effector and `M` the memory population solving
the piecewise-linear programmed expansion-contraction system
(`E 0 = E0`, `M 0 = 0`, continuous at `Ton`):
`E Ton = E0 * Real.exp (rho * Ton)` is the unique global maximum of `E`
over `t ≥ 0`; for `t ≥ Ton` the contraction trajectories are
`E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton))` and
`M t = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton)))`;
as `t → ∞`, `E t → 0` while `M t` tends to
`fM / (deltaE + fM) * E Ton = fM / (deltaE + fM) * E0 * Real.exp (rho * Ton)`.

The piecewise system has a kink at `Ton`, so the phase equations are stated
one-sided at the switch: each phase uses `HasDerivWithinAt` with its own
domain (`Set.Ico 0 Ton` for expansion, `Set.Ici Ton` for contraction),
giving the right derivative at `Ton` (and at `0`). Continuity at `Ton`
(`hE_cont`, `hM_cont`) glues the phases. Zero memory loss (`δ_M = 0`) is
encoded in the contraction-phase memory equation `hM_con`, which has no
memory-loss term. The expected proof solves each linear phase by variation
of constants
(`MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants`)
and integrates the memory equation from `Ton`.

Sources: R. J. De Boer, D. Homann, and A. S. Perelson, "Different dynamics
of CD4+ and CD8+ T cell responses during and after acute lymphocytic
choriomeningitis virus infection", _Journal of Immunology_ 171(8) (2003),
3928-3935, https://doi.org/10.4049/jimmunol.171.8.3928; R. Antia,
V. V. Ganusov, and R. Ahmed, "The role of models in understanding CD8+
T-cell memory", _Nature Reviews Immunology_ 5(2) (2005), 101-111,
https://doi.org/10.1038/nri1550.
-/
theorem_wanted programmed_tcell_expansion_memory_scaling
    (Ton E0 rho deltaE fM : ℝ) (E M : ℝ → ℝ)
    (hTon : 0 < Ton)
    (hE0 : 0 < E0)
    (hrho : 0 < rho)
    (hdelta : 0 < deltaE)
    (hfM : 0 < fM)
    (hE_init : E 0 = E0)
    (hM_init : M 0 = 0)
    (hE_exp : ∀ t ∈ Set.Ico (0 : ℝ) Ton,
      HasDerivWithinAt E (rho * E t) (Set.Ico (0 : ℝ) Ton) t)
    (hM_exp : ∀ t ∈ Set.Ico (0 : ℝ) Ton,
      HasDerivWithinAt M 0 (Set.Ico (0 : ℝ) Ton) t)
    (hE_con : ∀ t ∈ Set.Ici Ton,
      HasDerivWithinAt E (-(deltaE + fM) * E t) (Set.Ici Ton) t)
    (hM_con : ∀ t ∈ Set.Ici Ton,
      HasDerivWithinAt M (fM * E t) (Set.Ici Ton) t)
    (hE_cont : ContinuousAt E Ton)
    (hM_cont : ContinuousAt M Ton) :
    E Ton = E0 * Real.exp (rho * Ton)
      ∧ (∀ t, 0 ≤ t → E t ≤ E Ton)
      ∧ (∀ t, 0 ≤ t → E t = E Ton → t = Ton)
      ∧ (∀ t, Ton ≤ t → E t = E Ton * Real.exp (-(deltaE + fM) * (t - Ton)))
      ∧ (∀ t, Ton ≤ t →
        M t = fM / (deltaE + fM) * E Ton * (1 - Real.exp (-(deltaE + fM) * (t - Ton))))
      ∧ Filter.Tendsto E Filter.atTop (nhds 0)
      ∧ Filter.Tendsto M Filter.atTop (nhds (fM / (deltaE + fM) * E Ton))
      ∧ Filter.Tendsto M Filter.atTop
        (nhds (fM / (deltaE + fM) * E0 * Real.exp (rho * Ton)))

end WantedExt.Biology.TCellExpansionWanted
