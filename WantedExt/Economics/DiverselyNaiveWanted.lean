/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace MathlibExt.Economics.DiverselyNaiveWanted

/-- A contract: `ℝ → EReal`, the transfer from the agent to the principal for
each period-2 action, with `⊤` standing for an excluded action. This is an
unrestricted function, so it also allows `⊥` values and inputs outside
`[0, 1]`; `IsMenuFeasible` imposes the model's transfer restrictions (no `⊥`)
for types and actions in `[0, 1]`. -/
abbrev Contract := ℝ → EReal

/-- Actions allowed by `t`: those `a` with `t a ≠ ⊤`, that is,
`allowed t = {a | t a ≠ ⊤}`. The transfer is not `⊤`, and the feasibility
condition separately excludes `⊥`. -/
def allowed (t : Contract) : Set ℝ := {a | t a ≠ ⊤}

/-- `(t a).toReal`, the real transfer at `a`. This equals `t a` when `t a` is
finite, and it is `0` when `t a = ⊤` or `t a = ⊥`. So `pay` represents the
actual transfer only when `t a` is neither infinity. -/
noncomputable def pay (t : Contract) (a : ℝ) : ℝ := (t a).toReal

/-- `a` is a period-2 best response to `t` under tastes `w`: an allowed action
in `[0, 1]` maximizing `w a - pay t a` over the allowed actions in `[0, 1]`.
The transfer interpretation requires finite transfers. -/
def IsBestResponse (w : ℝ → ℝ) (t : Contract) (a : ℝ) : Prop :=
  a ∈ Set.Icc (0 : ℝ) 1 ∧ a ∈ allowed t ∧
    ∀ a' ∈ allowed t ∩ Set.Icc (0 : ℝ) 1, w a' - pay t a' ≤ w a - pay t a

/-- Type-`θ` period-1 value of `t` given the period-2 selections `au` (under
`u`) and `av` (under `v`):
`θ * (u au - pay t au) + (1 - θ) * (u av - pay t av)`, using `pay` at both
selections. The transfer interpretation requires finite transfers. -/
noncomputable def perceivedValue (u : ℝ → ℝ) (t : Contract) (θ au av : ℝ) : ℝ :=
  θ * (u au - pay t au) + (1 - θ) * (u av - pay t av)

/-- The principal's profit when the agent takes `av`: `pay t av - c av`. The
transfer interpretation requires finite transfers. -/
noncomputable def principalProfit (t : Contract) (c : ℝ → ℝ) (av : ℝ) : ℝ :=
  pay t av - c av

/-- `t` is exploitative at `av` when `u av < pay t av`, so it charges more for
the action taken than the agent's period-1 willingness to pay. The transfer
interpretation requires finite transfers. -/
def Exploitative (u : ℝ → ℝ) (t : Contract) (av : ℝ) : Prop :=
  u av < pay t av

/-- A menu `T` with period-2 selections `Au` (under `u`) and `Av` (under `v`)
is feasible: transfers are real or `⊤` (no `⊥`) for types `θ` and actions `a`
in `[0, 1]`; selections are best responses for `θ` in `[0, 1]`; participation
holds for `θ` in `[0, 1]` (each type's value is at least `0`); and
self-selection holds for `θ` and `θ'` in `[0, 1]` (each type reports
truthfully; a deviation to `θ'` is evaluated at the reported type's selections
`Au θ'`, `Av θ'`). -/
def IsMenuFeasible (u v : ℝ → ℝ) (T : ℝ → Contract) (Au Av : ℝ → ℝ) : Prop :=
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ Set.Icc (0 : ℝ) 1, T θ a ≠ ⊥) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsBestResponse u (T θ) (Au θ)) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsBestResponse v (T θ) (Av θ)) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1,
    0 ≤ perceivedValue u (T θ) θ (Au θ) (Av θ)) ∧
  (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ θ' ∈ Set.Icc (0 : ℝ) 1,
    perceivedValue u (T θ') θ (Au θ') (Av θ') ≤
      perceivedValue u (T θ) θ (Au θ) (Av θ))

/-- Expected profit `expectedProfit μ T c Av = ∫ θ, principalProfit (T θ) c (Av θ) ∂μ`,
that is `∫ θ, (pay (T θ) (Av θ) - c (Av θ)) ∂μ`, the Bochner integral of
`principalProfit` under `μ`. This is `0` when the integrand is not integrable;
integrability is required separately by the wanted declaration, not by this
definition. -/
noncomputable def expectedProfit (μ : MeasureTheory.Measure ℝ) (T : ℝ → Contract)
    (c : ℝ → ℝ) (Av : ℝ → ℝ) : ℝ :=
  MeasureTheory.integral μ (fun θ => principalProfit (T θ) c (Av θ))

/-- **Exploitation cutoff in the optimal menu.** A principal offers actions
`a ∈ [0, 1]` at cost `c`, nondecreasing on `[0, 1]`. A contract is a transfer schedule
with `t a = ⊤` for excluded actions; preferences are quasilinear. The agent's
period-1 tastes are `u`, continuous on `[0, 1]` with `u 0 = 0`, so the outside
option (no contract, default `a = 0`) is worth `0`; the principal expects
period-2 tastes `v`, continuous on `[0, 1]`. Type `θ ∈ [0, 1]` believes tastes
stay `u` with probability `θ` (`perceivedValue`). Private types follow the
continuous distribution function `F`, the distribution function of `μ`, strictly
increasing on `[0, 1]` (support `[0, 1]`). Period-2 selections are best
responses; the menu is feasible (`IsMenuFeasible`) and maximizes expected profit
(`expectedProfit`) over feasible menus with integrable profit. Then there is a
cutoff type `θhat ∈ [0, 1]` with `T θ` exploitative (`Exploitative`) for every
`θ > θhat` and not exploitative for every `θ < θhat`.

The no-`⊥` condition encodes that transfers are real or `⊤`; integrability is
the regularity making expected profit well-defined.

Source: K. Eliaz and R. Spiegler, "Contracting with diversely naive agents",
Review of Economic Studies 73(3) (2006), 689–714, doi:10.1111/j.1467-937x.2006.00392.x:
Section 3 (model, pp. 692–694), Section 4.1 (Observation 1 with IR/IC/UR/VR
and `t = ⊤` off `{a^u_θ, a^v_θ}`, pp. 694–695; Definition 1 and Proposition 1,
p. 695), proof of Proposition 1 in the Appendix (pp. 708–709). -/
theorem_wanted diverselyNaive_exploitation_cutoff
    (u v c F : ℝ → ℝ) (T : ℝ → Contract) (Au Av : ℝ → ℝ)
    (μ : MeasureTheory.Measure ℝ)
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1)) (hu0 : u 0 = 0)
    (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    (hc : MonotoneOn c (Set.Icc (0 : ℝ) 1))
    (hμ : MeasureTheory.IsProbabilityMeasure μ)
    (hsupp : μ (Set.Icc (0 : ℝ) 1) = 1)
    (hF : ∀ x : ℝ, F x = (μ (Set.Iic x)).toReal)
    (hFcont : Continuous F)
    (hFsupp : StrictMonoOn F (Set.Icc (0 : ℝ) 1))
    (hfeas : IsMenuFeasible u v T Au Av)
    (hInt : MeasureTheory.Integrable
      (fun θ => principalProfit (T θ) c (Av θ)) μ)
    (hOpt : ∀ T' : ℝ → Contract, ∀ Au' Av' : ℝ → ℝ,
      IsMenuFeasible u v T' Au' Av' →
      MeasureTheory.Integrable (fun θ => principalProfit (T' θ) c (Av' θ)) μ →
      expectedProfit μ T' c Av' ≤ expectedProfit μ T c Av) :
    ∃ θhat ∈ Set.Icc (0 : ℝ) 1,
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, θhat < θ →
        Exploitative u (T θ) (Av θ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < θhat →
        ¬Exploitative u (T θ) (Av θ))

end MathlibExt.Economics.DiverselyNaiveWanted
