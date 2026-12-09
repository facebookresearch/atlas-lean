/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring

/-!
# Exploitation cutoff in screening with diversely naive agents

A principal offers actions `a ∈ [0, 1]` at cost `c` to a continuum of agents.
The principal expects period-2 tastes `v`, while an agent of type `θ`
believes tastes stay `u` with probability `θ`. Contracts are transfer
schedules with `⊤` for excluded actions
(`MathlibExt.Economics.DiverselyNaiveWanted.Contract`); allowed actions
(`MathlibExt.Economics.DiverselyNaiveWanted.allowed`) have transfers other
than `⊤`. The function `MathlibExt.Economics.DiverselyNaiveWanted.pay`
represents the transfer when it is finite. Feasible menus exclude `⊥` for
types and actions in `[0, 1]`. Selections are period-2
best responses
(`MathlibExt.Economics.DiverselyNaiveWanted.IsBestResponse`); type-`θ`
period-1 values
(`MathlibExt.Economics.DiverselyNaiveWanted.perceivedValue`) drive
participation and self-selection of feasible menus
(`MathlibExt.Economics.DiverselyNaiveWanted.IsMenuFeasible`). The principal's
profit (`MathlibExt.Economics.DiverselyNaiveWanted.principalProfit`)
integrates to expected profit
(`MathlibExt.Economics.DiverselyNaiveWanted.expectedProfit`). A contract
charging more than period-1 willingness to pay is exploitative
(`MathlibExt.Economics.DiverselyNaiveWanted.Exploitative`); the optimal menu
admits a cutoff type above which every contract is exploitative and below
which none is
(`MathlibExt.Economics.DiverselyNaiveWanted.diverselyNaive_exploitation_cutoff`).

## Main results

* `MathlibExt.Economics.DiverselyNaiveWanted.Contract`: transfer schedules.
* `MathlibExt.Economics.DiverselyNaiveWanted.allowed`: actions a contract allows.
* `MathlibExt.Economics.DiverselyNaiveWanted.pay`: real-valued transfer interpretation.
* `MathlibExt.Economics.DiverselyNaiveWanted.IsBestResponse`: period-2 best responses.
* `MathlibExt.Economics.DiverselyNaiveWanted.perceivedValue`: type-`θ` period-1 values.
* `MathlibExt.Economics.DiverselyNaiveWanted.principalProfit`: profit per action taken.
* `MathlibExt.Economics.DiverselyNaiveWanted.Exploitative`: exploitative contracts.
* `MathlibExt.Economics.DiverselyNaiveWanted.IsMenuFeasible`: feasible menus.
* `MathlibExt.Economics.DiverselyNaiveWanted.expectedProfit`: expected profit.
* `MathlibExt.Economics.DiverselyNaiveWanted.diverselyNaive_exploitation_cutoff`:
  cutoff structure of the optimal menu.

## References

* K. Eliaz and R. Spiegler, "Contracting with diversely naive agents",
  Review of Economic Studies 73(3) (2006), 689–714, doi:10.1111/j.1467-937x.2006.00392.x:
  Section 3 (model, pp. 692–694), Section 4.1 (Observation 1 with IR/IC/UR/VR
  and `t = ⊤` off `{a^u_θ, a^v_θ}`, pp. 694–695; Definition 1 and Proposition 1,
  p. 695), proof of Proposition 1 in the Appendix (pp. 708–709).
-/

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

/-- **Cutoff for an upward-closed predicate on `[0, 1]`.** If `E` holds of
every type above any type it holds of, then some cutoff type in `[0, 1]` has
`E` above it and not `E` below it: the infimum of the types where `E` holds,
or `1` if `E` never holds. -/
private theorem exists_cutoff_of_mono (E : ℝ → Prop)
    (hmono : ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1,
      θ₁ < θ₂ → E θ₁ → E θ₂) :
    ∃ θhat ∈ Set.Icc (0 : ℝ) 1,
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, θhat < θ → E θ) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, θ < θhat → ¬E θ) := by
  set S : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | E θ} with hS
  by_cases hne : S.Nonempty
  · refine ⟨sInf S, ?_, ?_, ?_⟩
    · constructor
      · exact le_csInf hne (fun θ hθ => (Set.mem_Icc.mp hθ.1).1)
      · obtain ⟨a, ha⟩ := hne
        have hbdd : BddBelow S := ⟨0, fun θ hθ => (Set.mem_Icc.mp hθ.1).1⟩
        exact (csInf_le hbdd ha).trans (Set.mem_Icc.mp ha.1).2
    · intro θ hθ hlt
      by_contra hcon
      have hlb : ∀ s ∈ S, θ ≤ s := by
        intro s hs
        rcases lt_or_ge s θ with h | h
        · exact absurd (hmono s hs.1 θ hθ h hs.2) hcon
        · exact h
      exact absurd (le_csInf hne hlb) (not_le_of_gt hlt)
    · intro θ hθ hlt hexp
      have hbdd : BddBelow S := ⟨0, fun θ hθ => (Set.mem_Icc.mp hθ.1).1⟩
      exact absurd (csInf_le hbdd ⟨hθ, hexp⟩) (not_le_of_gt hlt)
  · refine ⟨1, Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · intro θ hθ hlt
      exact absurd (Set.mem_Icc.mp hθ).2 (not_le_of_gt hlt)
    · intro θ hθ _ hexp
      exact hne ⟨θ, hθ, hexp⟩

/-- **Single-crossing arithmetic.** Two incentive constraints with
`θ₁ ∈ [0, 1]` and `θ₁ < θ₂` are inconsistent with `B₁ < 0 ≤ B₂`:
adding them forces `(A₂ - B₂) - (A₁ - B₁) ≥ 0`, hence `A₂ - A₁ > 0`,
and then `θ₁ * (A₂ - A₁) + (1 - θ₁) * (B₂ - B₁) > 0`, so the first
constraint's left-hand side strictly exceeds its right-hand side. -/
private theorem singleCrossing_arith {θ₁ θ₂ A₁ A₂ B₁ B₂ : ℝ}
    (h10 : (0 : ℝ) ≤ θ₁) (h11 : θ₁ ≤ 1)
    (hlt : θ₁ < θ₂)
    (hi : θ₁ * A₂ + (1 - θ₁) * B₂ ≤ θ₁ * A₁ + (1 - θ₁) * B₁)
    (hii : θ₂ * A₁ + (1 - θ₂) * B₁ ≤ θ₂ * A₂ + (1 - θ₂) * B₂)
    (hB1 : B₁ < 0) (hB2 : (0 : ℝ) ≤ B₂) : False := by
  have hsum : (θ₂ - θ₁) * ((B₂ - A₂) - (B₁ - A₁)) ≤ 0 := by
    have h := add_le_add hi hii
    have heq : (θ₂ - θ₁) * ((B₂ - A₂) - (B₁ - A₁)) =
        (θ₁ * A₂ + (1 - θ₁) * B₂ + (θ₂ * A₁ + (1 - θ₂) * B₁)) -
        (θ₁ * A₁ + (1 - θ₁) * B₁ + (θ₂ * A₂ + (1 - θ₂) * B₂)) := by ring
    rw [heq]
    exact sub_nonpos.mpr h
  have hD : (B₂ - A₂) - (B₁ - A₁) ≤ 0 := by
    by_contra hcon
    have hpos2 : (0 : ℝ) < (B₂ - A₂) - (B₁ - A₁) := lt_of_not_ge hcon
    have hpos : (0 : ℝ) < θ₂ - θ₁ := sub_pos.mpr hlt
    have hmul := mul_pos hpos hpos2
    exact absurd hsum (not_le_of_gt hmul)
  have hY : (0 : ℝ) < B₂ - B₁ := sub_pos.mpr (lt_of_lt_of_le hB1 hB2)
  have hX : (0 : ℝ) < A₂ - A₁ := by
    have hD2 : (0 : ℝ) ≤ (A₂ - B₂) - (A₁ - B₁) := by
      have heqD : (A₂ - B₂) - (A₁ - B₁) = -((B₂ - A₂) - (B₁ - A₁)) := by ring
      rw [heqD]
      exact neg_nonneg.mpr hD
    have hdecomp : A₂ - A₁ = (B₂ - B₁) + ((A₂ - B₂) - (A₁ - B₁)) := by ring
    rw [hdecomp]
    exact add_pos_of_pos_of_nonneg hY hD2
  have hcon2 : (0 : ℝ) < θ₁ * (A₂ - A₁) + (1 - θ₁) * (B₂ - B₁) := by
    have ht1 : (0 : ℝ) ≤ θ₁ * (A₂ - A₁) := mul_nonneg h10 (le_of_lt hX)
    have ht2 : (0 : ℝ) ≤ (1 - θ₁) * (B₂ - B₁) :=
      mul_nonneg (sub_nonneg.mpr h11) (le_of_lt hY)
    rcases eq_or_lt_of_le h10 with hθ0 | hθ0pos
    · have h1 : (1 : ℝ) - θ₁ = 1 := by rw [← hθ0, sub_zero]
      have ht2pos : (0 : ℝ) < (1 - θ₁) * (B₂ - B₁) := by
        rw [h1, one_mul]
        exact hY
      exact add_pos_of_nonneg_of_pos ht1 ht2pos
    · have ht1pos : (0 : ℝ) < θ₁ * (A₂ - A₁) := mul_pos hθ0pos hX
      exact add_pos_of_pos_of_nonneg ht1pos ht2
  have hle : θ₁ * (A₂ - A₁) + (1 - θ₁) * (B₂ - B₁) ≤ 0 := by
    have heq2 : θ₁ * (A₂ - A₁) + (1 - θ₁) * (B₂ - B₁) =
        (θ₁ * A₂ + (1 - θ₁) * B₂) - (θ₁ * A₁ + (1 - θ₁) * B₁) := by ring
    rw [heq2]
    exact sub_nonpos.mpr hi
  exact absurd hle (not_le_of_gt hcon2)

/-- **No inverted exploitation pair.** Under self-selection, if `θ₁ < θ₂`
lie in `[0, 1]` and the type-`θ₁` contract is exploitative, then the
type-`θ₂` contract is exploitative. This is the single-crossing step:
the two self-selection constraints alone rule out an inversion. -/
private theorem noInversion
    (u v : ℝ → ℝ) (T : ℝ → Contract) (Au Av : ℝ → ℝ)
    (hfeas : IsMenuFeasible u v T Au Av)
    {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hlt : θ₁ < θ₂) (hexp : Exploitative u (T θ₁) (Av θ₁)) :
    Exploitative u (T θ₂) (Av θ₂) := by
  obtain ⟨_, _, _, _, hic⟩ := hfeas
  have h10 : (0 : ℝ) ≤ θ₁ := (Set.mem_Icc.mp h₁).1
  have h11 : θ₁ ≤ 1 := (Set.mem_Icc.mp h₁).2
  by_contra hcon
  have hB2 : (0 : ℝ) ≤ u (Av θ₂) - pay (T θ₂) (Av θ₂) :=
    sub_nonneg.mpr (le_of_not_gt hcon)
  have hB1 : u (Av θ₁) - pay (T θ₁) (Av θ₁) < 0 := sub_neg.mpr hexp
  have hi : θ₁ * (u (Au θ₂) - pay (T θ₂) (Au θ₂)) +
      (1 - θ₁) * (u (Av θ₂) - pay (T θ₂) (Av θ₂)) ≤
      θ₁ * (u (Au θ₁) - pay (T θ₁) (Au θ₁)) +
      (1 - θ₁) * (u (Av θ₁) - pay (T θ₁) (Av θ₁)) := hic θ₁ h₁ θ₂ h₂
  have hii : θ₂ * (u (Au θ₁) - pay (T θ₁) (Au θ₁)) +
      (1 - θ₂) * (u (Av θ₁) - pay (T θ₁) (Av θ₁)) ≤
      θ₂ * (u (Au θ₂) - pay (T θ₂) (Au θ₂)) +
      (1 - θ₂) * (u (Av θ₂) - pay (T θ₂) (Av θ₂)) := hic θ₂ h₂ θ₁ h₁
  exact singleCrossing_arith h10 h11 hlt hi hii hB1 hB2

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
public theorem diverselyNaive_exploitation_cutoff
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
        ¬Exploitative u (T θ) (Av θ)) := by
  -- The cutoff follows from self-selection alone; the other hypotheses are
  -- required by the statement but play no role in this proof.
  have _ := hu
  have _ := hu0
  have _ := hv
  have _ := hc
  have _ := hμ
  have _ := hsupp
  have _ := hF
  have _ := hFcont
  have _ := hFsupp
  have _ := hInt
  have _ := hOpt
  exact exists_cutoff_of_mono (fun θ => Exploitative u (T θ) (Av θ))
    (fun θ₁ h₁ θ₂ h₂ hlt hexp => noInversion u v T Au Av hfeas h₁ h₂ hlt hexp)

end MathlibExt.Economics.DiverselyNaiveWanted
