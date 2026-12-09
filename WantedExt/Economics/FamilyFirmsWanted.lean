/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Economics.FamilyFirmsWanted

/-- The family's retained dividends and diverted benefits at date 3. -/
def familyPayoff (α vF φ : ℝ) : ℝ :=
  α * (1 - φ) * vF + φ * vF

/-- Family welfare, including the fair-value share sale and the amenity `B`. -/
def familyWelfare (α vF B φ : ℝ) : ℝ :=
  familyPayoff α vF φ + (1 - α) * (1 - φ) * vF + B

/-- The professional manager's wage and private benefits, net of monitoring. -/
def managerPayoff (vM w φ m : ℝ) : ℝ :=
  w * vM + (φ - m) * vM

/-- Date-1 acceptance at the legal diversion cap, for outside utility `c`. -/
def managerParticipates (vM c w φbar m : ℝ) : Prop :=
  c ≤ managerPayoff vM w φbar m

/-- The founder's welfare under professional management at diversion cap `φbar`: shareholders'
revenue `(1 - w - φbar + m) * vM` (retained dividends plus fair sale proceeds) less the
monitoring cost `k * m ^ 2 / 2`. -/
noncomputable def professionalWelfare (vM k w φbar m : ℝ) : ℝ :=
  (1 - w - φbar + m) * vM - k * m ^ 2 / 2

/-- The founder's date-2 objective: his share `α` of the dividends `(1 - w - φbar + m) * vM`,
less the monitoring cost `k * m ^ 2 / 2` (defined for every real `m`; the model uses
`m ∈ [0, φbar]`). -/
noncomputable def monitoringPayoff (α vM k w φbar m : ℝ) : ℝ :=
  α * (1 - w - φbar + m) * vM - k * m ^ 2 / 2

/-- The date-2 objective with monitoring's effect capped at `φbar`:
`α * (1 - w - φbar + min m φbar) * vM - k * m ^ 2 / 2` (the cost is not capped). -/
noncomputable def cappedMonitoringPayoff (α vM k w φbar m : ℝ) : ℝ :=
  α * (1 - w - φbar + min m φbar) * vM - k * m ^ 2 / 2

/-- **The founder's family-or-professional management model and monitoring choice.**
At date 0 the founder chooses the management regime, retains `α ∈ [0, 1]`, and sells
`1 - α` to dispersed risk-neutral shareholders at fair value. Family management has
revenue `vF`, amenity `B`, and outside option zero. Professional management has revenue
`vM`; its manager holds no shares, receives wage `w * vM`, and has outside utility `c`
net of any management amenity. Net professional revenue exceeds family revenue.

The controller diverts `φ * v`, leaving `(1 - φ) * v` for shareholders, with
`φ ∈ [0, φbar]` and `φbar ∈ [0, 1]`. A lower cap protects a larger revenue fraction.
Under professional management the founder chooses monitoring at date 2, at cost
`k * m ^ 2 / 2` with `k > 0`, reducing the manager's private benefits by `m * vM`; the founder
receives none of those private benefits. The manager accepts at date 1 exactly when
his date-3 payoff at the cap reaches `c`.

Family welfare includes retained dividends, diversion, sale proceeds, and `B`.
Professional welfare includes retained dividends and sale proceeds, less monitoring
cost, subject to participation. The date-2 objective counts only the retained block.
Monitoring beyond `φbar` cannot increase protected revenue. The uncapped quadratic
is concave; when `vM ≥ 0`, its maximizer is `α * vM / k ≥ 0`, and the feasible choice
is `min φbar (α * vM / k)`. Feasibility is stated separately from `IsMaxOn`.
The restriction `vM / k + c / vM < 1` is retained verbatim; division has Lean's usual
totalized meaning, and no additional assumption that `vM` is positive is imposed.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Section I, pp. 6–10 (timing, Assumption 1, diversion and monitoring), and Section
II.A–B, pp. 12–16 (welfare, participation, monitoring choice and Assumption 2). -/
theorem_wanted founderManagement_payoffs_and_monitoring
    (α vF vM B c k w φbar : ℝ)
    (hα : α ∈ Set.Icc 0 1) (hφbar : φbar ∈ Set.Icc 0 1)
    (hk : 0 < k) (hproductive : vF < vM - c)
    (hparameters : vM / k + c / vM < 1) :
    (∀ v φ : ℝ, φ * v + (1 - φ) * v = v) ∧
    (∀ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Icc 0 1 → φ₂ ∈ Set.Icc 0 1 → φ₁ ≤ φ₂ →
      1 - φ₂ ≤ 1 - φ₁) ∧
    (∀ φ ∈ Set.Icc 0 φbar,
      familyPayoff α vF φ = α * vF + (1 - α) * φ * vF ∧
      familyWelfare α vF B φ =
        α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B ∧
      familyWelfare α vF B φ = vF + B) ∧
    (∀ φ ∈ Set.Icc 0 φbar, ∀ m ∈ Set.Icc 0 1,
      managerPayoff vM w φ m = w * vM + φ * vM - m * vM) ∧
    (∀ m ∈ Set.Icc 0 φbar,
      (managerParticipates vM c w φbar m ↔ c ≤ (w + φbar - m) * vM) ∧
      (managerParticipates vM c w φbar m →
        professionalWelfare vM k w φbar m =
          α * (1 - w - φbar + m) * vM +
            (1 - α) * (1 - w - φbar + m) * vM - k * m ^ 2 / 2) ∧
      cappedMonitoringPayoff α vM k w φbar m = monitoringPayoff α vM k w φbar m) ∧
    (∀ m ∈ Set.Icc φbar 1,
      cappedMonitoringPayoff α vM k w φbar m = α * (1 - w) * vM - k * m ^ 2 / 2) ∧
    ConcaveOn ℝ Set.univ (monitoringPayoff α vM k w φbar) ∧
    (0 ≤ vM →
      0 ≤ α * vM / k ∧
      IsMaxOn (monitoringPayoff α vM k w φbar) Set.univ (α * vM / k) ∧
      min φbar (α * vM / k) ∈ Set.Icc 0 φbar ∧
      min φbar (α * vM / k) ∈ Set.Icc 0 1 ∧
      IsMaxOn (monitoringPayoff α vM k w φbar) (Set.Icc 0 φbar)
        (min φbar (α * vM / k)) ∧
      IsMaxOn (cappedMonitoringPayoff α vM k w φbar) (Set.Icc 0 1)
        (min φbar (α * vM / k)))

end MathlibExt.Economics.FamilyFirmsWanted
