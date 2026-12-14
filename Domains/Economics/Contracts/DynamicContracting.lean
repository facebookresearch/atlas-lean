/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Interval.Set.Basic

/-!
# The orthogonalized dynamic contracting model

Eső and Szentes's dynamic contracting environment, in its orthogonalized form.

Over periods `0, …, T` the agent privately learns a type `θ t` in a nondegenerate closed
interval, takes a hidden action `a t` in an open interval, a contractible signal `s t` is drawn,
and a contractible decision `x t` in `ℝⁿ` is made. `Environment` carries that data together with
the source's regularity: the conditional law of `θ t` is given by a cumulative distribution
function `G t` that is continuous and strictly increasing in its first argument and runs from
`0` to `1` across the interval, and the law of `s t` depends on the current type and action only
through a summary statistic `f t`.

Histories are the source's superscripts: `θ^t` is a function on `Fin (t + 1)`, and `θ^{-1}` is
the empty function on `Fin 0`. A decision rule, for instance, is a family
`x t : (Fin (t + 1) → ℝ) → (Fin (t + 1) → ℝ) → ℝⁿ`, which is the source's `x_t : E^t × S^t → X_t`.

**Orthogonalized types.** `orth` is `ε t = G t (θ t) (…)`, and `typeOf` is the source's `ψ t`,
the inverse of `G t (·) (…)` on the interval; `typePath` applies it along a history, recovering
`θ^t` from `ε^t`, the past actions and the past decisions, which is why `ψ t` needs no `θ`
argument. `typeOf_orth` and `orth_typeOf` are the two round trips, and `typePath_orthPath` is
the round trip along a whole history.

**Mechanisms and incentive compatibility.** `DirectMechanism` is the triple of decision rules,
recommended actions and a payment rule; `AgentStrategy` is a report rule and an action rule,
each a function of everything the agent has observed; `truthful` is the strategy that reports
`ε t` and takes the recommended action. `expectedPayoff` is `E[u - p]`: the integral of the
gross payoff less the payment over the orthogonalized types, which are independent and uniform
on `[0, 1]`, and over the signals, whose law `signalPath` composes period by period from the
environment's signal kernel. `IsIncentiveCompatible` says `truthful` maximizes it, and
`IsImplementable` that some payment rule makes the pair incentive compatible.

In the **benchmark case** the principal also observes `ε 1, …, ε T`, so the agent reports only
`ε 0`: `IsBenchmarkStrategy` cuts the strategy set down to those that report truthfully from
period `1` on, and `IsBenchmarkIncentiveCompatible` and `IsBenchmarkImplementable` are the same
definitions over that set.

## References

[P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem* (§2, Environment,
Orthogonalization of information and Revelation principle, pp. 113–115)][eso2017dynamic].
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.DynamicContracting

open MeasureTheory Set

/-! ### The environment -/

/-- The environment of the orthogonalized dynamic contracting model: `T + 1` periods, decisions
in `ℝ ^ n`, and for each period the type interval `[lo t, hi t]`, the action set `act t`, the
signal set `sig t`, the conditional cumulative distribution function `G t` of the type given
the history, the summary statistic `f t` through which the signal's law depends on the type and
the action, the signal kernel `sigLaw t`, and the agent's gross payoff `grossPayoff` as a
function of the type, action, signal and decision histories.

The fields after the data are the source's regularity assumptions: the type intervals are
nondegenerate, the action sets are open and nonempty, each `G t` is continuous and strictly
increasing in the type and runs from `0` at `lo t` to `1` at `hi t`, and each `sigLaw t` is a
probability measure, so that `s t` has a law depending on `(θ t, a t)` only through
`f t (θ t) (a t)`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Environment, p. 113)][eso2017dynamic]. -/
structure Environment (T n : ℕ) where
  /-- The lower endpoint of the type interval `Θ t`. -/
  lo : Fin (T + 1) → ℝ
  /-- The upper endpoint of the type interval `Θ t`. -/
  hi : Fin (T + 1) → ℝ
  /-- The action set `A t`, an open interval of `ℝ`. -/
  act : Fin (T + 1) → Set ℝ
  /-- The signal set `S t`. -/
  sig : Fin (T + 1) → Set ℝ
  /-- The decision set `X t`, a set of vectors of `ℝ ^ n`. -/
  dec : Fin (T + 1) → Set (Fin n → ℝ)
  /-- The conditional cumulative distribution function `G t (θ t ∣ θ^{t-1}, a^{t-1}, x^{t-1})`
  of the period's type given the earlier types, actions and decisions. -/
  G : (t : Fin (T + 1)) → ℝ → (Fin t.val → ℝ) → (Fin t.val → ℝ) → (Fin t.val → Fin n → ℝ) → ℝ
  /-- The summary statistic `f t`, through which the signal's law depends on the type and the
  action. -/
  f : Fin (T + 1) → ℝ → ℝ → ℝ
  /-- The law of the signal `s t` given the value `f t (θ t) (a t)` of the summary statistic. -/
  sigLaw : Fin (T + 1) → ℝ → Measure ℝ
  /-- The agent's gross payoff `ũ (θ^T, a^T, s^T, x^T)`, before the payment. -/
  grossPayoff : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) →
    (Fin (T + 1) → Fin n → ℝ) → ℝ
  /-- Each type interval is nondegenerate. -/
  lo_lt_hi : ∀ t, lo t < hi t
  /-- Each action set is open. -/
  act_isOpen : ∀ t, IsOpen (act t)
  /-- Each action set is an interval. -/
  act_ordConnected : ∀ t, (act t).OrdConnected
  /-- Each action set is nonempty. -/
  act_nonempty : ∀ t, (act t).Nonempty
  /-- Each `G t` is continuous in the type. -/
  G_continuous : ∀ t h₁ h₂ h₃, ContinuousOn (fun θ => G t θ h₁ h₂ h₃) (Icc (lo t) (hi t))
  /-- Each `G t` is strictly increasing in the type: its density is positive on the interval. -/
  G_strictMonoOn : ∀ t h₁ h₂ h₃, StrictMonoOn (fun θ => G t θ h₁ h₂ h₃) (Icc (lo t) (hi t))
  /-- Each `G t` vanishes at the lower endpoint. -/
  G_lo : ∀ t h₁ h₂ h₃, G t (lo t) h₁ h₂ h₃ = 0
  /-- Each `G t` is one at the upper endpoint. -/
  G_hi : ∀ t h₁ h₂ h₃, G t (hi t) h₁ h₂ h₃ = 1
  /-- Each signal law is a probability measure. -/
  sigLaw_isProbabilityMeasure : ∀ t y, IsProbabilityMeasure (sigLaw t y)

variable {T n : ℕ}

/-- The type interval `Θ t = [lo t, hi t]`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Environment, p. 113)][eso2017dynamic]. -/
def Environment.types (env : Environment T n) (t : Fin (T + 1)) : Set ℝ :=
  Icc (env.lo t) (env.hi t)

/-- The orthogonalized type interval `E t = [0, 1]`, the same in every period.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
def orthTypes : Set ℝ := Icc 0 1

/-! ### Orthogonalized types -/

/-- The orthogonalized type `ε t = G t (θ t ∣ θ^{t-1}, a^{t-1}, x^{t-1})`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
def Environment.orth (env : Environment T n) (t : Fin (T + 1)) (θ : ℝ)
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ) : ℝ :=
  env.G t θ θpast apast xpast

/-- Every value in `[0, 1]` is taken by `G t (· ∣ …)` on the type interval: the cumulative
distribution function is continuous and runs from `0` to `1`.

Source: derived here. -/
theorem Environment.exists_orth_eq (env : Environment T n) (t : Fin (T + 1))
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ)
    {e : ℝ} (he : e ∈ orthTypes) :
    ∃ θ ∈ env.types t, env.orth t θ θpast apast xpast = e := by
  have hsub : Icc (0 : ℝ) 1 ⊆ (fun θ => env.G t θ θpast apast xpast) '' Icc (env.lo t) (env.hi t) := by
    have h := intermediate_value_Icc (le_of_lt (env.lo_lt_hi t))
      (env.G_continuous t θpast apast xpast)
    rwa [env.G_lo t θpast apast xpast, env.G_hi t θpast apast xpast] at h
  obtain ⟨θ, hθ, hval⟩ := hsub he
  exact ⟨θ, hθ, hval⟩

open Classical in
/-- The source's `ψ t`: the type whose orthogonalized value is `e`, given the earlier types,
actions and decisions. Off the orthogonalized interval it is the lower endpoint.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
noncomputable def Environment.typeOf (env : Environment T n) (t : Fin (T + 1)) (e : ℝ)
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ) : ℝ :=
  if h : ∃ θ ∈ env.types t, env.orth t θ θpast apast xpast = e then h.choose else env.lo t

/-- `ψ t` lands in the type interval.

Source: derived here. -/
theorem Environment.typeOf_mem (env : Environment T n) (t : Fin (T + 1)) (e : ℝ)
    (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ) (xpast : Fin t.val → Fin n → ℝ) :
    env.typeOf t e θpast apast xpast ∈ env.types t := by
  unfold Environment.typeOf
  split
  · rename_i h
    exact h.choose_spec.1
  · exact left_mem_Icc.mpr (le_of_lt (env.lo_lt_hi t))

/-- `ψ t` inverts the orthogonalization on `[0, 1]`.

Source: derived here. -/
theorem Environment.orth_typeOf (env : Environment T n) (t : Fin (T + 1)) {e : ℝ}
    (he : e ∈ orthTypes) (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ)
    (xpast : Fin t.val → Fin n → ℝ) :
    env.orth t (env.typeOf t e θpast apast xpast) θpast apast xpast = e := by
  have hex := env.exists_orth_eq t θpast apast xpast he
  unfold Environment.typeOf
  split
  · rename_i h
    exact h.choose_spec.2
  · rename_i h
    exact absurd hex h

/-- The orthogonalization inverts `ψ t` on the type interval: strict monotonicity makes the
type with a given orthogonalized value unique.

Source: derived here. -/
theorem Environment.typeOf_orth (env : Environment T n) (t : Fin (T + 1)) {θ : ℝ}
    (hθ : θ ∈ env.types t) (θpast : Fin t.val → ℝ) (apast : Fin t.val → ℝ)
    (xpast : Fin t.val → Fin n → ℝ) :
    env.typeOf t (env.orth t θ θpast apast xpast) θpast apast xpast = θ := by
  have hex : ∃ θ' ∈ env.types t, env.orth t θ' θpast apast xpast =
      env.orth t θ θpast apast xpast := ⟨θ, hθ, rfl⟩
  unfold Environment.typeOf
  split
  · rename_i h
    exact (env.G_strictMonoOn t θpast apast xpast).injOn h.choose_spec.1 hθ h.choose_spec.2
  · rename_i h
    exact absurd hex h

/-! ### Direct mechanisms and agent strategies -/

/-- A **direct mechanism** `(x^T, a^T, p)`: decision rules `x t : E^t × S^t → X t`, recommended
actions `a t : E^t × S^{t-1} → A t`, and a payment rule `p : E^T × S^T → ℝ`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
structure DirectMechanism (T n : ℕ) where
  /-- The decision rule of period `t`, a function of the reports and signals through `t`. -/
  decision : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin (t.val + 1) → ℝ) → (Fin n → ℝ)
  /-- The recommended action of period `t`, a function of the reports through `t` and the
  signals through `t - 1`. -/
  action : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin t.val → ℝ) → ℝ
  /-- The payment rule, a function of all reports and signals. -/
  payment : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ

/-- An **agent strategy**: in each period the agent reports a value in `E t` and chooses an
action, both as functions of everything she has observed, namely her orthogonalized types
through `t` and the signals through `t - 1`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
structure AgentStrategy (T : ℕ) where
  /-- The report of period `t`. -/
  report : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin t.val → ℝ) → ℝ
  /-- The action of period `t`. -/
  action : (t : Fin (T + 1)) → (Fin (t.val + 1) → ℝ) → (Fin t.val → ℝ) → ℝ

/-- The **truthful strategy**: report the period's orthogonalized type and take the
mechanism's recommended action.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def truthful (mech : DirectMechanism T n) : AgentStrategy T where
  report := fun t e _ => e (Fin.last t.val)
  action := fun t e s => mech.action t e s

/-! ### The histories a strategy generates -/

/-- The reports, actions, decisions and types of the first `k` periods, as functions of the
orthogonalized types `e` and of the signals of those periods.

Everything is determined by `e` and the signals: the report and the action of period `t` are
what the strategy prescribes, the decision is what the mechanism prescribes, and the type is
`ψ t` applied to `e t` and to the earlier types, actions and decisions — the composition the
source describes when it writes `θ t = ψ t (ε^t, a^{t-1}, x^{t-1})`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information and Revelation principle, pp. 114–115)][eso2017dynamic]. -/
noncomputable def Environment.histories (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e : Fin (T + 1) → ℝ) :
    (k : ℕ) → (Fin k → ℝ) →
      (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → Fin n → ℝ) × (Fin k → ℝ)
  | 0, _ => (Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0)
  | (k + 1), s =>
    let past := env.histories mech strat e k (fun i => s i.castSucc)
    if h : k < T + 1 then
      let t : Fin (T + 1) := ⟨k, h⟩
      let ePast : Fin (t.val + 1) → ℝ := fun i => e ⟨i.val, by omega⟩
      let sPast : Fin t.val → ℝ := fun i => s i.castSucc
      let r := strat.report t ePast sPast
      let α := strat.action t ePast sPast
      let θ := env.typeOf t (e t) past.2.2.2 past.2.1 past.2.2.1
      let rFull : Fin (t.val + 1) → ℝ := Fin.snoc past.1 r
      let sFull : Fin (t.val + 1) → ℝ := s
      let xNew := mech.decision t rFull sFull
      (Fin.snoc past.1 r, Fin.snoc past.2.1 α, Fin.snoc past.2.2.1 xNew,
        Fin.snoc past.2.2.2 θ)
    else
      (Fin.snoc past.1 0, Fin.snoc past.2.1 0, Fin.snoc past.2.2.1 0, Fin.snoc past.2.2.2 0)

/-- The reports of a whole play.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.reportPath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  (env.histories mech strat e (T + 1) s).1

/-- The actions of a whole play.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.actionPath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  (env.histories mech strat e (T + 1) s).2.1

/-- The decisions of a whole play.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.decisionPath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → Fin n → ℝ :=
  (env.histories mech strat e (T + 1) s).2.2.1

/-- The types of a whole play: the source's `ψ^T (ε^T, a^{T-1}, x^{T-1})`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.typePath (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e s : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ :=
  (env.histories mech strat e (T + 1) s).2.2.2

/-! ### The law of the signals, and the expected payoff -/

/-- The law of the signals of the first `k` periods: in each period the signal is drawn from
`sigLaw t` at the value `f t (θ t) (a t)` of the summary statistic, with the type and the
action those the play has produced so far.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Environment, p. 113)][eso2017dynamic]. -/
noncomputable def Environment.signalLaw (env : Environment T n) (mech : DirectMechanism T n)
    (strat : AgentStrategy T) (e : Fin (T + 1) → ℝ) : (k : ℕ) → Measure (Fin k → ℝ)
  | 0 => Measure.dirac Fin.elim0
  | (k + 1) =>
    (env.signalLaw mech strat e k).bind fun s =>
      if h : k < T + 1 then
        let t : Fin (T + 1) := ⟨k, h⟩
        let past := env.histories mech strat e k s
        let ePast : Fin (t.val + 1) → ℝ := fun i => e ⟨i.val, by omega⟩
        let α := strat.action t ePast s
        let θ := env.typeOf t (e t) past.2.2.2 past.2.1 past.2.2.1
        (env.sigLaw t (env.f t θ α)).map (Fin.snoc s)
      else Measure.dirac (Fin.snoc s 0)

/-- The law of the orthogonalized types: they are independent and uniform on `[0, 1]`, so
their joint law is the product of the uniform laws.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Orthogonalization of information, p. 114)][eso2017dynamic]. -/
noncomputable def orthLaw (T : ℕ) : Measure (Fin (T + 1) → ℝ) :=
  Measure.pi fun _ => volume.restrict orthTypes

/-- The agent's **expected payoff** `E[u - p]` under a strategy: the gross payoff of the play,
less the payment the mechanism charges for the reports and signals, integrated over the
signals and then over the orthogonalized types.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
noncomputable def Environment.expectedPayoff (env : Environment T n)
    (mech : DirectMechanism T n) (strat : AgentStrategy T) : ℝ :=
  ∫ e, (∫ s, (env.grossPayoff (env.typePath mech strat e s) (env.actionPath mech strat e s) s
        (env.decisionPath mech strat e s) -
      mech.payment (env.reportPath mech strat e s) s)
    ∂(env.signalLaw mech strat e (T + 1))) ∂(orthLaw T)

/-! ### Incentive compatibility and implementability -/

/-- A direct mechanism is **incentive compatible** when reporting truthfully and taking the
recommended action maximizes the agent's expected payoff among all strategies.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsIncentiveCompatible (env : Environment T n) (mech : DirectMechanism T n) :
    Prop :=
  ∀ strat : AgentStrategy T,
    env.expectedPayoff mech strat ≤ env.expectedPayoff mech (truthful mech)

/-- A decision–action rule is **implementable** when some payment rule makes it incentive
compatible. The rule is the mechanism without its payment, so this says that some payment can
be added to it.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsImplementable (env : Environment T n) (mech : DirectMechanism T n) : Prop :=
  ∃ p : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ,
    env.IsIncentiveCompatible { mech with payment := p }

/-! ### The benchmark case -/

/-- A strategy belongs to the **benchmark** strategy set when it reports truthfully from period
`1` on: the principal observes `ε 1, …, ε T`, so the agent reports only `ε 0`.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def IsBenchmarkStrategy (strat : AgentStrategy T) : Prop :=
  ∀ (t : Fin (T + 1)), t.val ≠ 0 →
    ∀ (e : Fin (t.val + 1) → ℝ) (s : Fin t.val → ℝ),
      strat.report t e s = e (Fin.last t.val)

/-- **Incentive compatibility in the benchmark case**: the truthful strategy maximizes the
expected payoff over the benchmark strategies.

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsBenchmarkIncentiveCompatible (env : Environment T n)
    (mech : DirectMechanism T n) : Prop :=
  ∀ strat : AgentStrategy T, IsBenchmarkStrategy strat →
    env.expectedPayoff mech strat ≤ env.expectedPayoff mech (truthful mech)

/-- **Implementability in the benchmark case.**

Source: [P. Eső and B. Szentes, *Dynamic Contracting: An Irrelevance Theorem*
(§2, Revelation principle, p. 115)][eso2017dynamic]. -/
def Environment.IsBenchmarkImplementable (env : Environment T n) (mech : DirectMechanism T n) :
    Prop :=
  ∃ p : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → ℝ,
    env.IsBenchmarkIncentiveCompatible { mech with payment := p }

/-- The truthful strategy is a benchmark strategy, so the benchmark strategy set is nonempty
and contains the one the definitions compare against.

Source: derived here. -/
theorem isBenchmarkStrategy_truthful (mech : DirectMechanism T n) :
    IsBenchmarkStrategy (truthful mech) := fun _ _ _ _ => rfl

/-- Incentive compatibility implies its benchmark form: the benchmark strategies are a subset
of all strategies.

Source: derived here. -/
theorem Environment.IsIncentiveCompatible.benchmark {env : Environment T n}
    {mech : DirectMechanism T n} (h : env.IsIncentiveCompatible mech) :
    env.IsBenchmarkIncentiveCompatible mech := fun strat _ => h strat

/-- Implementability implies its benchmark form.

Source: derived here. -/
theorem Environment.IsImplementable.benchmark {env : Environment T n}
    {mech : DirectMechanism T n} (h : env.IsImplementable mech) :
    env.IsBenchmarkImplementable mech := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.benchmark⟩

end Domains.Economics.DynamicContracting
