/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Bounds.Basic

/-!
The relational, self-enforcing, and optimal contract classes are specified together as sets of
public plans with their induced realizations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace WantedExt.Economics.RelationalContracts

open MeasureTheory ProbabilityTheory
open scoped ENNReal

attribute [local instance] Classical.propDecidable

local instance optionSpace (α : Type*) [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.comap (fun o => match o with
    | none => (Sum.inl () : Unit ⊕ α)
    | some a => Sum.inr a) inferInstance

local instance listSpace (α : Type*) [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap
    (fun q => (⟨q.length, fun i => q[i.val]⟩ : (n : ℕ) × (Fin n → α))) inferInstance

structure Agency where
  discount : ℝ
  thetaLower : ℝ
  thetaUpper : ℝ
  effortUpper : ℝ
  benefitLower : ℝ
  benefitUpper : ℝ
  efforts : Set ℝ
  cost : ℝ → ℝ → ℝ
  outsideAgent : ℝ
  outsidePrincipal : ℝ
  observeTheta : Bool
  observeEffort : Bool
  types : ProbabilityMeasure {θ : ℝ // θ ∈ Set.Icc thetaLower thetaUpper}
  benefits : Kernel {e : ℝ // e ∈ efforts}
    {y : ℝ // y ∈ Set.Icc benefitLower benefitUpper}

abbrev Theta (M : Agency) := {θ : ℝ // θ ∈ Set.Icc M.thetaLower M.thetaUpper}
abbrev Effort (M : Agency) := {e : ℝ // e ∈ M.efforts}
abbrev Benefit (M : Agency) := {y : ℝ // y ∈ Set.Icc M.benefitLower M.benefitUpper}

def surplus (M : Agency) (e : Effort M) (θ : Theta M) : ℝ :=
  (∫ y, (y : ℝ) ∂M.benefits e) - M.cost e θ

def IsAgency (M : Agency) : Prop :=
  0 ≤ M.discount ∧ M.discount < 1 ∧
  M.thetaLower ≤ M.thetaUpper ∧ M.benefitLower ≤ M.benefitUpper ∧
  0 ∈ M.efforts ∧ M.efforts ⊆ Set.Icc 0 M.effortUpper ∧
  MeasurableSet M.efforts ∧ Measurable (Function.uncurry M.cost) ∧
  (∀ θ : Theta M, MonotoneOn (fun e => M.cost e θ) M.efforts ∧ M.cost 0 θ = 0) ∧
  IsMarkovKernel M.benefits ∧
  (∀ U : Set (Theta M), IsOpen U → U.Nonempty → 0 < M.types U) ∧
  (∀ θ : Theta M, ∃ m : ℝ,
    IsGreatest (Set.range (fun e : Effort M => surplus M e θ)) m ∧
    M.outsideAgent + M.outsidePrincipal < m ∧
    ∀ e : Effort M, (e : ℝ) = 0 →
      surplus M e θ ≤ M.outsideAgent + M.outsidePrincipal)

abbrev RawSignal (M : Agency) := Option (Theta M) × Option (Effort M) × Benefit M

def rawSignal (M : Agency) (v : Theta M × Effort M × Benefit M) : RawSignal M :=
  (if M.observeTheta then some v.1 else none,
   if M.observeEffort then some v.2.1 else none, v.2.2)

abbrev Signal (M : Agency) := {φ : RawSignal M // φ ∈ Set.range (rawSignal M)}

def signal (M : Agency) (θ : Theta M) (e : Effort M) (y : Benefit M) : Signal M :=
  ⟨rawSignal M (θ, e, y), ⟨(θ, e, y), rfl⟩⟩

abbrev Offer (M : Agency) := ℝ × (Signal M → ℝ)
abbrev PublicPeriod (M : Agency) := ℝ × Option (Signal M × ℝ)
abbrev History (M : Agency) := List (PublicPeriod M)
abbrev Round (M : Agency) := Offer M × Option (Theta M × Effort M × Benefit M) × ℝ
abbrev PrincipalPeriod (M : Agency) := Offer M × Option (Signal M × ℝ)

def publicPeriod (M : Agency) (r : Round M) : PublicPeriod M :=
  (r.1.1, r.2.1.map (fun v => (signal M v.1 v.2.1 v.2.2, r.2.2)))

def principalPeriod (M : Agency) (r : Round M) : PrincipalPeriod M :=
  (r.1, r.2.1.map (fun v => (signal M v.1 v.2.1 v.2.2, r.2.2)))

def publicHistory (M : Agency) (h : History M) (q : List (Round M)) : History M :=
  h ++ q.map (publicPeriod M)

structure PrincipalStrategy (M : Agency) where
  offer : History M → List (PrincipalPeriod M) → Offer M
  pay : History M → List (PrincipalPeriod M) → Offer M → Signal M → Bool

structure AgentStrategy (M : Agency) where
  accept : History M → List (Round M) → Offer M → Bool
  effort : History M → List (Round M) → Offer M → Theta M → Effort M
  pay : History M → List (Round M) → Offer M → Theta M → Effort M → Benefit M → Bool

structure Profile (M : Agency) where
  principal : PrincipalStrategy M
  agent : AgentStrategy M

structure PublicPlan (M : Agency) where
  offer : History M → Offer M
  accept : History M → Offer M → Bool
  effort : History M → Offer M → Theta M → Effort M
  principalPay : History M → Offer M → Signal M → Bool
  agentPay : History M → Offer M → Signal M → Bool

def liftPlan (M : Agency) (C : PublicPlan M) : Profile M where
  principal.offer h q := C.offer (h ++ q.map (fun r => (r.1.1, r.2)))
  principal.pay h q o φ := C.principalPay (h ++ q.map (fun r => (r.1.1, r.2))) o φ
  agent.accept h q o := C.accept (publicHistory M h q) o
  agent.effort h q o θ := C.effort (publicHistory M h q) o θ
  agent.pay h q o θ e y := C.agentPay (publicHistory M h q) o (signal M θ e y)

def currentOffer (M : Agency) (σ : Profile M) (h : History M)
    (q : List (Round M)) : Offer M :=
  σ.principal.offer h (q.map (principalPeriod M))

def acceptedRound (M : Agency) (σ : Profile M) (h : History M)
    (q : List (Round M)) (θ : Theta M) (y : Benefit M) : Round M :=
  let o := currentOffer M σ h q
  let e := σ.agent.effort h q o θ
  let φ := signal M θ e y
  let b := o.2 φ
  let paid := if 0 < b then σ.principal.pay h (q.map (principalPeriod M)) o φ
    else if b < 0 then σ.agent.pay h q o θ e y else true
  (o, some (θ, e, y), o.1 + if paid then b else 0)

def IsPeriodKernel (M : Agency) (σ : Profile M)
    (K : History M → Kernel (List (Round M)) (List (Round M))) : Prop :=
  ∀ (h : History M) (q : List (Round M)),
    Measurable (fun θ => σ.agent.effort h q (currentOffer M σ h q) θ) ∧
    Measurable (fun v : Theta M × Benefit M => acceptedRound M σ h q v.1 v.2) ∧
    ∀ B : Set (List (Round M)), MeasurableSet B →
      K h q B =
        if σ.agent.accept h q (currentOffer M σ h q) then
          ∫⁻ θ, ∫⁻ y,
            B.indicator (fun _ => (1 : ℝ≥0∞)) (q ++ [acceptedRound M σ h q θ y])
            ∂M.benefits (σ.agent.effort h q (currentOffer M σ h q) θ) ∂M.types
        else B.indicator (fun _ => (1 : ℝ≥0∞))
          (q ++ [(currentOffer M σ h q, none, 0)])

structure Realization (M : Agency) where
  profile : Profile M
  period : History M → Kernel (List (Round M)) (List (Round M))
  markov : ∀ h, IsMarkovKernel (period h)
  period_eq : IsPeriodKernel M profile period

def trajectory (M : Agency) (C : Realization M) (h : History M) :
    Measure (ℕ → List (Round M)) := by
  letI := C.markov h
  let κ (n : ℕ) : Kernel ((i : Finset.Iic n) → List (Round M)) (List (Round M)) :=
    (C.period h).comap (fun x => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
  exact Kernel.trajMeasure (Measure.dirac ([] : List (Round M))) κ

def stagePrincipal (M : Agency) (r : Round M) : ℝ :=
  match r.2.1 with
  | none => M.outsidePrincipal
  | some v => (v.2.2 : ℝ) - r.2.2

def stageAgent (M : Agency) (r : Round M) : ℝ :=
  match r.2.1 with
  | none => M.outsideAgent
  | some v => r.2.2 - M.cost v.2.1 v.1

def discounted (M : Agency) (principal : Bool) (n : ℕ)
    (x : ℕ → List (Round M)) : ℝ :=
  M.discount ^ n *
    match (x (n + 1)).getLast? with
    | none => if principal then M.outsidePrincipal else M.outsideAgent
    | some r => if principal then stagePrincipal M r else stageAgent M r

def IsIntegrable (M : Agency) (C : Realization M) : Prop :=
  ∀ (h : History M) (i : Bool),
    (∀ n, Integrable (discounted M i n) (trajectory M C h)) ∧
    Summable (fun n => ∫ x, ‖discounted M i n x‖ ∂trajectory M C h)

def payoff (M : Agency) (C : Realization M) (h : History M) (principal : Bool) : ℝ :=
  (1 - M.discount) * ∫ x, (∑' n, discounted M principal n x) ∂trajectory M C h

def IsRelational (M : Agency) (C : PublicPlan M × Realization M) : Prop :=
  C.2.profile = liftPlan M C.1 ∧ IsIntegrable M C.2

def IsSelfEnforcing (M : Agency) (C : PublicPlan M × Realization M) : Prop :=
  IsRelational M C ∧ ∀ (h : History M) (D : Realization M), IsIntegrable M D →
    (D.profile.agent = C.2.profile.agent → payoff M D h true ≤ payoff M C.2 h true) ∧
    (D.profile.principal = C.2.profile.principal →
      payoff M D h false ≤ payoff M C.2 h false)

def IsOptimal (M : Agency) (C : PublicPlan M × Realization M) : Prop :=
  IsSelfEnforcing M C ∧ ∀ D : PublicPlan M × Realization M, IsSelfEnforcing M D →
    payoff M D.2 [] false + payoff M D.2 [] true ≤
      payoff M C.2 [] false + payoff M C.2 [] true

/-- **Relational contracts between a principal and an agent.** For a risk-neutral agency model
with `0 ≤ δ < 1`, independently drawn private costs on `Θ`, admissible efforts in `[0, ē]`,
increasing effort costs vanishing at zero, conditional benefits on `[y̲, ȳ]`, and
`max_e S(e, θ) > ū + π̄ ≥ S(0, θ)`, the three classes are exactly
`{C | IsRelational M C}`, `{C | IsSelfEnforcing M C}`, and `{C | IsOptimal M C}`.
A relational contract is a public plan and its induced realization satisfying
`profile = liftPlan plan` and `IsIntegrable`. The plan prescribes salary, contingent payment,
acceptance, effort conditional on the current private cost, and both parties' payment decisions
at every public history `(w, d, φ, W)`. The performance signal contains the benefit and the fixed
observable subset of cost and effort. Salary is mandatory after acceptance; the principal controls
positive bonuses and the agent negative bonuses. Rejection yields the outside payoffs.
Continuation payoffs are `(1 - δ) E[∑ n, δ^n stagePayoff_n]`. Strategies have measurable induced
period kernels and absolutely integrable discounted payoff streams; rejection records no signal
and zero transfer. A public period stores the salary and an optional accepted `(φ, W)` pair,
with acceptance encoded by its presence. Finite histories have the measurable space induced by
their length-indexed tuple representation, and optional values by the disjoint union with a
singleton.
Strategies are pure. A unilateral continuation strategy after a public history `h` may use
the agent's private observations or the principal's own offers made since `h`.
`IsSelfEnforcing` requires `IsRelational` and Nash continuation play after every public history
against all such admissible unilateral strategies. `IsOptimal` additionally requires that no
self-enforcing contract have greater initial joint surplus. Neither property is required of an
arbitrary relational contract. The maximum in the model is attained, and `P` has full support on
`Θ`; admissible efforts form a measurable set and the cost function is jointly measurable.
The returned triple of sets specifies all three classes without choosing a contract or requiring
either refined class to be nonempty.
Source: J. Levin, "Relational incentive contracts", American Economic Review
93(3) (2003), 835–857, Section I. -/
public def_wanted relationalContract (M : Agency) (hM : IsAgency M) :
    {p : Set (PublicPlan M × Realization M) ×
        Set (PublicPlan M × Realization M) × Set (PublicPlan M × Realization M) //
      p.1 = {C | IsRelational M C} ∧
      p.2.1 = {C | IsSelfEnforcing M C} ∧
      p.2.2 = {C | IsOptimal M C}}

end WantedExt.Economics.RelationalContracts
