/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Screening with moral hazard under limited liability

The model of Gottlieb and Moreira (2022). A risk-neutral principal contracts with a risk-neutral
agent who has a private type `θ` and chooses an effort `e`; output takes one of finitely many
values `x_1 < ⋯ < x_N`, which a type-`θ` agent who exerts effort `e` produces with the
probabilities `p^θ_e`, at the cost `c^θ_e`. A contract `w ∈ ℝ^N` pays `w_i` on output `x_i`. A
mechanism assigns a contract and an effort to each type, subject to limited liability and
incentive compatibility.

The family of output distributions is multiplicatively separable if all effort switches move the
distributions along one direction `h`. Gottlieb and Moreira show that this holds exactly when
contracts are ranked by their incentives in the same way for all types and pairs of efforts.

## Main definitions

* `Model`: the types, efforts, outputs, output probabilities and costs.
* `Model.agentPayoff`, `Model.principalPayoff`: the payoffs `v^θ_e(w)` and `u^θ_e(w)`.
* `Mechanism`: mechanisms with limited liability and incentive compatibility, and
  `Mechanism.OffersSingleContract`, `Mechanism.IsBounded`.
* `MultiplicativelySeparable`: multiplicative separability of a family of vectors `p^θ_e`.
* `paymentGain`, `OrderedInIncentives`: the payment gain of an effort switch under a contract, and
  families ordered in terms of incentives.

## Main statements

* `multiplicativelySeparable_iff_orderedInIncentives`: multiplicative separability is equivalent
  to being ordered in terms of incentives.

## Implementation notes

Outputs are indexed by `Fin N`, so contracts, the vectors `p^θ_e` and the direction `h` of
multiplicative separability are functions `Fin N → ℝ`; the source's functions on the set of
outputs `{x_1, …, x_N}` are these, as the outputs are distinct. The model requires only a topology
on the efforts, for the continuity of the probabilities and costs, and no structure on the types.
Participation, which the source's mechanisms also require, follows from limited liability and
incentive compatibility, as the source's proof of Theorem 1 in Appendix A notes; this is
`Mechanism.agentPayoff_nonneg`. For contracts with nonnegative payments, as in a mechanism, a bound
on all payments is a bound on the set of contracts `{w^θ : θ ∈ Θ} ⊂ ℝ^N` in any norm, which is the
source's boundedness. When `p^θ_e` and `p^θ_ẽ` are the output distributions of type `θ` under two
efforts, the payment gain `paymentGain` is the change in the type's expected payment under a
contract. The theorem on multiplicative separability holds for every family of real vectors; its
proof is linear algebra: under a family ordered in terms of incentives, every payment gain vanishes
on the kernel of a nonzero one, by splitting a contract into its positive and negative parts, and
so is a multiple of it.

## References

* D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*,
  Theoretical Economics 17(3) (2022) 1357–1401, Section 2, Definition 1, Section 2.1 (Theorem 1),
  Appendix A (the proof of Theorem 1, equations (4)–(7)) and Appendix C (Definition 3 and
  Proposition 4). Read in the published version, open access under CC BY-NC 4.0.
-/

@[expose] public section

namespace Domains.Economics.ScreeningMoralHazard

open Finset

variable {Θ E : Type*} {N : ℕ}

/-! ### The model -/

/-- **Screening with moral hazard under limited liability.** A model with a set `Θ` of types, a
topological space `E` of efforts and `N` outputs consists of output values `x_1 < ⋯ < x_N`
(`output`), for each type `θ` and effort `e` probabilities `p^θ_{e,i} ≥ 0` of the outputs `x_i`
(`prob θ e i`) that sum to `1`, and a cost `c^θ_e` (`cost θ e`), such that for each type `θ` the
maps `e ↦ p^θ_{e,i}` and `e ↦ c^θ_e` are continuous and some effort `e` has `c^θ_e ≤ 0`. A
type-`θ` agent who exerts effort `e` produces `x_i` with probability `p^θ_{e,i}` and bears the
cost `c^θ_e`.

Source: introduced here, for the model of D. Gottlieb and H. Moreira, *Simple contracts with
adverse selection and moral hazard*, Theoretical Economics 17(3) (2022) 1357–1401, Section 2,
which is stated there for a measurable space of types with a probability measure, a compact metric
space of efforts with `min_e c^θ_e ≤ 0`, maps `(e, θ) ↦ p^θ_e(x_i)` and `(e, θ) ↦ c^θ_e` that are
continuous in both variables, and probabilities bounded below by some `p̲ > 0` (Assumption 1). -/
structure Model (Θ E : Type*) [TopologicalSpace E] (N : ℕ) where
  /-- The output values `x_1 < ⋯ < x_N`. -/
  output : Fin N → ℝ
  /-- The outputs are increasing. -/
  output_strictMono : StrictMono output
  /-- The probability `p^θ_{e,i}` of the output `x_i` for type `θ` and effort `e`. -/
  prob : Θ → E → Fin N → ℝ
  /-- The probabilities are nonnegative. -/
  prob_nonneg : ∀ θ e i, 0 ≤ prob θ e i
  /-- The probabilities of each type and effort sum to `1`. -/
  sum_prob : ∀ θ e, ∑ i, prob θ e i = 1
  /-- The cost `c^θ_e` of effort `e` for type `θ`. -/
  cost : Θ → E → ℝ
  /-- The probabilities are continuous in the effort. -/
  continuous_prob : ∀ θ i, Continuous fun e => prob θ e i
  /-- The costs are continuous in the effort. -/
  continuous_cost : ∀ θ, Continuous (cost θ)
  /-- Some effort has a nonpositive cost. -/
  exists_cost_nonpos : ∀ θ, ∃ e, cost θ e ≤ 0

namespace Model

variable [TopologicalSpace E] (M : Model Θ E N)

/-- **The agent's payoff.** For a type `θ`, an effort `e` and a contract `w ∈ ℝ^N`, which pays
`w_i` on the output `x_i`, the payoff of the type-`θ` agent is
`v^θ_e(w) = ∑_i p^θ_{e,i} w_i - c^θ_e`.

Source: introduced here, for the agent's payoff `v^θ_e(w)` of D. Gottlieb and H. Moreira, *Simple
contracts with adverse selection and moral hazard*, Theoretical Economics 17(3) (2022) 1357–1401,
Section 2, the payoffs in (IC), and Appendix A, equation (4), which is stated there for their
model, under their Assumption 1. -/
noncomputable def agentPayoff (θ : Θ) (e : E) (w : Fin N → ℝ) : ℝ :=
  ∑ i, M.prob θ e i * w i - M.cost θ e

/-- **The principal's payoff.** For a type `θ`, an effort `e` and a contract `w ∈ ℝ^N`, the
principal's payoff from the type-`θ` agent is `u^θ_e(w) = ∑_i p^θ_{e,i} (x_i - w_i)`.

Source: introduced here, for the principal's payoff `u^θ_e(w)` of D. Gottlieb and H. Moreira,
*Simple contracts with adverse selection and moral hazard*, Theoretical Economics 17(3) (2022)
1357–1401, Section 2, the integrand of the principal's profit (1), and Appendix A, equation (5),
which is stated there for their model, under their Assumption 1. -/
noncomputable def principalPayoff (θ : Θ) (e : E) (w : Fin N → ℝ) : ℝ :=
  ∑ i, M.prob θ e i * (M.output i - w i)

end Model

/-- **Mechanisms with limited liability.** A mechanism `(w, e)` of a model assigns to each type
`θ` a contract `w^θ ∈ ℝ^N` (`contract θ`) and an effort `e(θ)` (`effort θ`), subject to limited
liability, `w^θ_i ≥ 0` for every type `θ` and output `i`, and incentive compatibility,
`v^θ_{e(θ)}(w^θ) ≥ v^θ_ê(w^θ̂)` for all types `θ`, `θ̂` and efforts `ê`, where `v` is the agent's
payoff.

Source: introduced here, for the direct mechanisms of D. Gottlieb and H. Moreira, *Simple
contracts with adverse selection and moral hazard*, Theoretical Economics 17(3) (2022)
1357–1401, Section 2, which are stated there as measurable maps that satisfy (IC), (LL) and the
participation constraint (IR) (see `Mechanism.agentPayoff_nonneg`). -/
structure Mechanism [TopologicalSpace E] (M : Model Θ E N) where
  /-- The contract `w^θ` of each type. -/
  contract : Θ → Fin N → ℝ
  /-- The effort `e(θ)` of each type. -/
  effort : Θ → E
  /-- Limited liability: every payment is nonnegative. -/
  limitedLiability : ∀ θ i, 0 ≤ contract θ i
  /-- Incentive compatibility: no type gains by reporting another type or exerting another
  effort. -/
  incentiveCompatible : ∀ θ θ' e', M.agentPayoff θ e' (contract θ') ≤
    M.agentPayoff θ (effort θ) (contract θ)

namespace Mechanism

variable [TopologicalSpace E] {M : Model Θ E N} (m : Mechanism M)

/-- **Mechanisms that offer a single contract.** A mechanism `(w, e)` offers the single contract
`w ∈ ℝ^N` if `w^θ = w` for every type `θ`.

Source: introduced here, for the mechanisms "that offer a single contract to all types" of
D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*,
Theoretical Economics 17(3) (2022) 1357–1401, Section 2.1, Theorem 1, which are stated there for
their model, under their Assumption 1. -/
def OffersSingleContract (w : Fin N → ℝ) : Prop :=
  ∀ θ, m.contract θ = w

/-- **Bounded mechanisms.** A mechanism `(w, e)` is bounded if some real number bounds all its
payments `w^θ_i`, that is, `sup_{θ, i} w^θ_i < ∞`.

Source: introduced here, for the bounded sets of contracts of D. Gottlieb and H. Moreira, *Simple
contracts with adverse selection and moral hazard*, Theoretical Economics 17(3) (2022) 1357–1401,
Appendix A, the proof of Theorem 1, which is stated there as the boundedness of the set
`{w^θ : θ ∈ Θ} ⊂ ℝ^N`. -/
def IsBounded : Prop :=
  ∃ B : ℝ, ∀ θ i, m.contract θ i ≤ B

-- Under a mechanism each type gets at least minus the cost of every effort.
theorem neg_cost_le_agentPayoff (θ : Θ) (e : E) :
    -M.cost θ e ≤ M.agentPayoff θ (m.effort θ) (m.contract θ) := by
  refine le_trans ?_ (m.incentiveCompatible θ θ e)
  have h : 0 ≤ ∑ i, M.prob θ e i * m.contract θ i :=
    sum_nonneg fun i _ => mul_nonneg (M.prob_nonneg θ e i) (m.limitedLiability θ i)
  rw [Model.agentPayoff]
  linarith

-- Participation holds: under a mechanism every type gets a nonnegative payoff.
theorem agentPayoff_nonneg (θ : Θ) : 0 ≤ M.agentPayoff θ (m.effort θ) (m.contract θ) := by
  obtain ⟨e, he⟩ := M.exists_cost_nonpos θ
  linarith [m.neg_cost_le_agentPayoff θ e]

end Mechanism

/-! ### Multiplicative separability and ordered incentives -/

/-- **Multiplicative separability.** A family of vectors `p^θ_e ∈ ℝ^N`, indexed by types `θ` and
efforts `e`, satisfies multiplicative separability if there are a vector `h ∈ ℝ^N` and a function
`I` of efforts and types with `p^θ_{e,i} - p^θ_{ẽ,i} = [I(ẽ, θ) - I(e, θ)] h_i` for all efforts
`e`, `ẽ`, types `θ` and outputs `i`.

Source: introduced here, for the multiplicative separability of D. Gottlieb and H. Moreira,
*Simple contracts with adverse selection and moral hazard*, Theoretical Economics 17(3) (2022)
1357–1401, Definition 1, which is stated there for the output distributions of their model, with
`h` a function on the set of outputs, as
`p^θ_e(x) + I(e, θ) h(x) = p^θ_ẽ(x) + I(ẽ, θ) h(x)`. -/
def MultiplicativelySeparable (p : Θ → E → Fin N → ℝ) : Prop :=
  ∃ (h : Fin N → ℝ) (I : E → Θ → ℝ), ∀ e e' θ i, p θ e i - p θ e' i = (I e' θ - I e θ) * h i

/-- **Payment gain of an effort switch.** For a family of vectors `p^θ_e ∈ ℝ^N`, a type `θ`,
efforts `e` and `ẽ` and a contract `w ∈ ℝ^N`, the payment gain of moving from `ẽ` to `e` is
`Δ^θ_{e,ẽ}(w) = ∑_i (p^θ_{e,i} - p^θ_{ẽ,i}) w_i`.

Source: introduced here, for the linear functionals `ϕ_{θ,e,ẽ}` of D. Gottlieb and H. Moreira,
*Simple contracts with adverse selection and moral hazard*, Theoretical Economics 17(3) (2022)
1357–1401, Appendix C, the proof of Proposition 4, which are stated there for the output
distributions of their model. -/
def paymentGain (p : Θ → E → Fin N → ℝ) (θ : Θ) (e e' : E) (w : Fin N → ℝ) : ℝ :=
  ∑ i, (p θ e i - p θ e' i) * w i

/-- **Families ordered in terms of incentives.** A family of vectors `p^θ_e ∈ ℝ^N`, indexed by
types `θ` and efforts `e`, is ordered in terms of incentives if, for any two contracts `w` and
`w̃` with nonnegative payments, whenever some type `θ₀` and efforts `e₀`, `ẽ₀` with
`p^θ₀_e₀ ≠ p^θ₀_ẽ₀` have `Δ^θ₀_{e₀,ẽ₀}(w) = Δ^θ₀_{e₀,ẽ₀}(w̃)`, then
`Δ^θ_{e,ẽ}(w) = Δ^θ_{e,ẽ}(w̃)` for every type `θ` and efforts `e`, `ẽ`, where `Δ` is the payment
gain of an effort switch.

Source: introduced here, for the distributions of outputs ordered in terms of incentives of
D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*,
Theoretical Economics 17(3) (2022) 1357–1401, Appendix C, Definition 3, which is stated there for
the output distributions of their model. -/
def OrderedInIncentives (p : Θ → E → Fin N → ℝ) : Prop :=
  ∀ w w' : Fin N → ℝ, (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ w' i) →
    ∀ θ₀ e₀ e₀', p θ₀ e₀ ≠ p θ₀ e₀' →
      paymentGain p θ₀ e₀ e₀' w = paymentGain p θ₀ e₀ e₀' w' →
        ∀ θ e e', paymentGain p θ e e' w = paymentGain p θ e e' w'

-- The payment gain is linear in the contract.
theorem paymentGain_sub (p : Θ → E → Fin N → ℝ) (θ : Θ) (e e' : E) (w w' : Fin N → ℝ) :
    paymentGain p θ e e' (w - w') = paymentGain p θ e e' w - paymentGain p θ e e' w' := by
  simp only [paymentGain, Pi.sub_apply, mul_sub, sum_sub_distrib]

-- Under multiplicative separability the payment gain is a multiple of `w ↦ ∑_i h_i w_i`.
theorem paymentGain_eq_mul {p : Θ → E → Fin N → ℝ} {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, p θ e i - p θ e' i = (I e' θ - I e θ) * h i) (θ : Θ) (e e' : E)
    (w : Fin N → ℝ) :
    paymentGain p θ e e' w = (I e' θ - I e θ) * ∑ i, h i * w i := by
  simp only [paymentGain, hMS, mul_sum, mul_assoc]

-- Under a family ordered in terms of incentives, every payment gain vanishes where a nonzero one
-- does, for any contract: split the contract into its positive and negative parts.
theorem paymentGain_eq_zero_of_orderedInIncentives {p : Θ → E → Fin N → ℝ}
    (hord : OrderedInIncentives p) {θ₀ : Θ} {e₀ e₀' : E} (hne : p θ₀ e₀ ≠ p θ₀ e₀')
    {w : Fin N → ℝ} (hw : paymentGain p θ₀ e₀ e₀' w = 0) (θ : Θ) (e e' : E) :
    paymentGain p θ e e' w = 0 := by
  set wp : Fin N → ℝ := fun i => max (w i) 0
  set wm : Fin N → ℝ := fun i => max (-w i) 0
  have hsplit : w = wp - wm := by
    funext i
    simp only [wp, wm, Pi.sub_apply, max_zero_sub_max_neg_zero_eq_self]
  have h0 : paymentGain p θ₀ e₀ e₀' wp = paymentGain p θ₀ e₀ e₀' wm := by
    have := paymentGain_sub p θ₀ e₀ e₀' wp wm
    rw [← hsplit, hw] at this
    linarith
  have h1 := hord wp wm (fun i => le_max_right _ _) (fun i => le_max_right _ _) θ₀ e₀ e₀' hne h0
    θ e e'
  rw [hsplit, paymentGain_sub, h1, sub_self]

/-- **Multiplicative separability iff incentives are ordered.** A family of vectors
`p^θ_e ∈ ℝ^N`, indexed by types `θ` and efforts `e`, satisfies multiplicative separability if and
only if it is ordered in terms of incentives.

Source's version: Gottlieb and Moreira state the equivalence of these two conditions and a third
one for the output distributions of their model under their Assumption 1, with types in a
measurable space, efforts in a compact metric space, probabilities continuous in the type and the
effort and bounded below by some `p̲ > 0`; the equivalence of the two conditions holds for every
family of real vectors and is stated here so.

Source: D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*,
Theoretical Economics 17(3) (2022) 1357–1401, Appendix C, Proposition 4, the equivalence of (i)
and (ii), and its proof. -/
theorem multiplicativelySeparable_iff_orderedInIncentives (p : Θ → E → Fin N → ℝ) :
    MultiplicativelySeparable p ↔ OrderedInIncentives p := by
  constructor
  · -- Under multiplicative separability every payment gain is a multiple of one functional.
    rintro ⟨h, I, hMS⟩ w w' _ _ θ₀ e₀ e₀' hne heq θ e e'
    simp only [paymentGain_eq_mul hMS] at heq ⊢
    have hc : I e₀' θ₀ - I e₀ θ₀ ≠ 0 := by
      intro hc
      apply hne
      funext i
      have := hMS e₀ e₀' θ₀ i
      rw [hc, zero_mul] at this
      linarith
    rw [mul_right_inj' hc] at heq
    rw [heq]
  · intro hord
    by_cases hall : ∀ θ e e', p θ e = p θ e'
    · -- If no effort switch moves a distribution, take `h = 0`.
      refine ⟨0, 0, fun e e' θ i => ?_⟩
      simp [hall θ e e']
    · push Not at hall
      obtain ⟨θ₀, e₀, e₀', hne⟩ := hall
      obtain ⟨j, hj⟩ : ∃ j, p θ₀ e₀ j - p θ₀ e₀' j ≠ 0 := by
        by_contra! hcon
        exact hne (funext fun i => sub_eq_zero.mp (hcon i))
      set φ₀ : Fin N → ℝ := fun i => p θ₀ e₀ i - p θ₀ e₀' i with hφ₀
      refine ⟨φ₀, fun e θ => -p θ e j / φ₀ j, fun e e' θ i => ?_⟩
      -- The contract `φ₀_j 1_i - φ₀_i 1_j` has zero payment gain under `(θ₀, e₀, e₀')`.
      set w : Fin N → ℝ := fun k => (if k = i then φ₀ j else 0) - (if k = j then φ₀ i else 0)
      have hw : paymentGain p θ₀ e₀ e₀' w = 0 := by
        simp only [paymentGain, w, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
          mem_univ, ite_true, φ₀]
        ring
      have h := paymentGain_eq_zero_of_orderedInIncentives hord hne hw θ e e'
      simp only [paymentGain, w, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
        mem_univ, ite_true] at h
      have hj' : φ₀ j ≠ 0 := hj
      field_simp
      linear_combination h

/-! ### Effort switches under multiplicative separability -/

namespace Model

variable [TopologicalSpace E] (M : Model Θ E N)

-- Under multiplicative separability, the type-`θ` agent's gain from switching from effort `ẽ`
-- to effort `e` under a contract `w` is `-[I(e, θ) - I(ẽ, θ)] ∑_i h_i w_i + c^θ_ẽ - c^θ_e`.
theorem agentPayoff_sub_agentPayoff {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i) (θ : Θ)
    (e e' : E) (w : Fin N → ℝ) :
    M.agentPayoff θ e w - M.agentPayoff θ e' w =
      -(I e θ - I e' θ) * ∑ i, h i * w i + M.cost θ e' - M.cost θ e := by
  have h1 : ∑ i, M.prob θ e i * w i - ∑ i, M.prob θ e' i * w i =
      (I e' θ - I e θ) * ∑ i, h i * w i := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_mul, hMS, mul_assoc]
  simp only [agentPayoff]
  linarith

-- Under multiplicative separability, the switch from effort `ẽ` to effort `e` under a contract
-- `w` changes the principal's payoff by `-[I(e, θ) - I(ẽ, θ)] ∑_i h_i (x_i - w_i)`.
theorem principalPayoff_sub_principalPayoff {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i) (θ : Θ)
    (e e' : E) (w : Fin N → ℝ) :
    M.principalPayoff θ e w - M.principalPayoff θ e' w =
      -(I e θ - I e' θ) * ∑ i, h i * (M.output i - w i) := by
  simp only [principalPayoff]
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul, hMS]
  ring

end Model

end Domains.Economics.ScreeningMoralHazard
