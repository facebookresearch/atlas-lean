/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Disclosure to a receiver with a uniform outside option

Rayo and Segal's model of optimal information disclosure: a Sender who knows the realized
prospect commits to a disclosure rule, and a Receiver with an outside option uniform on $[0, 1]$
accepts the prospect on the basis of the signal shown. The module defines the prospects,
disclosure rules, the probability and the posterior payoffs of a signal, the two players' expected
payoffs, profit-maximizing rules, the pool of a signal, and the (strictly) ordered and unordered
relations, and bundles them in one declaration.

## Main definitions

* `disclosureModel`: the notions above, for given prospects and a finite signal set.

## Implementation notes

* A disclosure rule with the finite signal set `S` maps each prospect to a point of Mathlib's
  standard simplex `StdSimplex ℝ S`.
* The posterior payoffs of a signal sent with probability zero are zero, by division by zero; the
  expected payoffs sum only over the signals sent with positive probability, as in the source, and
  statements that compare signals by their posterior payoffs range over those signals.
* A profit-maximizing rule maximizes the Sender's expected payoff over the disclosure rules with
  signal sets in the same universe. This changes nothing: the Sender's payoff does not change when
  the signals are relabeled, and every universe holds a copy of every finite signal set.
* The page states all these notions, so `disclosureModel` bundles them, pinning each to its helper
  by an equation; `DisclosureProblem`, `DisclosureData` and the other definitions are helpers,
  with `--` comments and `@[nolint docBlame]`.

## References

* L. Rayo and I. Segal, *Optimal information disclosure*, the authors' manuscript of July 28,
  2009, Sections 3 and 4, the version read; published in Journal of Political Economy 118(5)
  (2010), 949–987 (not read).
-/

@[expose] public section

open Finset Convexity

namespace Domains.Economics.MechanismDesign.OptimalInformationDisclosure

universe u

-- Helper: the prospects of the disclosure problem: for each of the `N` prospects, its probability,
-- positive, summing to `1`, its profit to the Sender and its value to the Receiver, in `[0, 1]`.
@[nolint docBlame]
structure DisclosureProblem (N : ℕ) where
  prob : Fin N → ℝ
  profit : Fin N → ℝ
  value : Fin N → ℝ
  prob_pos : ∀ i, 0 < prob i
  sum_prob : ∑ i, prob i = 1
  value_mem : ∀ i, value i ∈ Set.Icc (0 : ℝ) 1

attribute [nolint docBlame] DisclosureProblem.prob DisclosureProblem.profit DisclosureProblem.value
  DisclosureProblem.prob_pos DisclosureProblem.sum_prob DisclosureProblem.value_mem

-- A disclosure rule with the finite signal set `S`: for each prospect `i`, the distribution
-- `σ i` of the signal shown.
@[nolint docBlame]
abbrev DisclosureRule (N : ℕ) (S : Type u) : Type u := Fin N → StdSimplex ℝ S

namespace DisclosureProblem

variable {N : ℕ} (P : DisclosureProblem N) {S : Type u} [Fintype S]

-- The payoffs `(π_i, v_i)` of the prospect `i`.
@[nolint docBlame]
def payoffs (i : Fin N) : ℝ × ℝ := (P.profit i, P.value i)

-- The probability `q_s` that the signal `s` is sent.
@[nolint docBlame]
noncomputable def signalProb (σ : DisclosureRule N S) (s : S) : ℝ :=
  ∑ i, P.prob i * (σ i).weights s

-- The posterior expected profit `E[π | s]` of the signal `s`, zero when `q_s = 0`.
@[nolint docBlame]
noncomputable def posteriorProfit (σ : DisclosureRule N S) (s : S) : ℝ :=
  (∑ i, P.prob i * (σ i).weights s * P.profit i) / P.signalProb σ s

-- The posterior expected value `E[v | s]` of the signal `s`, zero when `q_s = 0`.
@[nolint docBlame]
noncomputable def posteriorValue (σ : DisclosureRule N S) (s : S) : ℝ :=
  (∑ i, P.prob i * (σ i).weights s * P.value i) / P.signalProb σ s

-- The posterior payoffs `(E[π | s], E[v | s])` of the signal `s`, `(0, 0)` when `q_s = 0`;
-- compare signals by them only among the signals sent with positive probability.
@[nolint docBlame]
noncomputable def posteriorPayoffs (σ : DisclosureRule N S) (s : S) : ℝ × ℝ :=
  (P.posteriorProfit σ s, P.posteriorValue σ s)

-- The signals sent with positive probability.
@[nolint docBlame]
noncomputable def sentSignals (σ : DisclosureRule N S) : Finset S :=
  univ.filter fun s => 0 < P.signalProb σ s

-- The Sender's expected payoff `U_S`.
@[nolint docBlame]
noncomputable def senderPayoff (σ : DisclosureRule N S) : ℝ :=
  ∑ s ∈ P.sentSignals σ, P.signalProb σ s * P.posteriorProfit σ s * P.posteriorValue σ s

-- The Receiver's expected payoff `U_R`.
@[nolint docBlame]
noncomputable def receiverPayoff (σ : DisclosureRule N S) : ℝ :=
  ∑ s ∈ P.sentSignals σ, P.signalProb σ s * (P.posteriorValue σ s ^ 2 / 2)

-- A profit-maximizing rule: no disclosure rule gives the Sender a higher expected payoff.
@[nolint docBlame]
def IsProfitMaximizing (σ : DisclosureRule N S) : Prop :=
  ∀ (S' : Type u) [Fintype S'] (σ' : DisclosureRule N S'), P.senderPayoff σ' ≤ P.senderPayoff σ

end DisclosureProblem

-- The pool of the signal `s`: the prospects for which `s` is sent with positive probability.
@[nolint docBlame]
noncomputable def pool {N : ℕ} {S : Type u} (σ : DisclosureRule N S) (s : S) : Finset (Fin N) :=
  univ.filter fun i => 0 < (σ i).weights s

-- Two points of the plane are ordered: one is below the other componentwise.
@[nolint docBlame]
def Ordered (a b : ℝ × ℝ) : Prop :=
  a ≤ b ∨ b ≤ a

-- Two points of the plane are unordered: one is below the other in the first coordinate and above
-- it in the second.
@[nolint docBlame]
def Unordered (a b : ℝ × ℝ) : Prop :=
  (a.1, -a.2) ≤ (b.1, -b.2) ∨ (b.1, -b.2) ≤ (a.1, -a.2)

-- Two points of the plane are strictly ordered: ordered and not unordered.
@[nolint docBlame]
def StrictlyOrdered (a b : ℝ × ℝ) : Prop :=
  Ordered a b ∧ ¬ Unordered a b

-- Two points of the plane are strictly unordered: unordered and not ordered.
@[nolint docBlame]
def StrictlyUnordered (a b : ℝ × ℝ) : Prop :=
  Unordered a b ∧ ¬ Ordered a b

-- Helper: the notions of the disclosure problem with `N` prospects and the finite signal set `S`.
@[nolint docBlame]
structure DisclosureData (N : ℕ) (S : Type u) where
  payoffs : Fin N → ℝ × ℝ
  signalProb : DisclosureRule N S → S → ℝ
  posteriorPayoffs : DisclosureRule N S → S → ℝ × ℝ
  senderPayoff : DisclosureRule N S → ℝ
  receiverPayoff : DisclosureRule N S → ℝ
  isProfitMaximizing : DisclosureRule N S → Prop
  pool : DisclosureRule N S → S → Finset (Fin N)
  ordered : ℝ × ℝ → ℝ × ℝ → Prop
  unordered : ℝ × ℝ → ℝ × ℝ → Prop
  strictlyOrdered : ℝ × ℝ → ℝ × ℝ → Prop
  strictlyUnordered : ℝ × ℝ → ℝ × ℝ → Prop

attribute [nolint docBlame] DisclosureData.payoffs DisclosureData.signalProb
  DisclosureData.posteriorPayoffs DisclosureData.senderPayoff DisclosureData.receiverPayoff
  DisclosureData.isProfitMaximizing DisclosureData.pool DisclosureData.ordered
  DisclosureData.unordered DisclosureData.strictlyOrdered DisclosureData.strictlyUnordered

/-- **Disclosure to a receiver with a uniform outside option.** A *prospect* is drawn from a finite
set $P = \{1, \dots, N\}$, prospect $i$ with probability $p_i > 0$, where $\sum_{i \in P} p_i = 1$.
Prospect $i$ has *profit* $\pi_i \in \mathbb{R}$ to the Sender and *value* $v_i \in [0, 1]$ to the
Receiver.

A *disclosure rule* $\langle \sigma, S \rangle$ is a finite set $S$ of signals and a map
$\sigma : P \to \Delta(S)$, where $\sigma_s(i)$ is the probability that signal $s$ is shown when
prospect $i$ is realized. Signal $s$ is sent with total probability
$q_s = \sum_{i \in P} p_i \sigma_s(i)$, and for $q_s > 0$ its *posterior payoffs* are
$\mathbb{E}[\pi \mid s] = \frac{1}{q_s} \sum_{i \in P} p_i \sigma_s(i) \pi_i$ and
$\mathbb{E}[v \mid s] = \frac{1}{q_s} \sum_{i \in P} p_i \sigma_s(i) v_i$. For $q_s = 0$ the
posterior payoffs are taken to be $0$; they enter neither payoff below.

The Sender commits to the rule, a prospect is drawn, a signal is drawn from $\sigma(i)$ and shown
to the Receiver, and the Receiver, who privately observes an outside option $r$ drawn uniformly
from $[0, 1]$ independently of the prospect and the signal, accepts if and only if
$\mathbb{E}[v \mid s] \ge r$. Accepting gives the Sender $\pi_i$ and the Receiver $v_i - r$;
rejecting gives both $0$. Given signal $s$ the Receiver accepts with probability
$\mathbb{E}[v \mid s]$, so the Sender's and the Receiver's expected payoffs are
$U_S(\sigma) = \sum_{s \in S : q_s > 0} q_s \mathbb{E}[\pi \mid s] \mathbb{E}[v \mid s]$ and
$U_R(\sigma) = \sum_{s \in S : q_s > 0} q_s \frac{1}{2} \mathbb{E}[v \mid s]^2$.

A disclosure rule is *profit-maximizing* if it maximizes $U_S$ over all disclosure rules. The
*pool* of a signal $s$ is $P_s = \{i \in P : \sigma_s(i) > 0\}$.

Two points $(\pi, v)$ and $(\pi', v')$ of $\mathbb{R}^2$ are *ordered* if $(\pi, v) \le (\pi', v')$
or $(\pi', v') \le (\pi, v)$ componentwise, and *unordered* if $(\pi, -v) \le (\pi', -v')$ or
$(\pi', -v') \le (\pi, -v)$. They are *strictly ordered* if they are ordered and not unordered,
and *strictly unordered* if they are unordered and not ordered. Two prospects, or two signals, are
(strictly) ordered or unordered when their payoffs, or posterior payoffs, are.

Source: introduced here, for the model of L. Rayo and I. Segal, *Optimal information disclosure*, in
the authors' manuscript of July 28, 2009 (the version read), Section 3 (Definition 1 and the timing,
p. 8; the Receiver's acceptance rule with an outside option uniform on $[0, 1]$ and the payoffs (1)
and (2), p. 9) and Section 4 (Definition 2, p. 11, and Definition 3, p. 12), which are stated there
for finitely many prospects with positive probabilities and values in $[0, 1]$; published in Journal
of Political Economy 118 (2010), 949–987 (not read). -/
noncomputable def disclosureModel {N : ℕ} (P : DisclosureProblem N) (S : Type u) [Fintype S] :
    { d : DisclosureData N S //
      d.payoffs = P.payoffs ∧ d.signalProb = P.signalProb ∧
      d.posteriorPayoffs = P.posteriorPayoffs ∧ d.senderPayoff = P.senderPayoff ∧
      d.receiverPayoff = P.receiverPayoff ∧ d.isProfitMaximizing = P.IsProfitMaximizing ∧
      d.pool = pool ∧ d.ordered = Ordered ∧ d.unordered = Unordered ∧
      d.strictlyOrdered = StrictlyOrdered ∧ d.strictlyUnordered = StrictlyUnordered } :=
  ⟨⟨P.payoffs, P.signalProb, P.posteriorPayoffs, P.senderPayoff, P.receiverPayoff,
      P.IsProfitMaximizing, pool, Ordered, Unordered, StrictlyOrdered, StrictlyUnordered⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Domains.Economics.MechanismDesign.OptimalInformationDisclosure
