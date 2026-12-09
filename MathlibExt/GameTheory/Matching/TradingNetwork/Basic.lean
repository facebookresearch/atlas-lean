/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Basic
public import Mathlib.Logic.Relation

/-!
# Acyclic trading networks with bilateral contracts

This module defines the acyclic trading networks of Ostrovsky (2008): finitely many agents trade
through bilateral contracts, each with a seller and a buyer, along a supply chain without cycles.
Each agent has a strict preference over the sets of its own contracts, which induces its choice
function, and the choice functions are fully substitutable: contracts on the same side are
substitutes and contracts on opposite sides are complements.

## Main definitions

* `AcyclicTradingNetwork`: an acyclic trading network with bilateral contracts and full
  substitutability.

## Implementation notes

An agent's strict preference over the subsets of its contracts `X_i` is the list of these subsets
from best to worst, each listed once, and its choice from a set `Y` of contracts is the first
listed subset of `Y` (main's `Contracts.Market.rankedChoice`). As every subset of `X_i` is
listed, the empty set included, the choice from `Y` is the best subset of `Y ∩ X_i`.

The acyclicity of the network is the irreflexivity of the transitive closure of the relation
"some contract has seller `a` and buyer `b`".

## References

* M. Ostrovsky, *Stability in supply chain networks*, American Economic Review 98(3) (2008),
  897–923, Section I (pp. 900–903). <https://web.stanford.edu/~ost/papers/chains.pdf>
* J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
  competitive equilibrium in trading networks*, Journal of Political Economy 121(5) (2013),
  966–1005, Section II.A, Definition 1 (pp. 974–975).
  <https://web.stanford.edu/~ost/papers/stabce.pdf>
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

open Finset
open MathlibExt.GameTheory.Matching.Contracts

/-- **Acyclic trading network with bilateral contracts and full substitutability.** An *acyclic
trading network with bilateral contracts* consists of a finite set $I$ of agents and a finite
set $X$ of contracts, each contract $x \in X$ with a seller $s(x) \in I$ and a buyer
$b(x) \in I$, $s(x) \ne b(x)$, such that the directed graph on $I$ with an edge from $s(x)$ to
$b(x)$ for every contract $x$ is acyclic; and, for each agent $i$, a strict preference
$\succ_i$ over the subsets of $X_i = X_i^b \cup X_i^s$, where $X_i^b = \{x \in X : b(x) = i\}$
and $X_i^s = \{x \in X : s(x) = i\}$ are the contracts in which $i$ buys and sells. The
preference induces the choice function $C_i$, with $C_i(Y)$ the $\succ_i$-best subset of
$Y \cap X_i$ for $Y \subseteq X$; let $C_i^b(Y) = C_i(Y) \cap X_i^b$ and
$C_i^s(Y) = C_i(Y) \cap X_i^s$. The choice functions are *fully substitutable*: for every agent
$i$, all $Y^b \subseteq \tilde Y^b \subseteq X_i^b$ and all $Y^s \subseteq \tilde Y^s \subseteq
X_i^s$,

$$C_i^b(\tilde Y^b \cup Y^s) \cap Y^b \subseteq C_i^b(Y^b \cup Y^s), \qquad
C_i^s(Y^b \cup \tilde Y^s) \cap Y^s \subseteq C_i^s(Y^b \cup Y^s),$$

$$C_i^s(Y^b \cup Y^s) \subseteq C_i^s(\tilde Y^b \cup Y^s), \qquad
C_i^b(Y^b \cup Y^s) \subseteq C_i^b(Y^b \cup \tilde Y^s).$$

Here the agents and the contracts form finite types, the acyclicity says that no agent is
related to itself by the transitive closure of the relation "some contract has seller $a$ and
buyer $b$", and the preference $\succ_i$ is the list of the subsets of $X_i$ from best to worst,
each listed once, so that $C_i(Y)$ is the first listed subset of $Y$.

Source: introduced here, for the supply chain networks of M. Ostrovsky, *Stability in supply chain
networks*, American Economic Review 98(3) (2008), Section I and Section I.A (pp. 900–902), which
are stated there with contracts that also carry a serial number and a price, with an
upstream–downstream partial order on the agents in which every seller comes before its buyer, and
with same-side substitutability and cross-side complementarity stated through the rejected and the
chosen contracts (p. 902); and for the full substitutability of J. W. Hatfield, S. D. Kominers,
A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and competitive equilibrium in trading
networks*, Journal of Political Economy 121(5) (2013), Section II.A, Definition 1 (pp. 974–975),
which is stated there for choice correspondences where they are single-valued, through the
rejected contracts on the side that expands and the chosen contracts on the other side. -/
structure AcyclicTradingNetwork (I X : Type*) [Fintype I] [Fintype X] [DecidableEq I]
    [DecidableEq X] where
  -- The seller of a contract.
  seller : X → I
  -- The buyer of a contract.
  buyer : X → I
  -- No agent trades with itself.
  seller_ne_buyer : ∀ x, seller x ≠ buyer x
  -- The supply chain has no cycle.
  acyclic : ∀ i, ¬ Relation.TransGen (fun a b ↦ ∃ x, seller x = a ∧ buyer x = b) i i
  -- Agent `i`'s strict preference: the subsets of its contracts, best first.
  pref : I → List (Finset X)
  -- Each subset is listed once.
  pref_nodup : ∀ i, (pref i).Nodup
  -- The listed sets are the subsets of the agent's contracts.
  mem_pref : ∀ i Y, Y ∈ pref i ↔ Y ⊆ univ.filter (fun x ↦ seller x = i ∨ buyer x = i)
  -- Full substitutability of the induced choice functions.
  fullSubstitutability : ∀ (i : I) (Yb Ybt Ys Yst : Finset X), Yb ⊆ Ybt →
    Ybt ⊆ univ.filter (fun x ↦ buyer x = i) → Ys ⊆ Yst →
    Yst ⊆ univ.filter (fun x ↦ seller x = i) →
      (Market.rankedChoice (pref i) (Ybt ∪ Ys)).filter (fun x ↦ buyer x = i) ∩ Yb ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ buyer x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Yst)).filter (fun x ↦ seller x = i) ∩ Ys ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ seller x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ seller x = i) ⊆
          (Market.rankedChoice (pref i) (Ybt ∪ Ys)).filter (fun x ↦ seller x = i) ∧
        (Market.rankedChoice (pref i) (Yb ∪ Ys)).filter (fun x ↦ buyer x = i) ⊆
          (Market.rankedChoice (pref i) (Yb ∪ Yst)).filter (fun x ↦ buyer x = i)

namespace AcyclicTradingNetwork

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  (N : AcyclicTradingNetwork I X)

/- The contracts `X_i^b` in which agent `i` buys. -/
def buys (i : I) : Finset X := univ.filter (fun x ↦ N.buyer x = i)

/- The contracts `X_i^s` in which agent `i` sells. -/
def sells (i : I) : Finset X := univ.filter (fun x ↦ N.seller x = i)

/- The contracts `X_i` of agent `i`. -/
def contracts (i : I) : Finset X := univ.filter (fun x ↦ N.seller x = i ∨ N.buyer x = i)

/- Agent `i`'s choice `C_i(Y)` from a set `Y` of contracts. -/
def choice (i : I) (Y : Finset X) : Finset X := Market.rankedChoice (N.pref i) Y

variable {N}

theorem mem_buys {i : I} {x : X} : x ∈ N.buys i ↔ N.buyer x = i := by simp [buys]

theorem mem_sells {i : I} {x : X} : x ∈ N.sells i ↔ N.seller x = i := by simp [sells]

theorem mem_contracts {i : I} {x : X} : x ∈ N.contracts i ↔ N.seller x = i ∨ N.buyer x = i := by
  simp [contracts]

theorem contracts_eq_buys_union_sells (i : I) : N.contracts i = N.buys i ∪ N.sells i := by
  ext x
  simp only [mem_contracts, mem_union, mem_buys, mem_sells, or_comm]

theorem disjoint_buys_sells (i : I) : Disjoint (N.buys i) (N.sells i) := by
  rw [disjoint_left]
  intro x hb hs
  rw [mem_buys] at hb
  rw [mem_sells] at hs
  exact N.seller_ne_buyer x (hs.trans hb.symm)

theorem buys_subset_contracts (i : I) : N.buys i ⊆ N.contracts i := by
  rw [contracts_eq_buys_union_sells]
  exact subset_union_left

theorem sells_subset_contracts (i : I) : N.sells i ⊆ N.contracts i := by
  rw [contracts_eq_buys_union_sells]
  exact subset_union_right

theorem choice_subset (i : I) (Y : Finset X) : N.choice i Y ⊆ Y :=
  Market.rankedChoice_subset _ _

theorem choice_subset_contracts (i : I) (Y : Finset X) : N.choice i Y ⊆ N.contracts i := by
  rcases Market.rankedChoice_eq_empty_or_mem (N.pref i) Y with h | h
  · rw [choice, h]
    exact empty_subset _
  · exact (N.mem_pref i _).1 h

/- Irrelevance of rejected contracts: removing rejected contracts leaves the choice unchanged. -/
theorem choice_irc (i : I) {S T : Finset X} (hTS : N.choice i T ⊆ S) (hST : S ⊆ T) :
    N.choice i S = N.choice i T :=
  Market.rankedChoice_irc _ hTS hST

theorem choice_choice (i : I) (Y : Finset X) : N.choice i (N.choice i Y) = N.choice i Y :=
  choice_irc i subset_rfl (choice_subset i Y)

/- The choice from `Y` only depends on the agent's contracts in `Y`. -/
theorem choice_inter_contracts (i : I) (Y : Finset X) :
    N.choice i (Y ∩ N.contracts i) = N.choice i Y :=
  choice_irc i (subset_inter (choice_subset i Y) (choice_subset_contracts i Y)) inter_subset_left

/- The four inclusions of full substitutability, with `C_i^b(Y) = C_i(Y) ∩ X_i^b` and
`C_i^s(Y) = C_i(Y) ∩ X_i^s`. -/
theorem fullSubstitutability' (i : I) {Yb Ybt Ys Yst : Finset X} (h1 : Yb ⊆ Ybt)
    (h2 : Ybt ⊆ N.buys i) (h3 : Ys ⊆ Yst) (h4 : Yst ⊆ N.sells i) :
    N.choice i (Ybt ∪ Ys) ∩ N.buys i ∩ Yb ⊆ N.choice i (Yb ∪ Ys) ∩ N.buys i ∧
      N.choice i (Yb ∪ Yst) ∩ N.sells i ∩ Ys ⊆ N.choice i (Yb ∪ Ys) ∩ N.sells i ∧
      N.choice i (Yb ∪ Ys) ∩ N.sells i ⊆ N.choice i (Ybt ∪ Ys) ∩ N.sells i ∧
      N.choice i (Yb ∪ Ys) ∩ N.buys i ⊆ N.choice i (Yb ∪ Yst) ∩ N.buys i := by
  have hb : ∀ S : Finset X, S.filter (fun x ↦ N.buyer x = i) = S ∩ N.buys i := fun S ↦ by
    ext x
    simp [mem_buys]
  have hs : ∀ S : Finset X, S.filter (fun x ↦ N.seller x = i) = S ∩ N.sells i := fun S ↦ by
    ext x
    simp [mem_sells]
  have h := N.fullSubstitutability i Yb Ybt Ys Yst h1 h2 h3 h4
  simpa only [hb, hs, choice] using h

end AcyclicTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
