/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import MathlibExt.GameTheory.ApproximateCore
import MathlibExt.GameTheory.ConvexGame
import Mathlib.Tactic.Linarith

/-!
# Submodular cost-sharing games

A cost-sharing game on a finite set of agents is submodular, or concave, when the cost of a union
of two coalitions plus the cost of their intersection is at most the sum of their costs. An
allocation is core-feasible on a coalition when no subset of that coalition pays more than its
cost, and a coalition is tight when it pays exactly its cost.

## Implementation notes

* Costs are those of a `CoopGame` read as a cost function, as in `ApproximateCore`: a real number
  for every coalition, with the empty coalition costing `0`. Coalitions in the statements are
  finite sets of agents, coerced to sets.
* Shares are real numbers for all agents. Core-feasibility on a coalition `T` ignores the shares
  of agents outside `T`.
* The lattice form of submodularity is the diminishing-returns form of `IsSubmodular` for the
  cost of finite coalitions: one direction takes the coalitions `insert x S` and `T`, the other
  goes through `CoopGame.isConvex_of_isSupermodularOn` for the negated game.

## References

* N. Immorlica, M. Mahdian and V. S. Mirrokni, *Limitations of cross-monotonic cost-sharing
  schemes*, in the authors' full version posted on Immorlica's page (the version read), Section 2,
  footnote 1 and Definition 2.3; published in ACM Transactions on Algorithms 4(2) (2008), 1–25.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CoalitionalGames

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore
open Cslib.Algorithms.Lean.MaxNTimesCoverage (IsSubmodular)

variable {Agent : Type*}

-- The lattice inequality `c(S ∪ T) + c(S ∩ T) ≤ c(S) + c(T)` for all coalitions `S` and `T`.
@[nolint docBlame]
def IsSubmodularCost [DecidableEq Agent] (c : CoopGame Agent) : Prop :=
  ∀ S T : Finset Agent,
    c.charFun ↑(S ∪ T) + c.charFun ↑(S ∩ T) ≤ c.charFun ↑S + c.charFun ↑T

-- Core-feasibility of the shares `α` on the coalition `T`: no subset of `T` pays more than its
-- cost.
@[nolint docBlame]
def IsCoreFeasibleOn (c : CoopGame Agent) (T : Finset Agent) (α : Agent → ℝ) : Prop :=
  ∀ S ⊆ T, ∑ j ∈ S, α j ≤ c.charFun ↑S

-- Tightness of the coalition `S` under the shares `α`: `S` pays exactly its cost.
@[nolint docBlame]
def IsTight (c : CoopGame Agent) (S : Finset Agent) (α : Agent → ℝ) : Prop :=
  ∑ j ∈ S, α j = c.charFun ↑S

-- The lattice inequality for coalitions is the diminishing-returns form of submodularity of the
-- cost of finite coalitions.
theorem isSubmodularCost_iff_isSubmodular [Finite Agent] [DecidableEq Agent] (c : CoopGame Agent) :
    IsSubmodularCost c ↔ IsSubmodular fun S : Finset Agent => c.charFun ↑S := by
  constructor
  · intro h S T x hST hx
    have h' := h (insert x S) T
    rw [Finset.insert_union, Finset.union_eq_right.mpr hST, Finset.insert_inter_of_notMem hx,
      Finset.inter_eq_left.mpr hST] at h'
    linarith
  · intro h S T
    have hconv : (-c).IsConvex := by
      refine CoopGame.isConvex_of_isSupermodularOn ?_
      intro P₁ P₂ e h₁₂ _ _ he
      have hf₁ := Set.toFinite P₁
      have hf₂ := Set.toFinite P₂
      have key := h hf₁.toFinset hf₂.toFinset e (Set.Finite.toFinset_subset_toFinset.mpr h₁₂)
        (by simpa using he)
      simp only [Finset.coe_insert, Set.Finite.coe_toFinset] at key
      change -c.charFun P₂ - -c.charFun (insert e P₂) ≤ -c.charFun P₁ - -c.charFun (insert e P₁)
      linarith
    have h' := hconv ↑S ↑T
    change -c.charFun ↑S + -c.charFun ↑T ≤ -c.charFun (↑S ∪ ↑T) + -c.charFun (↑S ∩ ↑T) at h'
    rw [Finset.coe_union, Finset.coe_inter]
    linarith

-- The shares that are core-feasible on all agents and make the grand coalition tight are the
-- allocations in the `1`-core.
theorem isCoreFeasibleOn_univ_and_isTight_univ_iff [Fintype Agent] (c : CoopGame Agent)
    (α : Agent → ℝ) :
    IsCoreFeasibleOn c univ α ∧ IsTight c univ α ↔ IsGammaCore c 1 α := by
  constructor
  · rintro ⟨hf, ht⟩
    refine ⟨?_, fun S => hf S (Finset.subset_univ S)⟩
    rw [one_mul, ← Finset.coe_univ]
    exact ht.ge
  · intro h
    refine ⟨fun S _ => h.noOvercharge S, le_antisymm (h.noOvercharge univ) ?_⟩
    have hb := h.budgetBalance
    rw [one_mul, ← Finset.coe_univ] at hb
    exact hb

/-- **Submodular cost-sharing game.** Let $c$ be a cost-sharing game on a finite set $A$ of
agents: a real cost $c(S)$ for every coalition $S \subseteq A$, with $c(\emptyset) = 0$. The game
is *submodular* (concave) if $c(S \cup T) + c(S \cap T) \le c(S) + c(T)$ for all coalitions
$S, T$. An allocation $\alpha$ on a set $T$ is *core-feasible* if
$\sum_{j \in S} \alpha_j \le c(S)$ for all $S \subseteq T$, and a coalition $S$ is *tight* if
equality holds, $\sum_{j \in S} \alpha_j = c(S)$.

Here the value is the triple of the submodularity condition, the core-feasibility predicate of a
coalition $T$ and real shares $\alpha$ of all agents, of which the shares of agents outside $T$
are not used, and the tightness predicate of a coalition $S$ and shares $\alpha$, with these
descriptions. The value also records that the submodularity condition says that the cost
$S \mapsto c(S)$ is a submodular set function, adding an agent to a coalition costing at most
as much as adding it to a smaller coalition, and that the shares that are core-feasible on $A$
and make $A$ tight are exactly the allocations in the $1$-core of $c$.

Source's version: Immorlica, Mahdian and Mirrokni say that an allocation $\psi$ for a set $S$ of
agents is in the $\alpha$-core when it is $\alpha$-budget balanced and
$\sum_{i \in T} \psi(i) \le C(T)$ for every $T \subseteq S$ (Definition 2.3); the second
condition is the page's core-feasibility on $S$. Their costs and shares are nonnegative. They
refer to submodular cost functions, noting that these are also known as concave games
(footnote 1), without writing out the inequality, and tight coalitions do not appear there.

Source: N. Immorlica, M. Mahdian and V. S. Mirrokni, "Limitations of cross-monotonic
cost-sharing schemes", in the authors' full version posted on Immorlica's page (the version
read), Section 2, footnote 1 (p. 2) and Definition 2.3 (p. 4); published in ACM Transactions on
Algorithms 4(2) (2008), 1–25 (not read). -/
def submodularCostSharingGame [Fintype Agent] [DecidableEq Agent] (c : CoopGame Agent) :
    {G : Prop × (Finset Agent → (Agent → ℝ) → Prop) × (Finset Agent → (Agent → ℝ) → Prop) //
      (G.1 ↔ ∀ S T : Finset Agent,
        c.charFun ↑(S ∪ T) + c.charFun ↑(S ∩ T) ≤ c.charFun ↑S + c.charFun ↑T) ∧
      (G.1 ↔ IsSubmodular fun S : Finset Agent => c.charFun ↑S) ∧
      (∀ T α, G.2.1 T α ↔ ∀ S ⊆ T, ∑ j ∈ S, α j ≤ c.charFun ↑S) ∧
      (∀ S α, G.2.2 S α ↔ ∑ j ∈ S, α j = c.charFun ↑S) ∧
      ∀ α, G.2.1 univ α ∧ G.2.2 univ α ↔ IsGammaCore c 1 α} :=
  ⟨(IsSubmodularCost c, IsCoreFeasibleOn c, IsTight c), Iff.rfl,
    isSubmodularCost_iff_isSubmodular c, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    isCoreFeasibleOn_univ_and_isTight_univ_iff c⟩

end Cslib.Algorithms.Lean.CoalitionalGames
