/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BackwardInduction
public import MathlibExt.GameTheory.PotentialGames
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace MathlibExt.GameTheory.SubgamePerfectEquilibriumWanted

/-- `none` labels chance nodes; `some i` labels nodes owned by player `i`.
The extra payoff coordinate at `none` is unused. -/
abbrev GameTree (ι : Type*) := PerfectInfoGame (Option ι)

/-- A normalized finite-support law at each chance node. -/
def ChanceLaws {ι : Type*} : GameTree ι → Type _
  | .leaf _ => PUnit
  | .node player (n := n) child =>
      (match player with
        | none => PMF (Fin (n + 1))
        | some _ => PUnit) × (∀ k, ChanceLaws (child k))

/-- A player's choices at all of that player's nodes, including off-path nodes. -/
def PureStrategy {ι : Type*} [DecidableEq ι] : GameTree ι → ι → Type _
  | .leaf _, _ => PUnit
  | .node player (n := n) child, i =>
      (if player = some i then Fin (n + 1) else PUnit) ×
        (∀ k, PureStrategy (child k) i)

instance pureStrategyFinite {ι : Type*} [DecidableEq ι] (t : GameTree ι) (i : ι) :
    Finite (PureStrategy t i) := by
  induction t with
  | leaf _ =>
      dsimp [PureStrategy]
      infer_instance
  | node player child ih =>
      have : ∀ k, Finite (PureStrategy (child k) i) := ih
      dsimp [PureStrategy]
      split_ifs <;> infer_instance

noncomputable instance pureStrategyFintype {ι : Type*} [DecidableEq ι]
    (t : GameTree ι) (i : ι) : Fintype (PureStrategy t i) := Fintype.ofFinite _

instance pureStrategyNonempty {ι : Type*} [DecidableEq ι] (t : GameTree ι) (i : ι) :
    Nonempty (PureStrategy t i) := by
  induction t with
  | leaf _ =>
      dsimp [PureStrategy]
      infer_instance
  | node player child ih =>
      have : ∀ k, Nonempty (PureStrategy (child k) i) := ih
      dsimp [PureStrategy]
      split_ifs <;> infer_instance

/-- Expected payoff, following the mover's choice and averaging at chance nodes. -/
noncomputable def expectedPayoff {ι : Type*} [DecidableEq ι] :
    (t : GameTree ι) → ChanceLaws t → (∀ i, PureStrategy t i) → ι → ℝ
  | .leaf payoff, _, _, i => payoff (some i)
  | .node none child, chance, σ, i =>
      ∑ k, (chance.1 k).toReal *
        expectedPayoff (child k) (chance.2 k) (fun j => (σ j).2 k) i
  | .node (some player) child, chance, σ, i =>
      let action := cast (ite_eq_left rfl) (σ player).1
      expectedPayoff (child action) (chance.2 action) (fun j => (σ j).2 action) i

/-- Apply a property to the whole game and recursively to every rooted subtree. -/
def InEverySubgame {ι : Type*} [DecidableEq ι]
    (P : ∀ t : GameTree ι, ChanceLaws t → (∀ i, PureStrategy t i) → Prop) :
    (t : GameTree ι) → ChanceLaws t → (∀ i, PureStrategy t i) → Prop
  | .leaf payoff, chance, σ => P (.leaf payoff) chance σ
  | .node player child, chance, σ =>
      P (.node player child) chance σ ∧
        ∀ k, InEverySubgame P (child k) (chance.2 k) (fun i => (σ i).2 k)

/-- A pure profile is subgame-perfect exactly when its restriction to every
rooted subtree is a pure Nash equilibrium there, including the whole tree and
unreachable subtrees. Players are finite, and each decision node has the
nonempty finite action type `Fin (n + 1)`. Chance nodes carry normalized laws
on that same finite action type. Costs are negated expected payoffs, so the
cost-minimizing prerequisite `IsPureNash` expresses payoff maximization.

Source: Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in
Strategic and Extensive Form", in *Algorithmic Game Theory*, Cambridge
University Press, 2007. -/
def_wanted subgamePerfectEquilibrium (ι : Type*) [Fintype ι] [DecidableEq ι]
    (t : GameTree ι) (chance : ChanceLaws t) :
    { equilibrium : (∀ i, PureStrategy t i) → Prop //
      ∀ σ, equilibrium σ ↔ InEverySubgame
        (fun u laws profile =>
          IsPureNash (fun i deviation => -expectedPayoff u laws deviation i) profile)
        t chance σ }

end MathlibExt.GameTheory.SubgamePerfectEquilibriumWanted
