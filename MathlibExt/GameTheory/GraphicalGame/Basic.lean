/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.GameTheory.StrategicGame
import Mathlib.Logic.Function.DependsOn

/-!
# Graphical games

A graphical game places the players at the vertices of an undirected graph. Each player has a
local payoff table that reads only the strategies of the player itself and of its neighbours, and
the player's payoff at a strategy profile of all players is that table applied to the profile's
restriction to the player's closed neighbourhood. With nonempty strategy sets these payoffs form
a strategic-form game, and every strategic-form game arises in this way from a graphical game on
the complete graph.

## Main definitions

* `MathlibExt.GameTheory.GraphicalGame`: a simple graph on the players and, for each player, a
  real local payoff table on the strategy profiles of its closed neighbourhood.
* `MathlibExt.GameTheory.GraphicalGame.payoff`: a player's payoff at a strategy profile of all
  players.
* `MathlibExt.GameTheory.GraphicalGame.toStrategicGame`: the strategic form of a graphical game
  whose strategy sets are nonempty.
* `MathlibExt.GameTheory.GraphicalGame.ofStrategicGame`: a strategic-form game as a graphical game
  on the complete graph.

## Main results

* `MathlibExt.GameTheory.GraphicalGame.payoff_congr`: a player's payoff depends only on the
  strategies of the players in its closed neighbourhood.
* `MathlibExt.GameTheory.GraphicalGame.exists_graph_eq_top_and_toStrategicGame_eq`: every
  strategic-form game is the strategic form of a graphical game on the complete graph.

## Implementation notes

Kearns defines graphical games for $n$ players with binary actions, calling the extension to more
actions straightforward, and with payoffs in $[0, 1]$; the neighbourhood $N(i)$ in his definition
contains the player $i$. Here the players and their strategies are arbitrary types,
payoffs are real numbers, the graph is a `SimpleGraph` (undirected and without loops), and the
closed neighbourhood $N[i] = \{i\} \cup N(i)$ of `i` in a graph `G` is `insert i (G.neighborSet i)`.
A graphical game asks nothing of its strategy types; its strategic form is a `StrategicGame`,
whose strategy sets must be nonempty, so `toStrategicGame` takes that as a hypothesis.

## References

* [M. Kearns, *Graphical Games* (§7.2, Definition 7.1 and the Remarks after it,
  pp. 161–162)][kearns2007graphical].
-/

@[expose] public section

namespace MathlibExt.GameTheory

/-- **Graphical game with local payoff tables.** Let $\iota$ be a set of players and, for each
player $i$, let $S_i$ be a set of strategies; neither needs to be finite or nonempty. A graphical
game consists of a simple graph $G$ on the players (undirected and without loops) and, for each
player $i$, a local payoff table $u_i : \prod_{j \in N[i]} S_j \to \mathbb{R}$, which assigns
a real number to each choice of strategies of the players in the closed neighbourhood
$N[i] = \{i\} \cup N(i)$ of $i$, where $N(i)$ is the set of neighbours of $i$ in $G$.

Source: introduced here, for the graphical games of [M. Kearns, *Graphical Games* (§7.2,
Definition 7.1, p. 162)][kearns2007graphical], which are defined there for $n$ players with
binary actions and payoffs in $[0, 1]$ (§7.2, p. 161), with a player's neighbourhood there
containing the player (p. 162). -/
structure GraphicalGame (ι : Type*) (S : ι → Type*) where
  /-- The undirected graph on the players. -/
  graph : SimpleGraph ι
  /-- Player `i`'s local payoff table: a real number for each choice of strategies of the
  players in the closed neighbourhood of `i`, made of `i` and its neighbours in `graph`. -/
  localPayoff : ∀ i, (∀ j : ↥(insert i (graph.neighborSet i)), S j) → ℝ

namespace GraphicalGame

variable {ι : Type*} {S : ι → Type*}

/-- **Payoff in a graphical game.** Consider a graphical game with players $i \in \iota$,
strategy sets $S_i$, a simple graph $G$ on the players, and local payoff tables $u_i$, where
$u_i$ assigns a real number to each choice of strategies of the players in the closed
neighbourhood $N[i] = \{i\} \cup N(i)$ of player $i$ and $N(i)$ is the set of neighbours of $i$
in $G$. The payoff of player $i$ at a strategy profile $s = (s_j)_{j \in \iota}$ of all players
is $u_i(s|_{N[i]})$, the value of $u_i$ at the restriction of $s$ to $N[i]$.

Source: introduced here, for the payoffs of the graphical games of [M. Kearns, *Graphical Games*
(§7.2, Definition 7.1, p. 162)][kearns2007graphical], which are defined there for $n$ players
with binary actions and payoffs in $[0, 1]$ (§7.2, p. 161). -/
def payoff (g : GraphicalGame ι S) (i : ι) (s : ∀ j, S j) : ℝ :=
  g.localPayoff i ((insert i (g.graph.neighborSet i)).domRestrict s)

/-- **Payoffs of a graphical game depend only on closed neighbourhoods.** In a graphical game
with players $i \in \iota$, strategy sets $S_i$ and a simple graph $G$ on the players, let $s$
and $t$ be strategy profiles of all players that agree on the closed neighbourhood
$N[i] = \{i\} \cup N(i)$ of a player $i$, where $N(i)$ is the set of neighbours of $i$ in $G$:
$s_j = t_j$ for every $j \in N[i]$. Then the payoff of $i$, the value of its local payoff table
at the restriction of the profile to $N[i]$, is the same at $s$ and at $t$.

Source: [M. Kearns, *Graphical Games* (§7.2, Definition 7.1, p. 162)][kearns2007graphical],
where it is part of the definition, for $n$ players with binary actions and payoffs in
$[0, 1]$ (§7.2, p. 161); derived here for arbitrary sets of players and strategies and real
payoffs, as a corollary of Mathlib's `dependsOn_iff_exists_comp`. -/
theorem payoff_congr (g : GraphicalGame ι S) (i : ι) {s t : ∀ j, S j}
    (h : ∀ j ∈ insert i (g.graph.neighborSet i), s j = t j) :
    g.payoff i s = g.payoff i t := by
  have hd : DependsOn (g.payoff i) (insert i (g.graph.neighborSet i)) :=
    dependsOn_iff_exists_comp.mpr ⟨g.localPayoff i, rfl⟩
  exact hd h

/-- **Strategic form of a graphical game.** For a graphical game with players $i \in \iota$,
nonempty strategy sets $S_i$, a simple graph $G$ on the players and local payoff tables $u_i$
(each $u_i$ assigns a real number to each choice of strategies of the players in the closed
neighbourhood $N[i] = \{i\} \cup N(i)$ of $i$, where $N(i)$ is the set of neighbours of $i$ in
$G$), the strategic-form game with the same players and strategy sets in which the payoff of
player $i$ at a strategy profile $s$ of all players is $u_i(s|_{N[i]})$, the value of $u_i$ at the
restriction of $s$ to $N[i]$.

Source: introduced here, for the normal-form game that a graphical game of [M. Kearns,
*Graphical Games* (§7.2, Definition 7.1 and the Remarks after it, p. 162)][kearns2007graphical]
represents, which is considered there for $n$ players with binary actions and payoffs in
$[0, 1]$ (§7.2, p. 161). -/
def toStrategicGame (g : GraphicalGame ι S) (h : ∀ i, Nonempty (S i)) : StrategicGame ι S where
  payoff := g.payoff
  strategy_nonempty := h

-- The strategic form's payoffs are the graphical game's payoffs.
@[simp] theorem toStrategicGame_payoff (g : GraphicalGame ι S) (h : ∀ i, Nonempty (S i)) :
    (g.toStrategicGame h).payoff = g.payoff :=
  rfl

/-- **A strategic-form game as a graphical game on the complete graph.** For a strategic-form
game $\Gamma$ with players $i \in \iota$, nonempty strategy sets $S_i$ and payoffs $\pi_i$, the
graphical game on the same players and strategy sets whose graph is the complete graph on
$\iota$, in which any two distinct players are neighbours, and whose local payoff table of player
$i$ sends each choice $s = (s_j)_{j \in \iota}$ of strategies of the players in the closed
neighbourhood of $i$, which is the set of all players, to $\pi_i(s)$.

Source: introduced here, for the representation of a normal-form game on the complete graph in
[M. Kearns, *Graphical Games* (§7.2, Remarks after Definition 7.1, p. 162)][kearns2007graphical],
which is given there for $n$ players with binary actions and payoffs in $[0, 1]$ (§7.2,
p. 161). -/
def ofStrategicGame (Γ : StrategicGame ι S) : GraphicalGame ι S where
  graph := ⊤
  localPayoff i t := Γ.payoff i fun j =>
    t ⟨j, Set.mem_insert_iff.mpr ((em (j = i)).imp id fun hj =>
      (SimpleGraph.top_adj i j).mpr (Ne.symm hj))⟩

-- The graphical game of a strategic-form game lives on the complete graph.
@[simp] theorem graph_ofStrategicGame (Γ : StrategicGame ι S) :
    (ofStrategicGame Γ).graph = ⊤ :=
  rfl

-- Its payoffs are those of the strategic-form game.
@[simp] theorem payoff_ofStrategicGame (Γ : StrategicGame ι S) :
    (ofStrategicGame Γ).payoff = Γ.payoff :=
  rfl

-- Its strategic form is the strategic-form game itself.
theorem toStrategicGame_ofStrategicGame (Γ : StrategicGame ι S) :
    (ofStrategicGame Γ).toStrategicGame Γ.strategy_nonempty = Γ :=
  rfl

/-- **Every strategic-form game is a graphical game on the complete graph.** Let $\Gamma$ be a
strategic-form (normal-form) game with players $i \in \iota$, nonempty strategy sets $S_i$ and
real payoffs $\pi_i$. There is a graphical game with the same players and strategy sets whose
graph is the complete graph on $\iota$ and whose strategic form is $\Gamma$: for every player $i$
and every strategy profile $s$, the value of the local payoff table of $i$ at the restriction of
$s$ to the closed neighbourhood of $i$ (here the set of all players) is $\pi_i(s)$.

Source: [M. Kearns, *Graphical Games* (§7.2, Remarks after Definition 7.1,
p. 162)][kearns2007graphical], which states it for $n$ players with binary actions and payoffs
in $[0, 1]$ (§7.2, p. 161); derived here for arbitrary sets of players and strategies and real
payoffs. -/
theorem exists_graph_eq_top_and_toStrategicGame_eq (Γ : StrategicGame ι S) :
    ∃ g : GraphicalGame ι S, g.graph = ⊤ ∧ g.toStrategicGame Γ.strategy_nonempty = Γ :=
  ⟨ofStrategicGame Γ, rfl, toStrategicGame_ofStrategicGame Γ⟩

end GraphicalGame

end MathlibExt.GameTheory
