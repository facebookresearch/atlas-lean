/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card

/-!
# One-step controllability of a nonlinear network from a minimum dominating set

A directed network on `n` nodes with discrete-time dynamics, whose local maps depend only on
in-neighbours, driven under Conditions (#1) and (#2) to any target state in `D ^ n` in one
step, using node controls on a minimum dominating set and edge controls on the edges leaving
it.
-/

@[expose] public section

namespace WantedExt.Biology.OneStepControllabilityWanted

/-- A set `U` of nodes is a **dominating set** of the directed network `E` when every
node outside `U` has an in-neighbour in `U`. -/
def IsDominatingSet {n : ℕ} (E : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∉ U → ∃ j ∈ U, E j i

/-- A **minimum dominating set** (MDS) of the directed network `E`: a dominating set
with the least number of nodes. -/
def IsMinimumDominatingSet {n : ℕ} (E : Fin n → Fin n → Prop)
    (U : Finset (Fin n)) : Prop :=
  IsDominatingSet E U ∧ ∀ V : Finset (Fin n), IsDominatingSet E V → U.card ≤ V.card

/-- A control on `n` nodes: a pair `(u_node, u_edge)` of a real number `u_node i` for each node
`i` and a real number `u_edge j i` for each ordered pair of nodes `(j, i)`. The controlled
step for a set `U` reads `u_node i` only for nodes `i` of `U` and `u_edge j i` only for
`j ∈ U` and `i ∉ U`; when each local map depends only on in-neighbours, only the entries
`u_edge j i` for edges `j → i` leaving `U` matter. Ravindran et al. (2019, Methods) take the
control to be the vector of the entries `u_node i` for the nodes of `U` and `u_edge j i` for
the edges `j → i` outgoing from `U` (Condition (#1)). -/
abbrev Control (n : ℕ) := (Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- The controlled one-step map `F` for a set `U` of nodes, local maps `f i : ℝ^n → ℝ`, a state
`a ∈ ℝ^n` and a control `u`: a node `i` of `U` moves to its node control `u_node i`, while a
node `i` outside `U` applies `f i` to `a` with each value `a j` for `j ∈ U` replaced by the
edge control `u_edge j i`. When each local map depends only on the node's in-neighbours in
the network `E`, the replacement only matters along edges leaving `U`. -/
def controlledStep {n : ℕ} (_E : Fin n → Fin n → Prop)
    (f : (i : Fin n) → (Fin n → ℝ) → ℝ) (U : Finset (Fin n))
    (a : Fin n → ℝ) (u : Control n) : Fin n → ℝ :=
  fun i => if i ∈ U then u.1 i else f i (fun j => if j ∈ U then u.2 j i else a j)

/-- **One-step controllability from a minimum dominating set** (Methods, Proposition 1
of the source). Let `E` be a directed network on `n` nodes with discrete-time dynamics
`x i (t + 1) = f i (x · t)`, where each `f i` depends only on the in-neighbours of `i`
(`hlocal`). Fix a target domain `D ⊆ ℝ` and a minimum dominating set `U`. Assume
Condition (#1): every node of `U` receives its own overriding control signal and every edge
leaving `U` carries its own replacement signal, as built into `controlledStep`. Assume
Condition (#2): each `f i` can be steered to any value in `D` through any single in-neighbour
argument, whatever the values of the other arguments (`hsteer`). Then the network can be
driven from any state `a` to any state `b` in `D ^ n` in one step: there is a control `u`
with `F (a, u) = b`. Finiteness of the network is built in through `Fin n`, and minimality
is stated as in the source.

Sources: V. Ravindran, J. C. Nacher, T. Akutsu, M. Ishitsuka, A. Osadcenco,
V. Sunitha, G. Bagler, J.-M. Schwartz and D. L. Robertson, "Network controllability
analysis of intracellular signalling reveals viruses are actively controlling
molecular systems", Scientific Reports 9 (2019), 2066,
https://doi.org/10.1038/s41598-018-38224-9, PMCID: PMC6375943; J. C. Nacher and
T. Akutsu, "Dominating scale-free networks with variable scaling exponent:
heterogeneous networks are not difficult to control", New Journal of Physics 14
(2012), 073005. -/
public theorem_wanted oneStepControllability_of_minimumDominatingSet {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (f : (i : Fin n) → (Fin n → ℝ) → ℝ)
    (D : Set ℝ) (U : Finset (Fin n))
    (hU : IsMinimumDominatingSet E U)
    (hlocal : ∀ (i : Fin n) (x y : Fin n → ℝ),
      (∀ j : Fin n, E j i → x j = y j) → f i x = f i y)
    (hsteer : ∀ (i j : Fin n), E j i → ∀ (x : Fin n → ℝ) (b : ℝ),
      b ∈ D → ∃ a : ℝ, f i (Function.update x j a) = b)
    (a b : Fin n → ℝ) (hb : ∀ i : Fin n, b i ∈ D) :
    ∃ u : Control n, controlledStep E f U a u = b

end WantedExt.Biology.OneStepControllabilityWanted
