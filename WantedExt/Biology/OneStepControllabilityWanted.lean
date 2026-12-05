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

A directed network on `n` nodes with discrete-time dynamics driven to any target
state in `D ^ n` in one step, using node controls on a minimum dominating set and
edge controls on the edges leaving it.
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

/-- A control vector for Condition (#1): `node` overrides the next state of each node
of the dominating set, and `edge j i` replaces the value of `j` seen by `i` along
each edge leaving the dominating set. -/
abbrev Control (n : ℕ) := (Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- The controlled one-step map `F`: a node of `U` moves to its node control, while a
node outside `U` applies its local map to the current state with every value coming
from `U` replaced by the corresponding edge control. Since each local map depends
only on in-neighbours (`hlocal` in the theorem below), the replacement only matters
along edges leaving `U`. -/
def controlledStep {n : ℕ} (_E : Fin n → Fin n → Prop)
    (f : (i : Fin n) → (Fin n → ℝ) → ℝ) (U : Finset (Fin n))
    (a : Fin n → ℝ) (u : Control n) : Fin n → ℝ :=
  fun i => if i ∈ U then u.1 i else f i (fun j => if j ∈ U then u.2 j i else a j)

/-- **One-step controllability from a minimum dominating set** (Methods, Proposition 1
of the source). Let `E` be a directed network on `n` nodes with discrete-time dynamics
`x i (t + 1) = f i (x · t)`, where each `f i` depends only on the in-neighbours of `i`
(`hlocal`). Fix a target domain `D ⊆ ℝ` and a minimum dominating set `U`. Under
Condition (#1) — every node of `U` receives its own overriding control signal and
every edge leaving `U` carries its own replacement signal, as built into
`controlledStep` — and Condition (#2) — each `f i` can be steered to any value in `D`
by any single in-neighbour argument (`hsteer`) — the network can be driven from any
state `a` to any state `b` in `D ^ n` in one step: there is a control vector `u` with
`F (a, u) = b`. Finiteness of the network is built in through `Fin n`; only the
dominating property of `U` drives the conclusion, while minimality is stated as in
the source.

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
