/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-!
# The approximate majority network and its deterministic switch

The approximate majority network has three species, two of them competing and one undecided, and
four reactions in which each competitor catalyses the conversion of the other through the
undecided state. This module gives that network, the solutions of its mass-action kinetics on
the simplex of a fixed total count, and the deterministic behaviour of those solutions as a
wanted statement: conservation, the three equilibria the source names, the amplification of the
margin and the switch to the initial majority, with the stability of the equilibria.

The stochastic behaviour of the network as a population protocol, and its transformation into
the cell-cycle switch, are not stated here.

## References

* L. Cardelli and A. Csikász-Nagy, "The cell cycle switch computes approximate majority",
  *Scientific Reports* 2 (2012) 656, <https://doi.org/10.1038/srep00656>.
-/

@[expose] public section

namespace WantedExt.Biology.ApproximateMajoritySwitchWanted

open Filter MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped Topology

/-- The three species of the approximate majority network: `0` is `x`, `1` is `y`, and `2` is
the undecided state `b`. -/
abbrev Species := Fin 3

/-- The four reactions of the approximate majority network, in the order
`x + y → x + b`, `x + y → y + b`, `x + b → x + x`, `y + b → y + y`. -/
abbrev Reaction := Fin 4

/-- **The approximate majority network.** Over the species `x`, `y` and the undecided state `b`,
its four reactions are `x + y → x + b`, `x + y → y + b`, `x + b → x + x` and `y + b → y + y`:
each of `x` and `y` catalyses the conversion of the other through `b`. -/
def amNetwork : ReactionNetwork Species Reaction where
  src r := ![![1, 1, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] r
  prod r := ![![1, 0, 1], ![0, 1, 1], ![2, 0, 0], ![0, 2, 0]] r

/-- `c` solves the mass-action kinetics of the approximate majority network with rate constant
`k` from time zero on: at every `t ≥ 0` each species' count is differentiable in time with
derivative the corresponding component of the mass-action vector field, which for
`c t = (x, y, b)` is `(k * x * (b - y), k * y * (b - x), k * (2 * x * y - x * b - y * b))`.
Only nonnegative times are asked for: the simplex is forward invariant but not backward
invariant, since `b' = 2 k x y > 0` where `b = 0` and `x, y > 0`, so a state of the simplex need
have no solution on the whole line, and asking for one would empty the statements below. -/
def IsAMSolution (k : ℝ) (c : ℝ → Species → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ s : Species,
    HasDerivAt (fun u => c u s) (amNetwork.massActionField (fun _ => k) (c t) s) t

/-- The nonnegative states of total count `N`: the simplex `x + y + b = N` with `x, y, b ≥ 0`. -/
def simplex (N : ℝ) : Set (Species → ℝ) :=
  {v | (∀ s, 0 ≤ v s) ∧ v 0 + v 1 + v 2 = N}

/-- The state with counts `x`, `y` and `b`. -/
def state (x y b : ℝ) : Species → ℝ := ![x, y, b]

/-- `a` is a Lyapunov stable equilibrium of the approximate majority kinetics at rate `k` within
the simplex of total count `N`: for every `ε > 0` there is `δ > 0` such that every solution
starting in that simplex within `δ` of `a` stays within `ε` of `a` for all later times.
Distances are those of the supremum metric on `Species → ℝ`. -/
def IsStableIn (k N : ℝ) (a : Species → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ c : ℝ → Species → ℝ, IsAMSolution k c → c 0 ∈ simplex N →
    dist (c 0) a < δ → ∀ t, 0 ≤ t → dist (c t) a < ε

/-- **Approximate majority network and the cell-cycle switch: the deterministic behaviour.**
Let `N > 0` be a total count and `k > 0` a rate constant. Along every solution of the mass-action
kinetics of `amNetwork` at rate `k` that starts in the simplex of total count `N`:

* the total count `x + y + b` stays equal to `N`, and the state stays nonnegative;
* the pure states `(N, 0, 0)` and `(0, N, 0)`, the interior state `(N/3, N/3, N/3)` and the
  all-undecided state `(0, 0, N)` are equilibria of the mass-action field;
* the margin satisfies `(x - y)' = k * b * (x - y)` at every nonnegative time, so, since
  `b ≥ 0` along such a solution, an initial imbalance is amplified and never changes sign;
* the system switches to the initial majority: if `x 0 > y 0` then `x t → N`, `y t → 0` and
  `b t → 0` as `t → ∞`, and symmetrically if `y 0 > x 0`.

Moreover the two pure states are Lyapunov stable in that simplex, while the interior state is
not. The all-undecided state `(0, 0, N)` is an equilibrium as well, which the source does not
name; the four are not claimed to be all of them.

This is the deterministic half of the page: the mass-action ordinary differential equation, its
three equilibria, the amplification identity and the switch to the initial majority. The page's
stochastic clauses, which concern the continuous-time Markov chain on counts, the
`O(N log N)` interaction bound, the `ω(√N log N)` reliability margin and robustness against
`o(√N)` Byzantine agents, are not stated here, nor is the transformation of the network into the
cell-cycle switch.

Source: L. Cardelli and A. Csikász-Nagy, "The cell cycle switch computes approximate majority",
*Scientific Reports* 2 (2012) 656, https://doi.org/10.1038/srep00656: Results, "AM network",
equation (1) for the four reactions, and "AM and CC as isolated systems" with "Timing of
transitions" and Figure 1B for the bistability, the two stable pure states and the unstable
steady state at equal concentrations. The source does not prove the margin identity, the forward
invariance of the simplex, the convergence to the initial majority, or the Lyapunov stability of
the pure states; it shows the switching numerically (Figure 1B, row 2). The all-undecided
equilibrium is derived here: the source does not name it. -/
theorem_wanted am_deterministic_switch (k N : ℝ) (hk : 0 < k) (hN : 0 < N) :
    (∀ c : ℝ → Species → ℝ, IsAMSolution k c → c 0 ∈ simplex N →
        ∀ t, 0 ≤ t → c t ∈ simplex N) ∧
      amNetwork.massActionField (fun _ => k) (state N 0 0) = 0 ∧
      amNetwork.massActionField (fun _ => k) (state 0 N 0) = 0 ∧
      amNetwork.massActionField (fun _ => k) (state (N / 3) (N / 3) (N / 3)) = 0 ∧
      amNetwork.massActionField (fun _ => k) (state 0 0 N) = 0 ∧
      (∀ c : ℝ → Species → ℝ, IsAMSolution k c → ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun u => c u 0 - c u 1) (k * c t 2 * (c t 0 - c t 1)) t) ∧
      (∀ c : ℝ → Species → ℝ, IsAMSolution k c → c 0 ∈ simplex N → c 0 1 < c 0 0 →
        Tendsto (fun t => c t 0) atTop (𝓝 N) ∧ Tendsto (fun t => c t 1) atTop (𝓝 0) ∧
          Tendsto (fun t => c t 2) atTop (𝓝 0)) ∧
      (∀ c : ℝ → Species → ℝ, IsAMSolution k c → c 0 ∈ simplex N → c 0 0 < c 0 1 →
        Tendsto (fun t => c t 1) atTop (𝓝 N) ∧ Tendsto (fun t => c t 0) atTop (𝓝 0) ∧
          Tendsto (fun t => c t 2) atTop (𝓝 0)) ∧
      IsStableIn k N (state N 0 0) ∧ IsStableIn k N (state 0 N 0) ∧
      ¬ IsStableIn k N (state (N / 3) (N / 3) (N / 3))

/-! ### The field is the page's differential equation

`WantedExt` has no test library that may import it, so the check that this encoding of the four
reactions gives the page's mass-action equations
`x' = k x (b - y)`, `y' = k y (b - x)` and `b' = k (2 x y - x b - y b)` lives here. -/

example (k x y b : ℝ) :
    amNetwork.massActionField (fun _ => k) (state x y b) 0 = k * x * (b - y) := by
  simp [ReactionNetwork.massActionField, amNetwork, state, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  ring

example (k x y b : ℝ) :
    amNetwork.massActionField (fun _ => k) (state x y b) 1 = k * y * (b - x) := by
  simp [ReactionNetwork.massActionField, amNetwork, state, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  ring

example (k x y b : ℝ) :
    amNetwork.massActionField (fun _ => k) (state x y b) 2 =
      k * (2 * x * y - x * b - y * b) := by
  simp [ReactionNetwork.massActionField, amNetwork, state, Fin.sum_univ_succ,
    Fin.prod_univ_succ]
  ring

end WantedExt.Biology.ApproximateMajoritySwitchWanted
