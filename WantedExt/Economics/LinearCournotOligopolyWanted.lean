/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame

/-!
# The all-active equilibrium of a linear Cournot oligopoly

`n ≥ 1` firms choose nonnegative real quantities; the inverse demand is the clipped linear
`P(Q) = max (a - b Q) 0`, and firm `i` has constant marginal cost `c i` with `0 < c i < a`. When
every firm's candidate quantity `(a - (n + 1) c i + ∑ j, c j) / ((n + 1) b)` is positive, that
profile is the unique pure Nash equilibrium. A pure Nash equilibrium is
`MathlibExt.GameTheory.PotentialGame.IsPureNash` for the costs given by negative profits, over the
strategy sets `Set.Ici 0`.
-/

@[expose] public section

namespace WantedExt.Economics.LinearCournotOligopolyWanted

open MathlibExt.GameTheory.PotentialGame

/-- **All-active equilibrium in a linear Cournot oligopoly.** Let `n ≥ 1` firms each choose a real
quantity `q i ≥ 0`, with total `Q = ∑ j, q j`, inverse demand `P(Q) = max (a - b Q) 0` with
`a, b > 0`, and constant marginal costs `0 < c i < a`; firm `i` maximizes its profit
`q i * (P(Q) - c i)`. Assume `a - (n + 1) * c i + ∑ j, c j > 0` for every `i`. Then a profile is a
pure Nash equilibrium (no firm raises its profit by changing only its own quantity; stated with
costs equal to negative profits) exactly when every
`q i = (a - (n + 1) * c i + ∑ j, c j) / ((n + 1) * b)`. So this profile is the unique pure Nash
equilibrium.

Source: M. J. Todd, *Computation, Multiplicity, and Comparative Statics of Cournot Equilibria in
Integers*, Math. Oper. Res. 41 (2016), Cornell author version of 22 September 2014, §2:
Proposition 1 (p. 3) shows that clipping the price at zero does not change the equilibria, and
Theorem 1(a) with the fixed-point computation (pp. 4–5) characterizes the real equilibria; with
zero quadratic costs and all firms active this gives the displayed quantities. -/
public theorem_wanted isPureNash_iff_allActiveQuantities (n : ℕ) (hn : 1 ≤ n) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (c : Fin n → ℝ) (hc : ∀ i, 0 < c i ∧ c i < a)
    (hactive : ∀ i, 0 < a - (n + 1) * c i + ∑ j, c j)
    (q : ∀ _ : Fin n, ↥(Set.Ici (0 : ℝ))) :
    IsPureNash (S := fun _ : Fin n => ↥(Set.Ici (0 : ℝ)))
        (fun i x => -((x i : ℝ) * (max (a - b * ∑ j, (x j : ℝ)) 0 - c i))) q ↔
      ∀ i, (q i : ℝ) = (a - (n + 1) * c i + ∑ j, c j) / ((n + 1) * b)

end WantedExt.Economics.LinearCournotOligopolyWanted
