/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace MathlibExt.GameTheory.ShapleyRandomOrderWanted

open Finset MathlibExt.GameTheory.ShapleyValue
open scoped BigOperators

/-- **Subset-weight and random-order formulas for the Shapley value agree.** For a finite
player type, a real-valued cost game `v` normalized by `v.charFun ∅ = 0`, and any player `i`,
`shapleyFormula v i` equals the average of `i`'s marginal cost over all `n!` orders, where
`n = Fintype.card Player`. An order is an enumeration `e : Fin n ≃ Player`; its predecessor
coalition `P` consists of the players `j` with `e.symm j < e.symm i`.

The existing subset formula indexes coalitions `T` containing `i`. Writing `T = S ∪ {i}`
gives the page's weight `|S|! (n - 1 - |S|)! / n!` and marginal cost
`v.charFun (S ∪ {i}) - v.charFun S` for each `S` excluding `i`.

Sources: Kamal Jain and Mohammad Mahdian, "Cost Sharing", §15.6.1, p. 403; Éva Tardos and
Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues", Example 1.14, p. 22,
in *Algorithmic Game Theory*, Cambridge University Press, 2007. -/
theorem_wanted shapleyFormula_eq_average_marginal {Player : Type*}
    [DecidableEq Player] [Fintype Player] (v : CoopGame Player) (i : Player) :
    shapleyFormula v i =
      (∑ e : Fin (Fintype.card Player) ≃ Player,
        let P := univ.filter fun j => e.symm j < e.symm i
        v.charFun ↑(insert i P) - v.charFun ↑P) / ((Fintype.card Player).factorial : ℝ)

end MathlibExt.GameTheory.ShapleyRandomOrderWanted
