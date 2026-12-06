/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.LemkeHowson

namespace MathlibExt.GameTheory.LemkeHowsonWanted

@[expose] public section

/-- **Best response polytopes of a bimatrix game.** For real payoff matrices `A` and `B`
on finite row and column strategy sets `M` and `N`, the row polytope is
`P = {x ≥ 0 | Bᵀ x ≤ 1}` and the column polytope is `Q = {y ≥ 0 | A y ≤ 1}`.
The common label set is `M ⊕ N`: at a row point, row labels mark zero coordinates
and column labels mark tight payoff constraints; at a column point, row labels mark
tight payoff constraints and column labels mark zero coordinates. A pair is completely
labelled exactly when both points are feasible and their labels cover `M ⊕ N`.

Source: Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic
and Extensive Form", *Algorithmic Game Theory*, Cambridge University Press, 2007,
Section 3.3. -/
public theorem_wanted bestResponsePolytopes_spec {M N : Type*} [Fintype M] [Fintype N]
    (A B : M → N → ℝ) (x : M → ℝ) (y : N → ℝ) :
    (x ∈ bestResponsePolytope B ↔
      (∀ i, 0 ≤ x i) ∧ ∀ j, ∑ i, x i * B i j ≤ 1) ∧
    (y ∈ bestResponsePolytope (Function.swap A) ↔
      (∀ i, ∑ j, A i j * y j ≤ 1) ∧ ∀ j, 0 ≤ y j) ∧
    (∀ i : M, Sum.inl i ∈ tightLabels B x ↔ x i = 0) ∧
    (∀ j : N, Sum.inr j ∈ tightLabels B x ↔ ∑ i, x i * B i j = 1) ∧
    (∀ i : M, Sum.inl i ∈ columnTightLabels A y ↔ ∑ j, A i j * y j = 1) ∧
    (∀ j : N, Sum.inr j ∈ columnTightLabels A y ↔ y j = 0) ∧
    (IsCompletelyLabelled A B x y ↔
      x ∈ bestResponsePolytope B ∧ y ∈ bestResponsePolytope (Function.swap A) ∧
        ∀ l : M ⊕ N, l ∈ tightLabels B x ∨ l ∈ columnTightLabels A y)

end

end MathlibExt.GameTheory.LemkeHowsonWanted
