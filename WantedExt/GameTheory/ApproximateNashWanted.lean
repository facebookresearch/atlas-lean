/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.ApproximateNash

@[expose] public section

namespace MathlibExt.GameTheory.ApproximateNashWanted

open Convexity
open MixedNashExistence (expectedPayoff pureExpectedPayoff IsMixedNash)
open LemkeHowsonWanted (bilinPayoff IsBimatrixNash)

/-- **Additive approximate Nash equilibrium.** In a finite real-cost game, an independent
mixed profile is an additive `ε`-approximate Nash equilibrium exactly when `0 ≤ ε` and
no unilateral pure deviation decreases any player's expected cost by more than `ε`.
For a finite bimatrix game with maximized real payoffs, the analogous condition bounds
each player's pure-deviation payoff minus `ε` by its current expected payoff. At zero
tolerance these conditions are exact mixed Nash equilibrium, with costs negated to
match the payoff-maximizing convention of `IsMixedNash`.

Finiteness is expressed by the `Fintype` instances. The given simplex-valued strategies
already imply nonempty action sets; costs and payoffs need no normalization or bounds.

Sources: Christos H. Papadimitriou, "The Complexity of Finding Nash Equilibria",
*Algorithmic Game Theory*, Cambridge University Press (2007), Section 2.6.6;
Michael Kearns, "Graphical Games", same volume, Section 7.2. -/
theorem_wanted additiveApproxNash_characterization
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (ε : ℝ) (c : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (S i))
    {M N : Type*} [Fintype M] [Fintype N]
    (A B : M → N → ℝ) (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) :
    (IsAdditiveApproxNashCost ε c σ ↔
      0 ≤ ε ∧ ∀ i (a : S i), expectedPayoff c σ i ≤ pureExpectedPayoff c σ i a + ε) ∧
    (IsAdditiveApproxBimatrixNash ε A B x y ↔
      0 ≤ ε ∧
        (∀ i : M, bilinPayoff A (StdSimplex.single i) y - ε ≤ bilinPayoff A x y) ∧
        ∀ j : N, bilinPayoff B x (StdSimplex.single j) - ε ≤ bilinPayoff B x y) ∧
    (IsAdditiveApproxNashCost 0 c σ ↔ IsMixedNash (fun i s => -c i s) σ) ∧
    (IsAdditiveApproxBimatrixNash 0 A B x y ↔ IsBimatrixNash A B x y)

end MathlibExt.GameTheory.ApproximateNashWanted
