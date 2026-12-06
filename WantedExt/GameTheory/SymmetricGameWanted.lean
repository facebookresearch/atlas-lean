/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SymmetricGame

@[expose] public section

open Convexity
open MathlibExt.GameTheory
open MathlibExt.GameTheory.LemkeHowsonWanted

namespace MathlibExt.GameTheory.SymmetricGameWanted

/-- Defining characterizations of player symmetry and symmetric equilibrium for finite games
with a common action set. Player symmetry uses profile precomposition by the permutation;
mixed-profile symmetry requires every player to use the same distribution. A symmetric bimatrix
game has its second payoff matrix equal to the transpose of the first, and its symmetric Nash
equilibria are precisely the Nash pairs on the diagonal. The nonempty strategy sets are
provided by `StrategicGame.strategy_nonempty`; payoffs follow the repository's maximization
convention. These characterizations reuse the existing definitions.

Sources: J. Nash, "Non-Cooperative Games", Annals of Mathematics 54 (1951), 286–295,
"Symmetries of Games", pp. 288–289; C. H. Papadimitriou, "The Complexity of Finding Nash
Equilibria", Algorithmic Game Theory, Cambridge University Press (2007), Example 2.2
and §2.3.1. -/
theorem_wanted symmetry_characterizations
    (ι X : Type*) [Fintype ι] [DecidableEq ι] [Fintype X]
    (G : StrategicGame ι fun _ ↦ X) (σ : ι → StdSimplex ℝ X)
    (A B : X → X → ℝ) (x : StdSimplex ℝ X) :
    (G.IsPlayerSymmetric ↔
      ∀ (π : Equiv.Perm ι) (s : ι → X) (i : ι), G.payoff i (s ∘ π) = G.payoff (π i) s) ∧
    (StrategicGame.IsSymmetricMixedProfile σ ↔ ∀ i j, σ i = σ j) ∧
    (IsSymmetricBimatrixGame A B ↔ B = fun i j ↦ A j i) ∧
    (IsSymmetricBimatrixGame A B →
      (IsSymmetricBimatrixNash A x ↔ IsBimatrixNash A B x x))

end MathlibExt.GameTheory.SymmetricGameWanted
