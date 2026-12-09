/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.PCP.TwoProverGame
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Entangled strategies and the entangled value of a two-prover game

A finite-dimensional entangled (tensor) strategy for a two-prover one-round game
consists of finite-dimensional Hilbert spaces for Alice and Bob, a shared unit vector,
and a POVM for each question on each side. Answers follow the Born rule, and the
entangled value is the supremum of the winning probability over all such strategies.
Deterministic strategies are the one-dimensional case, so the classical value is
bounded by the entangled value.

## References

* R. Cleve, P. Høyer, B. Toner and J. Watrous, "Consequences and Limits of Nonlocal
  Strategies", IEEE Conference on Computational Complexity, 2004.
* Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, "MIP* = RE",
  arXiv:2001.04383, 2020.
-/

@[expose] public section

set_option autoImplicit false

namespace TheoryOfComputation.EntangledValueWanted

open scoped BigOperators ComplexOrder Kronecker Matrix

/-- **Finite-dimensional entangled (tensor) strategy.** For question types `X`, `Y` and
answer types `A`, `B`: finite-dimensional Hilbert spaces `H_A = ℂ^(dimA+1)` and
`H_B = ℂ^(dimB+1)` (positive dimensions by construction); a unit vector `state` on
`H_A ⊗ H_B`; for every question `x` a POVM `alice x`, and for every question `y` a POVM
`bob y`, as positive semidefinite effects summing to the identity. -/
structure EntangledStrategy (X Y A B : Type*) [Fintype A] [Fintype B] where
  /-- Dimension of Alice's space minus one, so her space is `(dimA + 1)`-dimensional. -/
  dimA : ℕ
  /-- Dimension of Bob's space minus one, so his space is `(dimB + 1)`-dimensional. -/
  dimB : ℕ
  /-- The shared state: amplitudes of a vector in `H_A ⊗ H_B`. -/
  state : Fin (dimA + 1) × Fin (dimB + 1) → ℂ
  /-- The shared state is a unit vector. -/
  state_unit : ∑ i, Complex.normSq (state i) = 1
  /-- Alice's POVM for each question: `alice x a` is the effect `P^x_a`. -/
  alice : X → A → Matrix (Fin (dimA + 1)) (Fin (dimA + 1)) ℂ
  /-- Bob's POVM for each question: `bob y b` is the effect `Q^y_b`. -/
  bob : Y → B → Matrix (Fin (dimB + 1)) (Fin (dimB + 1)) ℂ
  /-- Alice's effects are positive semidefinite. -/
  alice_pos : ∀ x a, (alice x a).PosSemidef
  /-- Bob's effects are positive semidefinite. -/
  bob_pos : ∀ y b, (bob y b).PosSemidef
  /-- Alice's effects for each question sum to the identity. -/
  alice_total : ∀ x, ∑ a, alice x a = 1
  /-- Bob's effects for each question sum to the identity. -/
  bob_total : ∀ y, ∑ b, bob y b = 1

/-- **Born-rule correlation.** The probability `p(a, b | x, y)` of answers `a, b` on
questions `x, y`: the real part of `⟪ψ, (P^x_a ⊗ Q^y_b) ψ⟫`. -/
noncomputable def EntangledStrategy.born {X Y A B : Type*} [Fintype A] [Fintype B]
    (S : EntangledStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (star S.state ⬝ᵥ (((S.alice x a) ⊗ₖ (S.bob y b)) *ᵥ S.state)).re

/-- **Entangled winning probability.** For a game `G` and an entangled strategy `S`, the
score `∑_{x,y} μ(x,y) ∑_{a,b} V(x,y,a,b) p(a,b|x,y)`. -/
noncomputable def entangledWinProb {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : Cslib.Complexity.PCP.TwoProverGame X Y A B)
    (S : EntangledStrategy X Y A B) : ℝ :=
  ∑ z : X × Y, (G.questionLaw z).toReal *
    ∑ w : A × B, if G.accept z.1 z.2 w.1 w.2 then S.born z.1 z.2 w.1 w.2 else 0

/-- **Entangled value.** The entangled value `val*(G)` of a two-prover one-round game `G`
is the supremum of the winning probability over all finite-dimensional entangled
strategies, and it bounds the classical value `G.value` from above: deterministic
strategies are the one-dimensional case (`dimA = dimB = 0`). Finiteness is the game's
finiteness, in `Fintype` form for the sums; nonempty answer types are the source's
at-least-two answers, as for the classical value.

Sources: R. Cleve, P. Høyer, B. Toner and J. Watrous, "Consequences and Limits of
Nonlocal Strategies", IEEE Conference on Computational Complexity, 2004; Z. Ji,
A. Natarajan, T. Vidick, J. Wright and H. Yuen, "MIP* = RE", arXiv:2001.04383, 2020. -/
def_wanted entangledValue {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] [Nonempty A] [Nonempty B]
    (G : Cslib.Complexity.PCP.TwoProverGame X Y A B) :
    { v : ℝ // v = sSup (Set.range (fun S : EntangledStrategy X Y A B =>
      entangledWinProb G S)) ∧ G.value ≤ v }

end TheoryOfComputation.EntangledValueWanted
