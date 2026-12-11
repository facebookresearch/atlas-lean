/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FiniteComputableGame
public import Mathlib.Computability.PartrecCode

namespace MathlibExt.GameTheory

open Encodable Nat.Partrec

/-- No algorithm decides whether player I has a winning strategy in a finite game of perfect
information with alternating natural-number moves, given its positive move count and a program
computing its total Boolean winning function. No partial program `d`, given the encoding of every
such description `(G.moves, c)`, halts with the encoding of a Boolean that is `true` exactly when
`FirstWins` holds; nothing is required of `d` on other inputs, where it may diverge. The program
`c` takes the standard encoding of the finite move vector and returns the encoding of the winning
Boolean (`true` for player I). There is no requirement to decide whether a program computes a
total winning function.

Source: B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
Cambridge University Press, 2014, pp. 211–241, arXiv:1204.0299v2, Theorem 14.1 and §14.1.
The source's reduction already uses one-move games. -/
public theorem_wanted no_partial_decider_firstWins :
    ¬ ∃ d : Code, ∀ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ, c.eval (encode x) = Part.some (encode (G.winner x))) →
      ∃ b : Bool, d.eval (encode (G.moves, c)) = Part.some (encode b) ∧ (b = true ↔ G.FirstWins)

end MathlibExt.GameTheory
