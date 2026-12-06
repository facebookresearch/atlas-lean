/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FiniteComputableGame
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.PartrecCode

namespace MathlibExt.GameTheory

open Encodable Nat.Partrec Cslib.Decidability

/-- No algorithm decides whether player I has a winning strategy in a finite game of perfect
information with alternating natural-number moves, given its positive move count and a program
computing its total Boolean winning function. Any predicate on move counts and programs that
agrees with `FirstWins` on such descriptions is undecidable by multi-stack Turing machines.
The program takes the standard encoding of the finite move vector and returns the encoding of
the winning Boolean (`true` for player I). Invalid descriptions may receive either answer;
there is no requirement to decide whether a program computes a total winning function.

Source: B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
Cambridge University Press, 2014, pp. 211–241, arXiv:1204.0299v2, Theorem 14.1 and §14.1.
The source's reduction already uses one-move games. -/
public theorem_wanted not_tm2Decidable_firstWins
    (p : ℕ × Code → Prop)
    (hcorrect : ∀ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ,
        c.eval (encode x) = Part.some (encode (G.winner x))) →
      (p (G.moves, c) ↔ G.FirstWins)) :
    ¬ TM2Decidable p

end MathlibExt.GameTheory
