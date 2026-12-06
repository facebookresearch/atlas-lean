/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.Sigma

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Cslib.Crypto.Framework

/-- Run a Sigma protocol on the mapped statement and witness, for the source relation. -/
def reduceLanguage {X W X' W' K Cm Ch Z : Type*}
    (P : SigmaProtocol X' W' K Cm Ch Z) (Rel : X → W → Prop)
    (f : W → X → W') (g : X → X') : SigmaProtocol X W K Cm Ch Z where
  Rel := Rel
  commit x w k := P.commit (g x) (f w x) k
  respond x w k e := P.respond (g x) (f w x) k e
  verify x a e z := P.verify (g x) a e z

/-- Language soundness against every prover with finite, nonempty uniform coins, with no
computational restriction, when the verifier samples its challenge uniformly. -/
def StatisticallySound {X W K Cm Ch Z : Type*} [Fintype Ch] [Nonempty Ch]
    (P : SigmaProtocol X W K Cm Ch Z) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [Nonempty R], ∀ x, (∀ w, ¬ P.Rel x w) →
    ∀ (a : R → Cm) (z : R → Ch → Z), winProb (P.cheatGame x a z) ≤ ε

/-- **Language reductions transfer the security properties of Sigma protocols.**
The derived protocol `reduceLanguage P Rel f g` runs `P` on `g x` with witness `f w x`.
Condition (i), preservation of related statement–witness pairs, transfers completeness and
perfect special honest-verifier zero knowledge, using the simulator on the mapped statement.
Condition (ii), reflection of membership in the language, transfers any statistical soundness
error bound `ε`. A special-sound target protocol has soundness error at most `1 / |Ch|`, and
under (ii) the derived protocol inherits that bound.

Coins and challenges are uniform over finite nonempty types, as in `challengeTranscript` and
`cheatGame`; the soundness clauses quantify over every finite nonempty prover coin type and
arbitrary commitment and response functions, without a computational bound. These sampling
assumptions make the challenge cardinality positive. Relations here take statements first;
the witness map takes the witness followed by the statement.

Source: Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
Version 0.6 (2023), the treatment of Sigma protocols and language reductions. -/
theorem_wanted reduceLanguage_security {X W X' W' K Cm Ch Z : Type*}
    [Fintype K] [Nonempty K] [Fintype Ch] [Nonempty Ch]
    (P : SigmaProtocol X' W' K Cm Ch Z) (Rel : X → W → Prop)
    (f : W → X → W') (g : X → X') :
    let Q := reduceLanguage P Rel f g
    ((∀ x w, Rel x w → P.Rel (g x) (f w x)) →
      (P.Complete → Q.Complete) ∧
      (∀ sim : X' → Ch → PMF (Cm × Z),
        P.SpecialHVZK sim → Q.SpecialHVZK (fun x e => sim (g x) e))) ∧
    ((∀ x, (∃ w', P.Rel (g x) w') → ∃ w, Rel x w) →
      ∀ ε : ℝ, P.StatisticallySound ε → Q.StatisticallySound ε) ∧
    (∀ ext : X' → Cm → Ch → Z → Ch → Z → W', P.SpecialSound ext →
      P.StatisticallySound (1 / (Fintype.card Ch : ℝ)) ∧
      ((∀ x, (∃ w', P.Rel (g x) w') → ∃ w, Rel x w) →
        Q.StatisticallySound (1 / (Fintype.card Ch : ℝ))))

end Cslib.Crypto.Identification.SigmaProtocol
