/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.Sigma
public import CSLibExt.Crypto.Identification.SigmaLanguageReduction.Basic

/-!
# Security of Sigma protocols under language reductions

`StatisticallySound` bounds acceptance on statements with no witness. `reduceLanguage_security`
transfers completeness and perfect special HVZK under preservation of related pairs, transfers
statistical soundness under reflection of witness existence, and obtains the `1 / |Ch|` bound
from source special soundness.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6 (2023), the treatment of Sigma protocols and language reductions.
-/

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Cslib.Crypto.Framework

/-- Statistical soundness with error $\varepsilon$: for every statement with no witness and every
prover with finite, nonempty uniform coins and arbitrary commitment and response functions, the
probability of acceptance against an independent uniform challenge is at most $\varepsilon$. There
is no computational restriction on the prover. -/
def StatisticallySound {X W K Cm Ch Z : Type*} [Fintype Ch] [Nonempty Ch]
    (P : SigmaProtocol X W K Cm Ch Z) (ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [Nonempty R], ∀ x, (∀ w, ¬ P.Rel x w) →
    ∀ (a : R → Cm) (z : R → Ch → Z), winProb (P.cheatGame x a z) ≤ ε

/-- **Language reductions transfer the security properties of Sigma protocols.**
The derived protocol `P.derive Rel g (fun x w => f w x)` runs `P` on `g x` with witness `f w x`.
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
public theorem reduceLanguage_security {X W X' W' K Cm Ch Z : Type*}
    [Fintype K] [Nonempty K] [Fintype Ch] [Nonempty Ch]
    (P : SigmaProtocol X' W' K Cm Ch Z) (Rel : X → W → Prop)
    (f : W → X → W') (g : X → X') :
    let Q := P.derive Rel g (fun x w => f w x)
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
    := by
  dsimp only
  have transfer (reflect : ∀ x, (∃ w', P.Rel (g x) w') → ∃ w, Rel x w)
      (ε : ℝ) (hP : P.StatisticallySound ε) :
      (P.derive Rel g (fun x w => f w x)).StatisticallySound ε := by
    intro R _ _ x hx a z
    have hx' : ∀ w', ¬ P.Rel (g x) w' := by
      intro w' hw'
      obtain ⟨w, hw⟩ := reflect x ⟨w', hw'⟩
      exact hx w ((P.derive_rel_iff Rel g (fun x w => f w x) x w).2 hw)
    simpa only [cheatGame, derive_verify] using hP R (g x) hx' a z
  refine ⟨?_, transfer, ?_⟩
  · intro preserve
    exact ⟨P.derive_complete Rel g (fun x w => f w x) preserve,
      fun sim hsim => P.derive_specialHVZK Rel g (fun x w => f w x) preserve hsim⟩
  · intro ext hP
    have sound : P.StatisticallySound (1 / (Fintype.card Ch : ℝ)) := by
      intro R _ _ x hx a z
      exact P.winProb_cheatGame_le hP hx a z
    exact ⟨sound, fun reflect => transfer reflect _ sound⟩

end Cslib.Crypto.Identification.SigmaProtocol
