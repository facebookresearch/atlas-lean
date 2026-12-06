/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.LazySampling

/-!
# Stateful oracle handlers that are identical until bad
-/

@[expose] public section

namespace Cslib.Crypto.Framework.LazySampling

/-- **Stateful oracle handlers that are identical until bad.** Specify a predicate on a
bad-state set and two handlers: it holds exactly when all good-to-good transition masses
agree and both handlers assign zero mass to transitions from bad states to good states.
The handlers use the state-first convention of `runState` for `OracleComp`.
No agreement is required for transitions entering bad states or starting in bad states.
The state, query and answer types need not be finite. A sticky Boolean bad flag is an
example of a bad-state set.

Sources: M. Bellare and P. Rogaway, *The Security of Triple Encryption and a Framework for
Code-Based Game-Playing Proofs*, EUROCRYPT 2006, LNCS 4004; V. Shoup, *Sequences of Games:
A Tool for Taming Complexity in Security Proofs*, ePrint 2004/332; D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
def_wanted identicalUntilBad {σ X Y : Type*} :
    { R : Set σ → (σ → X → PMF (Y × σ)) → (σ → X → PMF (Y × σ)) → Prop //
      ∀ (Bad : Set σ) (H₁ H₂ : σ → X → PMF (Y × σ)),
        R Bad H₁ H₂ ↔
          (∀ s ∉ Bad, ∀ q a t, t ∉ Bad → H₁ s q (a, t) = H₂ s q (a, t)) ∧
            (∀ s ∈ Bad, ∀ q a t, t ∉ Bad →
              H₁ s q (a, t) = 0 ∧ H₂ s q (a, t) = 0) }

end Cslib.Crypto.Framework.LazySampling

end
