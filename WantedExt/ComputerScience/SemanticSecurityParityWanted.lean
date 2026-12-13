/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games
public import Mathlib.Algebra.Ring.BooleanRing

/-!
# Semantic security implies security against parity prediction
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricKey.SemanticSecurityParity

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators

/-- For an integer $L \ge 1$ and a bit $b$, the uniform distribution on the messages
$m \in \{0,1\}^L$ with $\bigoplus_i m_i = b$. -/
noncomputable def uniformParity {L : ℕ} (hL : 1 ≤ L) (b : Bool) :
    PMF (Fin L → Bool) := by
  classical
  let i : Fin L := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩
  letI : Nonempty {m : Fin L → Bool // (∑ j, m j) = b} :=
    ⟨⟨fun j => if j = i then b else false, by
      change (∑ j : Fin L, if j = i then b else 0) = b
      simp⟩⟩
  exact (uniformOfFintype {m : Fin L → Bool // (∑ j, m j) = b}).map Subtype.val

/-- For a symmetric cipher on the message space $\{0,1\}^L$, a distribution of random coins and an
adversary $A$ that maps a ciphertext $c$ and coins $r$ to a bit $A(c, r)$, the parity experiment
samples a uniform message $m \in \{0,1\}^L$, a key $k$ from the key distribution, a ciphertext $c$
of $m$ under $\mathrm{Enc}_k$ and coins $r$, and outputs $1$ exactly when
$A(c, r) = \bigoplus_i m_i$. -/
noncomputable def parityExp {L : ℕ} {K C R : Type*}
    (S : SymmEncScheme (Fin L → Bool) K C) (coins : PMF R) (A : C → R → Bool) :
    PMF Bool :=
  (uniformOfFintype (Fin L → Bool)).bind fun m => S.gen.bind fun k =>
    (S.enc k m).bind fun c => coins.map fun r => decide (A c r = ∑ i, m i)

/-- For $L \ge 1$, a distribution of random coins and an adversary $A$ that maps a ciphertext $c$
and coins $r$ to a bit $A(c, r)$, this is the adversary for the one-time semantic-security game that
samples a uniform message $m_0 \in \{0,1\}^L$ of parity $0$, an independent uniform message
$m_1 \in \{0,1\}^L$ of parity $1$ and coins $r$, submits $(m_0, m_1)$ as its challenge pair without
any encryption query, and outputs $A(c, r)$ on the challenge ciphertext $c$. -/
noncomputable def toSSAdversary {L : ℕ} (hL : 1 ≤ L) {C R : Type*}
    (coins : PMF R) (A : C → R → Bool) :
    CPAAdversary (Fin L → Bool) C ((Fin L → Bool) × (Fin L → Bool) × R) where
  coins := (uniformParity hL false).bind fun m₀ => (uniformParity hL true).bind fun m₁ =>
    coins.map fun r => (m₀, m₁, r)
  run ω := OracleComp.done ((ω.1, ω.2.1), fun c => OracleComp.done (A c ω.2.2))

/-- **Semantic security bounds parity prediction.** For a symmetric cipher on `L`-bit
messages with `1 ≤ L`, every predictor given only the ciphertext of a uniform message
succeeds with probability at most `1 / 2 + SSadv[B]`, where `B = toSSAdversary hL coins A`.
The scheme samples the secret key and keeps it hidden. The reduction plays the one-time
semantic-security attack game: it submits a uniform parity-zero message and a uniform
parity-one message, both of length `L`, and outputs the predictor's parity guess.

Here Boneh–Shoup's `SSadv[B]` is `|Pr[W₀] - Pr[W₁]|`, represented by `advantage` between
the two `cpaExp` worlds. The reduction makes zero oracle queries and calls `A` once.
Besides that call, it samples two parity-conditioned messages and the coins of `A`.
The framework has no running-time predicate.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (2023), §2.2.2, Attack Game 2.1 and Definition 2.2. -/
theorem_wanted winProb_parityExp_le_of_semanticSecurity {L : ℕ} (hL : 1 ≤ L)
    {K C R : Type*} (S : SymmEncScheme (Fin L → Bool) K C) (coins : PMF R)
    (A : C → R → Bool) :
    (toSSAdversary hL coins A).QueryBounded 0 ∧
      winProb (parityExp S coins A) ≤ 1 / 2 +
        advantage (cpaExp S (toSSAdversary hL coins A) false)
          (cpaExp S (toSSAdversary hL coins A) true)

end Cslib.Crypto.SymmetricKey.SemanticSecurityParity
