/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.SemanticSecurity
public import CSLibExt.Probability.PMF
public import MathlibExt.QuantumInformation.Finite.NoCloning
public import QuantumInfo.Measurements.POVM
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

/-!
# Unclonable encryption: security definitions

The classical public-key predicate
`Cslib.Crypto.PublicKey.SemanticSecurity.IndSecure` and the exact obstruction
`MathlibExt.QuantumInformation.Finite.NoCloning.no_cloning_linear` are prerequisites for the
subject; neither is a quantitative security assertion for a quantum secret-key scheme.
-/

@[expose] public section

namespace Cslib.Crypto.UnclonableEncryption

open scoped BigOperators
open Cslib.Crypto.Framework Cslib.Probability.PMF

/-- Joint Born probability of local outcomes on a possibly entangled split ciphertext. -/
noncomputable def jointWinProb {d b c : ℕ} {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (split : CPTPMap (Fin (d + 1)) (Fin (b + 1) × Fin (c + 1)))
    (left : POVM X (Fin (b + 1))) (right : POVM Y (Fin (c + 1)))
    (ρ : MState (Fin (d + 1))) (x : X) (y : Y) : ℝ :=
  ((CPTPMap.prod left.measureDiscard right.measureDiscard) (split ρ)).m (x, y) (x, y) |>.re

/-- Sample the key from `gen` and an independent uniform `ℓ`-bit message; both recover it. -/
noncomputable def searchWinProb {κ ℓ d b c : ℕ} (gen : PMF (Fin (κ + 1)))
    (enc : Fin (κ + 1) → (Fin ℓ → Bool) → MState (Fin (d + 1)))
    (split : CPTPMap (Fin (d + 1)) (Fin (b + 1) × Fin (c + 1)))
    (left : Fin (κ + 1) → POVM (Fin ℓ → Bool) (Fin (b + 1)))
    (right : Fin (κ + 1) → POVM (Fin ℓ → Bool) (Fin (c + 1))) : ℝ :=
  ∑ k, (gen k).toReal * ∑ m, (uniformOfFintype (Fin ℓ → Bool) m).toReal *
    jointWinProb split (left k) (right k) (enc k m) m m

/-- Sample a key and an independent fair challenge bit; both parties guess that same bit. -/
noncomputable def indistinguishabilityWinProb {κ ℓ d b c : ℕ}
    (gen : PMF (Fin (κ + 1)))
    (enc : Fin (κ + 1) → (Fin ℓ → Bool) → MState (Fin (d + 1)))
    (m₀ m₁ : Fin ℓ → Bool)
    (split : CPTPMap (Fin (d + 1)) (Fin (b + 1) × Fin (c + 1)))
    (left : Fin (κ + 1) → POVM Bool (Fin (b + 1)))
    (right : Fin (κ + 1) → POVM Bool (Fin (c + 1))) : ℝ :=
  ∑ k, (gen k).toReal * ∑ bit, (fairCoin bit).toReal *
    jointWinProb split (left k) (right k) (enc k (pick (m₀, m₁) bit)) bit bit

/-- **Unclonable encryption, search and indistinguishability security.** For an encryption
family indexed by the security parameter `n`, `gen n` samples a classical key and `enc n`
prepares a normalized quantum ciphertext for a classical `ℓ n`-bit message. The wanted pair
`notions` specifies the two security predicates: `notions.1` is search security and `notions.2`
is indistinguishability security. It does not assert that this encryption family is secure.

For every family of splitting channels and local measurements, search security bounds joint recovery
of an independently uniform message by `2 ^ (-ℓ n) + ε n`. For indistinguishability security, fix
two equal-length messages before sampling a fair bit `b` independently of the key. Encrypt the first
message if `b` is false and the second if it is true. Split that ciphertext, then reveal the key to
both parties. The probability that both output `b` is at most `1/2 + ε n`. In each notion `ε` is
nonnegative and has superpolynomial decay in the security parameter, and it may depend on the
attack.

The splitter receives neither the key nor the plaintext or challenge bit as an additional input.
Only the subsequent local measurements depend on the revealed key. Local ancillas and shared
randomness may be included in the splitter's output. All finite-dimensional channels and POVMs are
quantified over, without a computational restriction, as in the page's all-channel formulation.
Positive finite register dimensions are represented by `Fin (d + 1)`; message length and register
sizes may depend on `n`. Key generation need not be uniform. These are predicates on the encryption
interface; decryption correctness is a separate scheme condition.

Source: Anne Broadbent and Sébastien Lord, "Uncloneable Quantum Encryption via Oracles", TQC 2020,
LIPIcs 158, Article 4, https://doi.org/10.4230/LIPIcs.TQC.2020.4; ATLAS roadmap, "Unclonable
encryption". The fixed-message-pair formulation with unrestricted finite channels and measurements
is an adaptation, not the exact Broadbent–Lord experiment. -/
public def_wanted unclonableSecurity (κ ℓ d : ℕ → ℕ)
    (gen : (n : ℕ) → PMF (Fin (κ n + 1)))
    (enc : (n : ℕ) → Fin (κ n + 1) → (Fin (ℓ n) → Bool) → MState (Fin (d n + 1))) :
    { notions : Prop × Prop //
      (notions.1 ↔
        ∀ (b c : ℕ → ℕ)
          (split : (n : ℕ) → CPTPMap (Fin (d n + 1))
            (Fin (b n + 1) × Fin (c n + 1)))
          (left : (n : ℕ) → Fin (κ n + 1) → POVM (Fin (ℓ n) → Bool) (Fin (b n + 1)))
          (right : (n : ℕ) → Fin (κ n + 1) → POVM (Fin (ℓ n) → Bool) (Fin (c n + 1))),
          ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧
            Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ)) ε ∧
            ∀ n, searchWinProb (gen n) (enc n) (split n) (left n) (right n) ≤
              1 / (2 : ℝ) ^ ℓ n + ε n) ∧
      (notions.2 ↔
        ∀ (m₀ m₁ : (n : ℕ) → Fin (ℓ n) → Bool) (b c : ℕ → ℕ)
          (split : (n : ℕ) → CPTPMap (Fin (d n + 1))
            (Fin (b n + 1) × Fin (c n + 1)))
          (left : (n : ℕ) → Fin (κ n + 1) → POVM Bool (Fin (b n + 1)))
          (right : (n : ℕ) → Fin (κ n + 1) → POVM Bool (Fin (c n + 1))),
          ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧
            Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ)) ε ∧
            ∀ n, indistinguishabilityWinProb (gen n) (enc n) (m₀ n) (m₁ n)
              (split n) (left n) (right n) ≤ 1 / 2 + ε n) }

end Cslib.Crypto.UnclonableEncryption
