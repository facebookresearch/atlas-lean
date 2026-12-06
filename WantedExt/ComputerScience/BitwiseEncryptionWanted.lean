/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.BitwiseEncryption

@[expose] public section

namespace Cslib.Crypto.PublicKey

open Cslib.Crypto.Framework

/-- A terminating subroutine in a fixed atomic state-transition model.
Inputs are loaded by `start`; `none` signals halting. Its cost is the number of
transitions until the first halted state, rather than a supplied runtime label. -/
structure BitwiseSubroutine (I O : Type*) where
  State : Type
  start : I → State
  step : State → Option State
  output : State → O
  terminates : ∀ x, ∃ t : ℕ,
    step ((fun s => (step s).getD s)^[t] (start x)) = none

/-- First halting time of a subroutine on an input. -/
noncomputable def BitwiseSubroutine.time {I O : Type*} (P : BitwiseSubroutine I O)
    (x : I) : ℕ := by
  classical
  exact Nat.find (P.terminates x)

/-- Output obtained by executing a subroutine to its first halted state. -/
noncomputable def BitwiseSubroutine.run {I O : Type*} (P : BitwiseSubroutine I O)
    (x : I) : O :=
  P.output ((fun s => (P.step s).getD s)^[P.time x] (P.start x))

/-- Execute the black-box splice with the first-stage output cached. The second
component counts only transitions of `choose`, `guess` and `encrypt`. By convention,
sampling the coordinate and coins, splicing ciphertexts, coordinate bookkeeping,
subroutine input loading, output reading and dispatch are not separately charged.
For a nonempty word and a sampled coordinate, there are exactly `ℓ - 1` encryption
calls; for an empty word there are none. -/
noncomputable def bitwiseReductionRun {PK C R Rnd : Type*} {ℓ : ℕ}
    (choose : BitwiseSubroutine (PK × R) ((Fin ℓ → Bool) × (Fin ℓ → Bool)))
    (guess : BitwiseSubroutine (PK × (Fin ℓ → C) × R) Bool)
    (encrypt : BitwiseSubroutine (PK × Bool × Rnd) C)
    (b : Bool) (pk : PK) (r : R) (j : ℕ) (rs : Fin ℓ → Rnd) (c : C) : Bool × ℕ :=
  let x := pick (choose.run (pk, r)) b
  let cs := fun i : Fin ℓ => if (i : ℕ) = j then c else
    encrypt.run (pk, Bitwise.hybridWord x j i, rs i)
  let g := (pk, cs, r)
  (guess.run g, choose.time (pk, r) + guess.time g +
    ∑ i : Fin ℓ, if (i : ℕ) = j then 0 else
      encrypt.time (pk, Bitwise.hybridWord x j i, rs i))

/-- **Bit-by-bit encryption of words is IND-CPA secure.** Encrypt each bit
independently under the same public key. Every adversary choosing two words after
seeing that key has a challenge-splicing bit adversary `B` with
`Adv(A) ≤ 2ℓ · Adv(B)` and execution time at most `tA + ℓ * tEnc`.
The reduction samples a uniform coordinate and uses the hybrids replacing successive
prefixes by zeros. Both advantages use `|Pr[win] - 1/2|`.

Execution cost counts only black-box subroutine transitions in
`BitwiseSubroutine` and `bitwiseReductionRun`, with the chosen words cached.
The subroutines must implement the given adversary and encryption functions.
Sampling the coordinate and coins, splicing ciphertexts, coordinate bookkeeping,
subroutine input loading, output reading and dispatch are free by convention.
The reduction makes at most `ℓ n - 1` encryption calls for nonempty words and none
for empty words, so the bound `tA + ℓ n * tEnc` needs no bookkeeping hypothesis.

The security transfer requires polynomially bounded word lengths and admissibility
of both reductions of every admissible word-adversary family. `AdmA` and `AdmB`
specify the intended efficient implementations; `PubCPASecure` itself does not
supply a probabilistic polynomial-time machine model. Nonempty coin types and a
key- and message-independent explicit-coin representation are assumed.

Source: C. Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", STOC 2009,
pp. 169–178; D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography",
version 0.6, 2023, Section 11.3.2, Theorem 11.1 and its proof. -/
theorem_wanted pubCPASecure_bitwiseScheme_with_time
    {PK SK C R Rnd : ℕ → Type*} [∀ n, Nonempty (R n)] [∀ n, Nonempty (Rnd n)]
    (E : (n : ℕ) → PKEScheme Bool (PK n) (SK n) (C n)) (ℓ : ℕ → ℕ)
    (encR : (n : ℕ) → PK n → Bool → Rnd n → C n) (ρ : (n : ℕ) → PMF (Rnd n))
    (hE : ∀ n pk m, (E n).enc pk m = (ρ n).map (encR n pk m))
    (AdmA : ((n : ℕ) →
      PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n)) → Prop)
    (AdmB : ((n : ℕ) →
      PubCPAAdversary Bool (PK n) (C n) (R n × ℕ × (Fin (ℓ n) → Rnd n))) → Prop)
    (hLength : ∃ d N : ℕ, ∀ n, N ≤ n → ℓ n ≤ n ^ d)
    (hAdmissible : ∀ A, AdmA A → ∀ b : Bool,
      AdmB (fun n => bitwiseReduction (encR n) (ρ n) (A n) b))
    (hsecure : PubCPASecure E (fun n => R n × ℕ × (Fin (ℓ n) → Rnd n)) AdmB) :
    PubCPASecure (fun n => bitwiseScheme (E n) (ℓ n)) R AdmA ∧
    ∀ (n : ℕ)
      (A : PubCPAAdversary (Fin (ℓ n) → Bool) (PK n) (Fin (ℓ n) → C n) (R n))
      (choose : BitwiseSubroutine (PK n × R n)
        ((Fin (ℓ n) → Bool) × (Fin (ℓ n) → Bool)))
      (guess : BitwiseSubroutine (PK n × (Fin (ℓ n) → C n) × R n) Bool)
      (encrypt : BitwiseSubroutine (PK n × Bool × Rnd n) (C n))
      (tA tEnc : ℕ)
      (hChoose : ∀ pk r, choose.run (pk, r) = A.choose pk r)
      (hGuess : ∀ pk cs r, guess.run (pk, cs, r) = A.guess pk cs r)
      (hEncrypt : ∀ pk m rs, encrypt.run (pk, m, rs) = encR n pk m rs)
      (hA : ∀ pk r cs, choose.time (pk, r) + guess.time (pk, cs, r) ≤ tA)
      (hEnc : ∀ pk m rs, encrypt.time (pk, m, rs) ≤ tEnc),
      ∃ b : Bool,
        let B := bitwiseReduction (encR n) (ρ n) A b
        pubCpaAdvantage (bitwiseScheme (E n) (ℓ n)) A ≤
          2 * ℓ n * pubCpaAdvantage (E n) B ∧
        ∀ pk r j rs c, j ∈ (Bitwise.coordinate (ℓ n)).support →
          (bitwiseReductionRun choose guess encrypt b pk r j rs c).1 =
            B.guess pk c (r, j, rs) ∧
          (bitwiseReductionRun choose guess encrypt b pk r j rs c).2 ≤
            tA + ℓ n * tEnc

end Cslib.Crypto.PublicKey

end
