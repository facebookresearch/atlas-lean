/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace Cslib.Crypto.Framework

open MetaMathlibExt MetaMathlibExt.ComplexityTheory

/-- Unary security parameter, public key, random tape, and decryption transcript.
An answer is encoded as `[false]` for failure and `true :: bits` for a message. -/
abbrev CCA1Input :=
  List Bool × List Bool × List Bool × List (List Bool × List Bool)

/-- At most `fuel` adaptive decryption queries, each of length at most `cap`.
The Boolean component of `next` requests a query when true and halts when false. -/
def cca1Rounds (length cap : ℕ) (next : CCA1Input → Bool × List Bool)
    (input : CCA1Input) : ℕ →
    OracleComp (List Bool) (Option (Fin length → Bool)) CCA1Input
  | 0 => .pure input
  | fuel + 1 =>
      let request := next input
      if request.1 ∧ request.2.length ≤ cap then
        .liftBind request.2 fun answer =>
          let bits := match answer with
            | none => [false]
            | some m => true :: List.ofFn m
          cca1Rounds length cap next
            (input.1, input.2.1, input.2.2.1,
              input.2.2.2 ++ [(request.2, bits)]) fuel
      else .pure input

/-- A uniform, two-stage adversary with a polynomial random tape and query budgets.
The challenge messages have the fixed length `length.eval n`; `getD` pads short outputs
with false and ignores bits past that length. Both stages retain the public key,
random tape, and complete transcript, and the second stage receives the challenge. -/
noncomputable def cca1Adversary (length budget : Polynomial ℕ)
    (nextPre : CCA1Input → Bool × List Bool)
    (choose : CCA1Input → List Bool × List Bool)
    (nextPost : List Bool × CCA1Input → Bool × List Bool)
    (guess : List Bool × CCA1Input → Bool) (n : ℕ) :
    PubCCAAdversary (Fin (length.eval n) → Bool) (List Bool) (List Bool)
      (Fin (budget.eval n) → Bool) where
  coins := Cslib.Probability.PMF.uniformOfFintype _
  run pk coins :=
    PFunctor.FreeM.bind
      (cca1Rounds (length.eval n) (budget.eval n) nextPre
        (List.replicate n true, pk, List.ofFn coins, []) (budget.eval n)) fun input =>
      let pair := choose input
      .pure ((fun i => pair.1.getD i.val false, fun i => pair.2.getD i.val false),
        fun challenge =>
          PFunctor.FreeM.bind
            (cca1Rounds (length.eval n) (budget.eval n)
              (fun state => nextPost (challenge, state)) input (budget.eval n))
            fun state => .pure (guess (challenge, state)))

/-- **Adaptive single-challenge chosen-ciphertext security of public-key encryption.**
The wanted predicate is specified by an equivalence: every uniform probabilistic
polynomial-time two-stage adversary has negligible guessing advantage in `pubCcaGame`.
The adversary sees the public key, may decrypt before the challenge, chooses one pair
of equal-length messages, receives an encryption of the message selected by a uniform
bit, may decrypt afterward except for the challenge ciphertext, and guesses the bit.
The numeral 1 counts challenges, not decryption queries.

This is the fixed-length instance of the definition: at parameter `n`, messages are
`Fin (length.eval n) → Bool`. Keys and ciphertexts are bitstrings; `hsize` records the
polynomial output-length bounds supplied by polynomial-time key generation and
encryption. Correctness and efficiency of the scheme itself are separate properties.

Efficiency is represented by uniform polynomial-time transcript-processing functions
(`IsPolyTime`), polynomially many uniform random bits, polynomial query lengths, and
polynomially many queries in each stage. Oracle answers have polynomial length because
messages do. The security parameter is unary. This is the standard transcript model
of a PPT oracle algorithm; it restricts local computation as well as query counts.
It does not substitute `PolyQueryBounded` or an arbitrary admissibility predicate for PPT.

Non-adaptive CCA restricts the second stage to no decryption queries. Batch CCA uses
several challenge pairs with a common bit and excludes every challenge ciphertext;
those are distinct experiments from the single-challenge definition specified here.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, chosen-ciphertext security of public-key encryption; J. Katz and Y. Lindell,
*Introduction to Modern Cryptography*, third edition, CRC Press, 2020, chosen-ciphertext
security of public-key encryption. -/
def_wanted pubCCA1Secure (length size : Polynomial ℕ)
    (Sch : (n : ℕ) → PKEScheme (Fin (length.eval n) → Bool)
      (List Bool) (List Bool) (List Bool))
    (hsize : ∀ n, ∀ kp ∈ (Sch n).gen.support,
      kp.1.length ≤ size.eval n ∧
        ∀ m, ∀ c ∈ ((Sch n).enc kp.1 m).support, c.length ≤ size.eval n) :
    { Secure : Prop // Secure ↔
      ∀ (budget : Polynomial ℕ)
        (nextPre : CCA1Input → Bool × List Bool)
        (choose : CCA1Input → List Bool × List Bool)
        (nextPost : List Bool × CCA1Input → Bool × List Bool)
        (guess : List Bool × CCA1Input → Bool),
        IsPolyTime nextPre → IsPolyTime choose →
        IsPolyTime nextPost → IsPolyTime guess →
        NegligibleAdv (fun n => pubCcaAdvantage (Sch n)
          (cca1Adversary length budget nextPre choose nextPost guess n)) }

end Cslib.Crypto.Framework

end
