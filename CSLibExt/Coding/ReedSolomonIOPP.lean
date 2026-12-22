/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Interactive oracle proofs of proximity for Reed–Solomon codes

A model of interactive oracle verifiers for proximity to a Reed–Solomon code: finite oracle
messages committed by a randomized prover, a well-founded verifier computation with private fair
coins, and the joint law of acceptance and of the distinct oracle locations read. The set
`interactiveOracleProofsOfProximity` collects the verifiers with perfect completeness, soundness
error at most `ε` on `δ`-far words and query complexity at most `q`.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon.IOPP

/-- A finite oracle message, committed as a whole before any of its locations can be read. -/
abbrev OracleMessage (A : Type*) := Σ m : ℕ, Fin m → A

/-- A randomized prover sees sent challenges and its own earlier oracle messages. -/
abbrev Prover (A C : Type*) :=
  List (C ⊕ OracleMessage A) → (m : ℕ) → PMF (Fin m → A)

/-- The immutable oracle messages currently available to the verifier. -/
abbrev OracleMemory (A : Type*) (lengths : List ℕ) :=
  (i : Fin lengths.length) → Fin (lengths.get i) → A

/-- An interactive oracle verifier. Its continuations see only answers to locations read;
receiving a message exposes its prescribed length, while its contents remain in oracle memory.
Private coin flips and query answers are absent from the prover's view. -/
inductive Verifier (F A C : Type*) (n : ℕ) : List ℕ → Type _ where
  | halt {lengths : List ℕ} (accept : Bool) : Verifier F A C n lengths
  | readInput {lengths : List ℕ} (i : Fin n)
      (next : F → Verifier F A C n lengths) : Verifier F A C n lengths
  | readOracle {lengths : List ℕ} (i : Fin lengths.length) (j : Fin (lengths.get i))
      (next : A → Verifier F A C n lengths) : Verifier F A C n lengths
  | send {lengths : List ℕ} (challenge : C)
      (next : Verifier F A C n lengths) : Verifier F A C n lengths
  | receive {lengths : List ℕ} (m : ℕ)
      (next : Verifier F A C n (m :: lengths)) : Verifier F A C n lengths
  | coin {lengths : List ℕ}
      (next : Bool → Verifier F A C n lengths) : Verifier F A C n lengths

/-- Input coordinates and prover coordinates tagged by their message's receive-order identity. -/
abbrev OracleLocation (n : ℕ) := Fin n ⊕ (ℕ × ℕ)

/-- The joint law of acceptance and the accumulated set of distinct oracle locations read.
Verifier coins are independent fair bits. Since memory stores newest messages first,
`lengths.length - 1 - i.val` is the stable receive-order identity of message `i`. -/
noncomputable def run {F A C : Type*} {n : ℕ} {lengths : List ℕ}
    (f : Fin n → F) (P : Prover A C) (v : Verifier F A C n lengths)
    (memory : OracleMemory A lengths) (view : List (C ⊕ OracleMessage A))
    (locations : Finset (OracleLocation n)) : PMF (Bool × Finset (OracleLocation n)) :=
  match v with
  | .halt b => PMF.pure (b, locations)
  | .readInput i next =>
      run f P (next (f i)) memory view (insert (.inl i) locations)
  | .readOracle i j next =>
      run f P (next (memory i j)) memory view
        (insert (.inr (lengths.length - 1 - i.val, j.val)) locations)
  | .send c next => run f P next memory (view ++ [.inl c]) locations
  | .receive m next =>
      (P view m).bind fun message =>
        run f P next (Fin.cons message memory) (view ++ [.inr ⟨m, message⟩]) locations
  | .coin next =>
      (PMF.ofFintype (fun _ : Bool => (2 : ENNReal)⁻¹)
        (by
          rw [Fintype.sum_bool, ← two_mul]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))).bind fun b =>
        run f P (next b) memory view locations

/-- Start an execution with no committed prover messages. -/
noncomputable def execution {F A C : Type*} {n : ℕ}
    (v : Verifier F A C n []) (f : Fin n → F) (P : Prover A C) :
    PMF (Bool × Finset (OracleLocation n)) :=
  run f P v (fun i => Fin.elim0 i) [] ∅

/-- Relative Hamming distance on a domain of size `n`: for `0 < n`, the number of coordinates
where the two words differ, divided by `n`. The IOPP definition requires `0 < n`. -/
noncomputable def relativeDistance {F : Type*} [DecidableEq F] {n : ℕ} (f g : Fin n → F) : ℝ :=
  (hammingDist f g : ℝ) / n

/-- Distance at least `δ` from every Reed–Solomon codeword. -/
noncomputable def IsFar {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (d : ℕ) (δ : ℝ) (f : Fin n → F) : Prop :=
  ∀ c : Fin n → F, c ∈ code α d → δ ≤ relativeDistance f c

/-- **Interactive oracle proofs of proximity for Reed–Solomon codes.** The desired set consists
exactly of interactive oracle verifiers with perfect completeness for `RS[F, L, d]`, soundness
error at most `ε` on every `δ`-far word against every randomized prover, and query complexity at
most `q`. Completeness allows an honest prover depending on the codeword; soundness quantifies
universally over cheating provers. Queries count distinct locations across the input and each
prover oracle: repeated reads count once, and coordinates in different messages count separately.

The finite nonempty evaluation domain `L` is enumerated injectively by `α : Fin n → F`.
The reused `code α d` has the strict polynomial degree bound `degree < d` with `d ≤ n`, and
its rate is `ρ = d / n ≤ 1`. The soundness error `ε` is nonnegative.
The nonempty-domain convention makes relative Hamming distance a normalized
fraction of coordinates. Oracle messages have finite prescribed lengths and alphabet `A`;
challenges lie in `C`.
The well-founded verifier computation models terminating interaction with private fair coins;
prover messages are committed before later challenges and queries, and local computation is
abstracted. No particular FRI or STIR query bound is asserted.
The hypotheses `_hα`, `_hn`, `_hd`, `_hρ` and `_hε` record these conventions of the sources
(an injective enumeration of a nonempty domain, `d ≤ n`, the rate `ρ = d / n` and `0 ≤ ε`);
the set itself is defined without them.

Sources: E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev, "Fast Reed-Solomon Interactive Oracle
Proofs of Proximity", ICALP 2018; E. Ben-Sasson, A. Chiesa, N. Spooner, "Interactive Oracle
Proofs", TCC 2016; G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, "STIR: Reed–Solomon Proximity Testing
with Fewer Queries", CRYPTO 2024, IACR ePrint 2024/390. -/
def interactiveOracleProofsOfProximity
    {F A C : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    (α : Fin n → F) (_hα : Function.Injective α) (_hn : 0 < n)
    (_hd : d ≤ n) (ρ δ ε : ℝ) (_hρ : ρ = (d : ℝ) / n) (_hε : 0 ≤ ε) (q : ℕ) :
    {S : Set (Verifier F A C n []) // ∀ v, v ∈ S ↔
      (∀ f : Fin n → F, f ∈ code α d →
        ∃ P : Prover A C, ((execution v f P).map Prod.fst) true = 1) ∧
      (∀ f : Fin n → F, IsFar α d δ f →
        ∀ P : Prover A C, ((execution v f P).map Prod.fst) true ≤ ENNReal.ofReal ε) ∧
      (∀ (f : Fin n → F) (P : Prover A C) (r : Bool × Finset (OracleLocation n)),
        r ∈ (execution v f P).support → r.2.card ≤ q)} :=
  ⟨{v | (∀ f : Fin n → F, f ∈ code α d →
        ∃ P : Prover A C, ((execution v f P).map Prod.fst) true = 1) ∧
      (∀ f : Fin n → F, IsFar α d δ f →
        ∀ P : Prover A C, ((execution v f P).map Prod.fst) true ≤ ENNReal.ofReal ε) ∧
      (∀ (f : Fin n → F) (P : Prover A C) (r : Bool × Finset (OracleLocation n)),
        r ∈ (execution v f P).support → r.2.card ≤ q)}, fun _ => Iff.rfl⟩

end Cslib.CodingTheory.ReedSolomon.IOPP

end
