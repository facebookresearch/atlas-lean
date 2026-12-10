/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import CSLibExt.Coding.HadamardLocalDecoder
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

namespace Cslib.CodingTheory

open scoped ENNReal

inductive OracleQueryTree (Γ : Type*) (n : ℕ) where
  | output (bit : ZMod 2)
  | query (position : Fin n) (next : Γ → OracleQueryTree Γ n)

def OracleQueryTree.run {Γ : Type*} {n : ℕ} :
    OracleQueryTree Γ n → (Fin n → Γ) → ZMod 2 × List (Fin n)
  | .output bit, _ => (bit, [])
  | .query j next, w =>
    let result := (next (w j)).run w
    (result.1, j :: result.2)

abbrev OracleDecoder (Γ : Type*) (k n : ℕ) :=
  Fin k → PMF (OracleQueryTree Γ n)

def QueryBounded {Γ : Type*} {k n : ℕ} (D : OracleDecoder Γ k n) (q : ℕ) : Prop :=
  ∀ (i : Fin k) (t : OracleQueryTree Γ n), t ∈ (D i).support →
    ∀ w : Fin n → Γ, (t.run w).2.length ≤ q

noncomputable def decodingProbability {Γ : Type*} {k n : ℕ} (D : OracleDecoder Γ k n)
    (i : Fin k) (w : Fin n → Γ) (bit : ZMod 2) : ℝ≥0∞ :=
  (D i).toOuterMeasure {t | (t.run w).1 = bit}

noncomputable def expectedReads {Γ : Type*} {k n : ℕ} (D : OracleDecoder Γ k n)
    (i : Fin k) (w : Fin n → Γ) (j : Fin n) : ℝ≥0∞ :=
  ∑' t : OracleQueryTree Γ n, D i t * ((t.run w).2.count j : ℝ≥0∞)

structure LocalDecodingPredicates (Γ : Type*) (k n : ℕ) where
  localDecoder : OracleDecoder Γ k n → Prop
  locallyDecodable : Prop
  smoothDecoder : OracleDecoder Γ k n → Prop

/-- A fixed identification of the Hadamard code's $2^k$ positions with binary vectors. -/
noncomputable def hadamardPositionsEquiv (k : ℕ) :
    Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  (Fintype.equivFinOfCardEq (Hadamard.card_positions k)).symm

/-- **Locally decodable codes and smooth decoders.** Let `Γ` be a nonempty finite alphabet,
`k` a natural number, `n > 0`, `q` a natural number, `0 ≤ δ ≤ 1`, `ε ≤ 1/2`, and `c ≥ 0`.
For a code `C : (Fin k → ZMod 2) → (Fin n → Γ)`, these predicates have the following
defining conditions. A randomized oracle decoder assigns to each `i : Fin k` a probability
mass function on terminating adaptive query trees; execution reads only the queried
positions and records a list containing every read, including repetitions.

`localDecoder D` holds exactly when every supported tree makes at most `q` reads on every
oracle word and, for every `x`, `i`, and `w` with `hammingDist w (C x) ≤ δ * n`,
`Pr[D^w(i) = x i] ≥ 1/2 + ε`. `locallyDecodable` holds exactly when such a decoder exists.
`smoothDecoder D` holds exactly when the same query bound holds, for every `i`, every
oracle word `w`, and every position `j` the expected read multiplicity is at most `c / n`,
and for every `x` and `i`, `Pr[D^(C x)(i) = x i] ≥ 1/2 + ε`. Probabilities are the PMF's
outer measure, and expected multiplicities are the sums of probability masses times
transcript counts, both in `ℝ≥0∞`.

The final conjunct states that the Hadamard code is a `(2, δ, 1/2 - 2δ)`-LDC for every
`δ ∈ [0, 1]`. Its positions are reindexed by `hadamardPositionsEquiv k`; `eΓ` transports
the binary alphabet and `hLength` transports the block length. In particular, take
`Γ = ZMod 2`, `eΓ = Equiv.refl (ZMod 2)`, `n = 2^k`, `hLength = rfl`, `q = 2`,
`ε = 1/2 - 2δ`, and `C x j = Hadamard.encode x (hadamardPositionsEquiv k j)`.
Negative advantages are allowed, so this instance includes `δ > 1/4`; a negative
success lower bound is represented by zero through `ENNReal.ofReal`.

Sources: J. Katz and L. Trevisan, "On the Efficiency of Local Decoding Procedures for
Error-Correcting Codes", STOC 2000; S. Yekhanin, "Locally Decodable Codes", Foundations and
Trends in Theoretical Computer Science 6(3), 2012. Katz and Trevisan's Definition 2 bounds the
probability that a position is read, not its expected number of reads on every oracle word. -/
def_wanted locallyDecodableCode {Γ : Type*} [Fintype Γ] [Nonempty Γ] [DecidableEq Γ]
    (k n q : ℕ) (hn : 0 < n) (δ c ε : ℝ)
    (hδ : δ ∈ Set.Icc 0 1) (hc : 0 ≤ c) (hε : ε ≤ 1 / 2)
    (C : (Fin k → ZMod 2) → (Fin n → Γ)) :
    { P : LocalDecodingPredicates Γ k n //
      (∀ D : OracleDecoder Γ k n, P.localDecoder D ↔
        QueryBounded D q ∧
          ∀ (x : Fin k → ZMod 2) (i : Fin k) (w : Fin n → Γ),
            (hammingDist w (C x) : ℝ) ≤ δ * (n : ℝ) →
              ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i w (x i)) ∧
      (P.locallyDecodable ↔ ∃ D : OracleDecoder Γ k n, P.localDecoder D) ∧
      (∀ D : OracleDecoder Γ k n, P.smoothDecoder D ↔
        QueryBounded D q ∧
          (∀ (i : Fin k) (w : Fin n → Γ) (j : Fin n),
            expectedReads D i w j ≤ ENNReal.ofReal (c / (n : ℝ))) ∧
          ∀ (x : Fin k → ZMod 2) (i : Fin k),
            ENNReal.ofReal (1 / 2 + ε) ≤ decodingProbability D i (C x) (x i)) ∧
      (∀ (eΓ : Γ ≃ ZMod 2) (hLength : n = 2 ^ k),
        q = 2 → ε = 1 / 2 - 2 * δ →
          C = (fun x j => eΓ.symm
            (Hadamard.encode x (hadamardPositionsEquiv k (Fin.cast hLength j)))) →
          P.locallyDecodable) }

end Cslib.CodingTheory
