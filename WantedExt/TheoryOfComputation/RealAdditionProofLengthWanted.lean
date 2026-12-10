/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.FischerRabinRealAdditionWanted
public import WantedExt.TheoryOfComputation.PresburgerProofLengthWanted

@[expose] public section

namespace Cslib.Logic.RealAdditionProofLengthWanted

open FirstOrder FirstOrder.Language
open Cslib.Logic.FischerRabinRealAdditionWanted
open Cslib.Logic.PresburgerProofLengthWanted

/-- **Proofs in the theory of real addition are exponentially long.** Let `RATheory`,
`RALang` and `sentenceLength` be as in the Fischer–Rabin lower bound for real addition.
There is a real constant `d > 0`, independent of the axiom system, such that every axiom
system `AX` in a language `L` containing `RALang` by an injective language map has a
threshold `n₀` with the following property, provided its provable `RALang` sentences are
exactly `RATheory` and its axiom codes are recognizable in polynomial time. For every
`n > n₀` there is a sentence `φ ∈ RATheory` of length exactly `n` such that every proof
of its translation from `AX` has more than `2 ^ (d * n)` symbols.

Here provability means existence of an `IsProof` certificate: a finite sequence of
annotated sequents implementing the classical first-order natural-deduction rules
with equality of `FOL.Derivable`. Closed axioms of `AX` are available under any open
context. Universal introduction requires its eigenvariable to be free neither in
the open context nor in the body before instantiation. The conclusion has empty
open context. Premise indices refer to the following suffix of the stored sequence,
so premises may be shared. Symbols mean bits of the fixed prefix encoding
`proofLength`, including contexts, conclusions, rule tags, parameters and indices.
Function and relation symbols have injective natural-number codes at
each arity; free variables are natural numbers and bound variables use innermost-first
de Bruijn indices. Polynomial-time axiom recognition uses Mathlib's finite TM2
machines on binary inputs and rejects every word that is not an axiom code.
Sentence length remains the prerequisite's fixed binary length. No comparison of
arbitrary encodings is asserted.

Source: M. J. Fischer and M. O. Rabin, "Super-exponential complexity of Presburger
arithmetic", MIT Project MAC Technical Memorandum 43, 1974, also in Complexity of
Computation, SIAM-AMS Proceedings 7:27–41, 1974, abstract and Section 1, Theorem 4;
transcription at
https://en.wikisource.org/wiki/Index:Super-exponential_Complexity_of_Presburger_Arithmetic_by_Fischer_and_Rabin_(1974)_-_MIT-LCS-TM-043.pdf -/
public theorem_wanted real_addition_proof_length : ∃ d : ℝ, 0 < d ∧
    ∀ (L : Language) (ι : RALang →ᴸ L)
      (fc : ∀ n, L.Functions n → ℕ) (rc : ∀ n, L.Relations n → ℕ),
      ι.Injective → (∀ n, Function.Injective (fc n)) →
      (∀ n, Function.Injective (rc n)) → ∀ AX : L.Theory,
      (∀ φ : RALang.Sentence,
        (∃ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p) ↔ φ ∈ RATheory) →
      PolynomialTimeAxioms fc rc AX → ∃ n₀ : ℕ, ∀ n > n₀,
        ∃ φ : RALang.Sentence, sentenceLength φ = n ∧ φ ∈ RATheory ∧
          ∀ p : List (ProofLine L), IsProof AX (ι.onSentence φ) p →
            (2 : ℝ) ^ (d * (n : ℝ)) < (proofLength fc rc p : ℝ)

end Cslib.Logic.RealAdditionProofLengthWanted
