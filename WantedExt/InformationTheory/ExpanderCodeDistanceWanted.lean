/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace Cslib.CodingTheory

/-- **Expander-code distance.** A finite bipartite graph has left vertices `Fin n`,
right vertices `R`, and adjacency relation `Adj`. Every left vertex has degree
`D ≥ 1`. The binary linear code `C` consists exactly of words with even parity
on the left neighbourhood of every right vertex.

For a nonnegative real `α`, suppose every nonempty left set of size at most
`α n` has a unique right neighbour, or has strictly more than `(D / 2) |S|`
right neighbours. The latter condition forces the former. Every nonzero
codeword then has weight strictly greater than `α n`, and the minimum distance
exceeds `α n`. On the integer distance scale the last conclusion is
`⌊α n⌋₊ < C.minDist`, retaining infinite distance for the zero code.
Finiteness is explicit, and both size conditions exclude the empty set.

Source: V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*,
26 August 2025 draft, Definition 11.3.3, Lemma 11.3.4 and Theorem 11.3.6,
https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf.
Section 11.6 credits M. Sipser and D. A. Spielman, *Expander Codes*,
IEEE Transactions on Information Theory 42(6) (1996), 1710–1722. -/
public theorem_wanted expanderCode_distance
    {n D : ℕ} {R : Type*} [Fintype R]
    (Adj : Fin n → R → Prop) [DecidableRel Adj]
    (hD : 1 ≤ D)
    (hdegree : ∀ i, (Finset.univ.filter (Adj i)).card = D)
    (C : LinearCode (ZMod 2) (Fin n))
    (hC : ∀ c : Fin n → ZMod 2,
      c ∈ C ↔ ∀ r, (∑ i, if Adj i r then c i else 0) = 0)
    (α : ℝ) (hα : 0 ≤ α)
    (hExpansion :
      (∀ S : Finset (Fin n), S.Nonempty → (S.card : ℝ) ≤ α * n →
        ∃ r : R, (S.filter (fun i => Adj i r)).card = 1) ∨
      (∀ S : Finset (Fin n), S.Nonempty → (S.card : ℝ) ≤ α * n →
        (D : ℝ) / 2 * S.card <
          ((Finset.univ.filter (fun r => ∃ i ∈ S, Adj i r)).card : ℝ))) :
    (∀ S : Finset (Fin n), S.Nonempty → (S.card : ℝ) ≤ α * n →
      ∃ r : R, (S.filter (fun i => Adj i r)).card = 1) ∧
    (∀ c ∈ C, c ≠ 0 → α * n < (hammingNorm c : ℝ)) ∧
    (⌊α * n⌋₊ : ℕ∞) < C.minDist

end Cslib.CodingTheory
