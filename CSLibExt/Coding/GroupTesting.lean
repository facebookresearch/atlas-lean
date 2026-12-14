/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic

/-! # Combinatorial group testing with binary test matrices -/

@[expose] public section

namespace Cslib.CodingTheory.GroupTesting

/-- **Separable test matrix.** In a binary matrix with $t$ test rows and $N$ item columns, a set
of items gives a positive response in a row when that row contains a one in a selected column.
The matrix is $d$-separable if distinct sets of at most $d$ items give different response sets.
This includes the empty selection, which has no positive responses.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §22.3, Definition 22.3.2, p. 417. -/
def IsSeparable {t N : ℕ} (M : Matrix (Fin t) (Fin N) Bool) (d : ℕ) : Prop :=
  Set.InjOn (fun S : Finset (Fin N) ↦ {i : Fin t | ∃ j ∈ S, M i j = true}) {S | S.card ≤ d}

/-- **Disjunct test matrix.** A binary $t\times N$ test matrix is $d$-disjunct if, for every set
of at most $d$ items and each item outside it, a row contains a one at that item and zeros at
every item in the set.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §22.3.1, Definition 22.3.3, p. 418. -/
def IsDisjunct {t N : ℕ} (M : Matrix (Fin t) (Fin N) Bool) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ d → ∀ j ∉ S, ∃ i, M i j = true ∧ ∀ k ∈ S, M i k = false

/-- **Disjunctness implies separability.** For a binary test matrix, if every item outside a set
of at most $d$ items can be separated from that set by a test, the positive test responses
distinguish all item sets of size at most $d$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, §22.3.1, Lemma 22.3.4, pp. 418–419. -/
theorem IsDisjunct.isSeparable {t N d : ℕ} {M : Matrix (Fin t) (Fin N) Bool}
    (h : IsDisjunct M d) : IsSeparable M d := by
  intro S hS T hT heq
  have sub (A B : Finset (Fin N)) (hB : B.card ≤ d)
      (hresp : {i : Fin t | ∃ j ∈ A, M i j = true} ⊆ {i | ∃ j ∈ B, M i j = true}) : A ⊆ B := by
    intro j hj
    by_contra hjB
    obtain ⟨i, hij, hnone⟩ := h B hB j hjB
    obtain ⟨k, hk, hik⟩ := hresp (show i ∈ {i : Fin t | ∃ l ∈ A, M i l = true} from ⟨j, hj, hij⟩)
    simp [hnone k hk] at hik
  exact Finset.Subset.antisymm (sub S T hT heq.subset) (sub T S hS heq.symm.subset)

end Cslib.CodingTheory.GroupTesting
