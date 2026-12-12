/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import Mathlib.InformationTheory.Hamming

/-!
# Almost universal hashing and code distance

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §§20.2–20.3, Definition 20.2.2, p. 396, and Definition 20.3.1 and
Proposition 20.3.2, p. 398. The book relates collisions under a uniform key to separation of
coordinate words for positive almost-universality parameter. Here the two bounds are expressed
as an equivalence, including zero collision probability.
-/

public section

namespace Cslib.Crypto.BoundedUniversalHashing

open Finset

/-- **Code distance and almost universal hashing.** For $n\ge1$ hashes $h_i:D\to\Sigma$, write
$C(x)=(h_i(x))_i$. Given $0\le\varepsilon\le1$, the uniform-key probability of a collision
on each pair of distinct inputs is at most $\varepsilon$ if and only if the corresponding
words have Hamming distance at least $(1-\varepsilon)n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 20.2.2 and Proposition 20.3.2, for the forward bound at
$0<\varepsilon\le1$ and the reverse bound at $\varepsilon=1-\delta$ for relative distance
$\delta$; the zero-collision endpoint is included here. -/
theorem isBoundedUniversal_iff_hammingDist {D A : Type*} [DecidableEq A] {n : ℕ}
    (hn : 0 < n) (H : Fin n → D → A) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    IsBoundedUniversal H ε ↔ ∀ x y, x ≠ y →
      (1 - ε) * n ≤ (hammingDist (fun i ↦ H i x) (fun i ↦ H i y) : ℝ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpair (x y : D) : collisionProbability H x y ≤ ε ↔
      (1 - ε) * n ≤ (hammingDist (fun i ↦ H i x) (fun i ↦ H i y) : ℝ) := by
    have h := univ.card_filter_add_card_filter_not (fun i ↦ H i x = H i y)
    rw [card_univ, Fintype.card_fin] at h
    have h' : ((univ.filter fun i ↦ H i x = H i y).card : ℝ) +
        hammingDist (fun i ↦ H i x) (fun i ↦ H i y) = n := by exact_mod_cast h
    have prob : collisionProbability H x y =
        ((univ.filter fun i ↦ H i x = H i y).card : ℝ) / n := by
      unfold collisionProbability
      rw [Fintype.card_fin]
      congr 3
      ext i
      simp
    rw [prob, div_le_iff₀ hpos, sub_mul, one_mul]
    constructor <;> intro hh <;> linarith only [h', hh]
  exact ⟨fun h x y hxy ↦ (hpair x y).1 (h.2.2 x y hxy),
    fun h ↦ ⟨⟨⟨0, hn⟩⟩, hε.1, fun x y hxy ↦ (hpair x y).2 (h x y hxy)⟩⟩

end Cslib.Crypto.BoundedUniversalHashing
