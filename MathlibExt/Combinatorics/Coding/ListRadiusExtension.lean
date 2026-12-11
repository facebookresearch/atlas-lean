/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
import Mathlib.Tactic

/-!
# Increasing the radius of a list decoder

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.2, p. 151; see also §2.7, Exercise 2.27, p. 50.
Exercise 7.2 asks for the list-size cost of adding errors beyond unique decoding, while
Exercise 2.27 asks about decoding time. Here the finite radius-extension argument establishes a
set identity and cardinality bounds only.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.ListDecoding

open Finset
variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

omit [Fintype A] in
private lemma midpoint (x y : Fin n → A) {e s : ℕ} (hxy : hammingDist x y ≤ e + s) :
    ∃ z : Fin n → A, hammingDist x z ≤ s ∧ hammingDist z y ≤ e := by
  classical
  let S := univ.filter fun i ↦ x i ≠ y i
  have hsize : S.card ≤ e + s := hxy
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq (show min s S.card ≤ S.card from min_le_right ..)
  let z i := if i ∈ T then y i else x i
  refine ⟨z, ?_, ?_⟩
  · have hs : (univ.filter fun i ↦ x i ≠ z i) ⊆ T := by
      intro i hi
      by_contra h
      exact (mem_filter.mp hi).2 (by simp [z, h])
    exact (card_le_card hs).trans (hcard.le.trans (min_le_left ..))
  · have hs : (univ.filter fun i ↦ z i ≠ y i) ⊆ S \ T := by
      intro i hi
      have hz := (mem_filter.mp hi).2
      by_cases ht : i ∈ T
      · exact False.elim (hz (by simp [z, ht]))
      · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa [z, ht] using hz⟩, ht⟩
    apply (card_le_card hs).trans
    have := card_sdiff_add_card_eq_card hT
    omega

/-- **Radius extension by nearby received words.** For a finite length-$n$ code $C$ over a finite
alphabet with decidable equality, let a decoder return, at every center, exactly the codewords
within $e$ Hamming errors, where Hamming distance counts disagreeing coordinates. For natural
$s$, take the union of its lists over all centers within $s$ errors of $y$. This union is exactly
the list of codewords within $e+s$ errors of $y$, including when either radius is zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.2, p. 151; see also §2.7, Exercise 2.27, p. 50.
The exercises concern enlarging a decoding radius. Here for an exact list oracle the union over
all centers within s positions gives exactly the radius-(e+s) list, including zero radii,
without a cost claim. -/
theorem union_nearby_lists (C : Finset (Fin n → A)) (e s : ℕ)
    (D : (Fin n → A) → Finset (Fin n → A))
    (hD : ∀ z w, w ∈ D z ↔ w ∈ C ∧ hammingDist z w ≤ e) (y : Fin n → A) :
    (Hamming.ball y s).biUnion D = C.filter fun w ↦ hammingDist y w ≤ e + s := by
  ext w
  simp only [mem_biUnion, Hamming.mem_ball, hD, mem_filter]
  constructor
  · rintro ⟨z, hz, hw, he⟩
    exact ⟨hw, (hammingDist_triangle y z w).trans (by omega)⟩
  · rintro ⟨hw, he⟩
    obtain ⟨z, hy, hz⟩ := midpoint y w he
    exact ⟨z, hy, hw, hz⟩

/-- **List size after enlarging a Hamming ball.** Let $C$ be a finite code of length $n$ over a
finite alphabet of $q$ symbols with decidable equality. If every radius-$e$ ball meets $C$ in
at most $L$ words, then every radius-$(e+s)$ ball meets it in at most $L V_q(n,s)$ words,
where $V_q(n,s)=\sum_{j=0}^s\binom nj\max\{q-1,0\}^j$. All radii and budgets are natural
numbers; no minimum distance or linearity hypothesis is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.2, p. 151. The exercise asks for a polynomial list
budget starting from unique decoding. Here any starting cap L gives the sharper finite bound L
times the entire radius-s Hamming-ball volume. -/
theorem IsListDecodable.add_radius {C : Finset (Fin n → A)} {e L : ℕ}
    (h : IsListDecodable C e L) (s : ℕ) : IsListDecodable C (e + s)
      (L * ∑ j ∈ range (s + 1), n.choose j * (Fintype.card A - 1) ^ j) := by
  intro y
  let D (z : Fin n → A) := C.filter fun w ↦ hammingDist z w ≤ e
  rw [← union_nearby_lists C e s D (fun _ _ ↦ mem_filter) y]
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _z ∈ Hamming.ball y s, L := sum_le_sum fun z _ ↦ h z
    _ = _ := by simp [Hamming.card_ball, Nat.mul_comm]

/-- **Polynomial list budget beyond unique decoding.** Fix a nonempty finite alphabet of size
$q$ with decidable equality and a finite code of positive length $n$. Assume each Hamming ball
of radius $e$ contains at most one codeword. Increasing the radius by any natural $s$ leaves
at most $(nq)^s$ codewords per ball. The statement concerns numbers of candidates, not the
running time of an algorithm.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.2, p. 151. The exercise asks for cap (qn)^c after
c≥1 extra errors beyond unique decoding. Here it is proved with integer radii and also includes
zero extra errors; the budget counts words, not operations. -/
theorem list_bound_beyond_unique [Nonempty A] {C : Finset (Fin n → A)} {e : ℕ}
    (hn : 0 < n) (h : IsListDecodable C e 1) (s : ℕ) :
    IsListDecodable C (e + s) ((n * Fintype.card A) ^ s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    have hx := ih.add_radius 1
    have hq := Fintype.card_pos (α := A)
    have hmul := Nat.mul_sub_left_distrib n (Fintype.card A) 1
    have he : 1 + n * (Fintype.card A - 1) ≤ n * Fintype.card A := by
      rw [hmul, Nat.mul_one]; have := Nat.le_mul_of_pos_right n hq; omega
    rw [pow_succ]
    apply hx.mono
    apply Nat.mul_le_mul_left
    simpa [sum_range_succ] using he

end MathlibExt.Combinatorics.Coding.ListDecoding
