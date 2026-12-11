/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Finset.Pi
import Mathlib.Tactic

/-!
# Exact loss of distance under puncturing

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(1), p. 24.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.ExactPuncture

open Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]

/-- **Attained minimum Hamming distance.** For a finite set $C$ of words over a finite
coordinate set and an alphabet with decidable equality, say that $d$ is its attained minimum
if distinct codewords disagree at $d$ or more positions and at least one distinct pair
disagrees at exactly $d$. A set with fewer than two words has no attained minimum.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(1), p. 24. The exercise asks for a
one-coordinate parameter change. The attained-minimum predicate used here requires a distinct
pair, so a code of size below two has no such minimum. -/
def HasMinimum (C : Finset (I → A)) (d : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ hammingDist x y = d

private lemma split_dist (P : Finset I) (x y : I → A) :
    hammingDist (Pᶜ.restrict x) (Pᶜ.restrict y) + (P.filter fun i ↦ x i ≠ y i).card =
      hammingDist x y := by
  let S := univ.filter fun i ↦ x i ≠ y i
  have h1 : hammingDist (Pᶜ.restrict x) (Pᶜ.restrict y) = (S \ P).card := by
    change ((Pᶜ.attach).filter fun i : ↥Pᶜ ↦ x i.val ≠ y i.val).card = _
    rw [filter_attach (fun i : I ↦ x i ≠ y i) Pᶜ, card_map, card_attach]
    congr 1; ext i; simp [S, and_comm]
  have h2 : P.filter (fun i ↦ x i ≠ y i) = S ∩ P := by ext i; simp [S, and_comm]
  rw [h1, h2]; exact card_sdiff_add_card_inter ..

/-- **Puncturing without collisions.** Let $C$ be a finite set of words on a finite coordinate
set and an alphabet with decidable equality. Suppose distinct words differ at $d$ or more
coordinates. Remove a set $P$ of $s<d$ coordinates from every word. The resulting code has
exactly $|C|$ words, and every distinct pair differs in at least $\max\{d-s,0\}$ of the
remaining coordinates. No field structure or linearity is needed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(1), p. 24 (one removal in the source). -/
theorem puncture_separation (C : Finset (I → A)) {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) (P : Finset I) (hP : P.card < d) :
    (C.image Pᶜ.restrict).card = C.card ∧ ∀ u ∈ C.image Pᶜ.restrict, ∀ v ∈ C.image Pᶜ.restrict,
      u ≠ v → d - P.card ≤ hammingDist u v := by
  have h (x y : I → A) (hx : x ∈ C) (hy : y ∈ C) (hn : x ≠ y) := hd x hx y hy hn
  have loss (x y : I → A) :
      hammingDist x y ≤ hammingDist (Pᶜ.restrict x) (Pᶜ.restrict y) + P.card :=
    (split_dist P x y).symm.le.trans (Nat.add_le_add_left (card_filter_le ..) _)
  refine ⟨card_image_of_injOn (fun x hx y hy he ↦ ?_), ?_⟩
  · by_contra hn
    have hb := h x y hx hy hn
    have hl := loss x y
    rw [he, hammingDist_self] at hl
    omega
  · intro u hu v hv hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hb := h x y hx hy (fun hh ↦ hn (congrArg _ hh))
    have hl := loss x y
    omega

/-- **When puncturing loses the full distance budget.** Fix a finite code with attained
minimum distance $d$, indexed by a finite coordinate set with decidable equality, over any
alphabet with decidable equality. Delete the $s<d$ positions of $P$. The new minimum is
$\max\{d-s,0\}$ exactly when some original pair at distance $d$ differs at every position
of $P$. In particular it is the location of the deletions, not only their number, that
determines whether the lower bound is attained.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(1), p. 24 (criterion for equality proved here). -/
theorem minimum_iff (C : Finset (I → A)) {d : ℕ} (hd : HasMinimum C d) (P : Finset I)
    (hP : P.card < d) : HasMinimum (C.image Pᶜ.restrict) (d - P.card) ↔
      ∃ x ∈ C, ∃ y ∈ C, hammingDist x y = d ∧ ∀ i ∈ P, x i ≠ y i := by
  constructor
  · rintro ⟨_, u, hu, v, hv, hn, he⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hxy := hd.1 x hx y hy (fun hh ↦ hn (congrArg _ hh))
    have hs := split_dist P x y
    have ht := P.card_filter_le (fun i ↦ x i ≠ y i)
    refine ⟨x, hx, y, hy, by omega, ?_⟩
    have hp : P.filter (fun i ↦ x i ≠ y i) = P :=
      eq_of_subset_of_card_le (filter_subset ..) (by omega)
    intro i hi
    have hm : i ∈ P.filter (fun j ↦ x j ≠ y j) := by rwa [hp]
    exact (mem_filter.mp hm).2
  · rintro ⟨x, hx, y, hy, he, ha⟩
    have hs := split_dist P x y
    rw [filter_true_of_mem ha, he] at hs
    refine ⟨(puncture_separation C hd.1 P hP).2, _, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy,
      fun hh ↦ ?_, by omega⟩
    rw [hh, hammingDist_self] at hs
    omega

/-- **A mask realizing any strict distance loss.** Given a finite code with attained minimum
$d$ on a finite set of coordinates with decidable equality, over an alphabet with decidable
equality, choose any natural $s<d$. There exists a mask of exactly $s$ coordinates such that
deleting it preserves the number of codewords and gives minimum distance $\max\{d-s,0\}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §1.9, Exercise 1.7(1), p. 24. The exercise asks for one removal.
Here, for every s<d, a mask of s coordinates is proved to preserve size and give exact attained
distance d−s. -/
theorem exists_mask (C : Finset (I → A)) {d s : ℕ} (hd : HasMinimum C d) (hs : s < d) :
    ∃ P : Finset I, P.card = s ∧ (C.image Pᶜ.restrict).card = C.card ∧
      HasMinimum (C.image Pᶜ.restrict) (d - s) := by
  obtain ⟨x, hx, y, hy, _, hxy⟩ := hd.2
  have hn : s ≤ (univ.filter fun i ↦ x i ≠ y i).card := hs.le.trans hxy.ge
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq hn
  have hPd : P.card < d := hc ▸ hs
  refine ⟨P,hc,(puncture_separation C hd.1 P hPd).1, ?_⟩
  rw [← hc, minimum_iff C hd P hPd]
  exact ⟨x,hx,y,hy,hxy,fun i hi ↦ (mem_filter.mp (hP hi)).2⟩

end MathlibExt.Combinatorics.Coding.ExactPuncture
