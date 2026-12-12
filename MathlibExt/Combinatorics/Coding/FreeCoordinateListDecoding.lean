/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
public import CSLibExt.Coding.LinearCode
import Mathlib.Tactic

/-!
# Adding a free coordinate to a list-decodable code

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(1)–(2), p. 151.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.FreeCoordinate

open Finset MathlibExt.Combinatorics.Coding.ListDecoding
variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}

/-- **Free-coordinate extension.** Fix a finite code $C$ of length $n$ on a finite alphabet.
Prefix each codeword with every alphabet symbol. The result consists of words of length
$n+1$ whose tail belongs to $C$; no constraint is imposed on the new coordinate.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(1), p. 151. The exercise asks for the existence
of a longer code with the stated parameters. Prefixing every word by every letter is the
construction used here. -/
def extend (C : Finset (Fin n → A)) : Finset (Fin (n+1) → A) :=
  (univ ×ˢ C).map (Fin.consEquiv (fun _ ↦ A)).toEmbedding

omit [Fintype A] in
private lemma dist_cons (b a : A) (w v : Fin n → A) :
    hammingDist (Fin.cons (α := fun _ ↦ A) b w) (Fin.cons a v) =
      (if b = a then 0 else 1) + hammingDist w v := by
  simp only [hammingDist, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp_all

/-- **Size and unit distance.** Let $C$ be a nonempty finite length-$n$ code over an alphabet
of $q\ge2$ symbols with decidable equality. Its free-coordinate extension contains $q|C|$
words. All distinct extended words are separated by at least one position and two of them
differ in exactly one, so the minimum distance is one regardless of the original distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(1), p. 151, asks for a length-n+1 code with
dimension parameter k+1 and distance one. Here the exact size and unit distance are proved for
the free-coordinate construction on any nonempty code with at least two letters. -/
theorem size_and_distance (C : Finset (Fin n → A)) (hC : C.Nonempty) (hq : 2 ≤ Fintype.card A) :
    (extend C).card = Fintype.card A * C.card ∧
      (∀ x ∈ extend C, ∀ y ∈ extend C, x ≠ y → 1 ≤ hammingDist x y) ∧
      ∃ x ∈ extend C, ∃ y ∈ extend C, hammingDist x y = 1 := by
  classical
  obtain ⟨w, hw⟩ := hC
  obtain ⟨a,b,hn⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card A by omega)
  have hm (a : A) : Fin.cons (α := fun _ ↦ A) a w ∈ extend C :=
    mem_map.mpr ⟨(a,w), mem_product.mpr ⟨mem_univ _, hw⟩, rfl⟩
  exact ⟨by simp [extend], fun _ _ _ _ h ↦ hammingDist_pos.mpr h,
    _, hm a, _, hm b, by simp [dist_cons, hn]⟩

/-- **Exact list size with a free coordinate.** Over a finite alphabet of $q$ letters with
 decidable equality, fix a length-$n$ code $C$, a center $y$ and a prefix symbol $b$. Write
 $B_j$ for the number of original words within $j$ changes of $y$. At radius $e+1$ around
 $(b,y)$, the free extension has exactly $B_{e+1}+\max\{q-1,0\}B_e$ candidates. This counts
 all possible prefix symbols, not just the prefix of the center.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(1), p. 151. The exercise asks for a qL list
bound, not an exact count. Here splitting on agreement in the added coordinate gives
B_{e+1}+(q−1)B_e. -/
theorem list_count (C : Finset (Fin n → A)) (b : A) (y : Fin n → A) (e : ℕ) :
    let count j := (C.filter fun w ↦ hammingDist y w ≤ j).card
    ((extend C).filter fun w ↦ hammingDist (Fin.cons (α := fun _ ↦ A) b y) w ≤ e+1).card =
      count (e+1) + (Fintype.card A - 1) * count e := by
  classical
  intro count
  rw [extend, filter_map, card_map, card_filter, sum_product]
  let f (a : A) := ∑ w ∈ C, if hammingDist (Fin.cons (α := fun _ ↦ A) b y) (Fin.cons a w) ≤ e+1
    then 1 else 0
  change ∑ a, f a = _
  have ha (a : A) (h : a ∈ univ.erase b) : f a = count e := by
    simp only [f, dist_cons, ite_eq_right (Ne.symm (mem_erase.mp h).1), Nat.add_comm 1,
      Nat.add_le_add_iff_right, sum_boole]; rfl
  rw [← sum_erase_add univ f (mem_univ b), sum_congr rfl ha]
  simp [f, dist_cons, count, Nat.add_comm]

/-- **List decodability survives a free coordinate.** Suppose $C$ is a finite length-$n$ code
on a $q$-letter alphabet with decidable equality, and each closed Hamming ball of integer
radius $e$ contains at most $L$ codewords. At the same integer radius the free extension
has list size at most $qL$. In particular, when $0\le\rho<1$ and $\rho n=e$ is integral,
this retains the relative decoding radius $\rho$ at length $n+1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(1), p. 151. It asks for a relative-radius
extension when ρn is integral. The qL bound at every fixed nonnegative integer radius is proved
here for the explicit extension. -/
theorem list_bound {C : Finset (Fin n → A)} {e L : ℕ} (hC : IsListDecodable C e L) :
    IsListDecodable (extend C) e (Fintype.card A * L) := by
  intro z
  rw [← Fin.cons_self_tail z, extend, filter_map, card_map]
  apply (card_le_card (t := (univ : Finset A) ×ˢ C.filter (fun v ↦ hammingDist (Fin.tail z) v ≤ e))
    ?_).trans
  · simpa only [card_product, card_univ] using
      Nat.mul_le_mul_left (Fintype.card A) (hC (Fin.tail z))
  · intro v hv
    obtain ⟨hvC, h⟩ := mem_filter.mp hv
    change hammingDist (Fin.cons (α := fun _ ↦ A) _ _) (Fin.cons v.1 v.2) ≤ e at h
    rw [dist_cons] at h
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨(mem_product.mp hvC).2, by omega⟩⟩

/-- **Dimension after adding a free symbol.** For a linear code $C$ on $n$ coordinates over a
field $F$, prefix its members with arbitrary elements of $F$. This is a linear code on $n+1$
coordinates: membership means exactly that the remaining $n$ symbols form a word in $C$.
Its dimension exceeds that of $C$ by one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(2), p. 151. The exercise asks to preserve
linearity; here the free-coordinate code is constructed over any field and its one-dimensional
increase is proved. -/
theorem linear_free_parameters {F : Type*} [Field F]
    (C : Cslib.CodingTheory.LinearCode F (Fin n)) :
    ∃ E : Cslib.CodingTheory.LinearCode F (Fin (n + 1)),
      (∀ w, w ∈ E ↔ Fin.tail w ∈ C) ∧ Module.finrank F E = Module.finrank F C + 1 := by
  let P := (⊤ : Submodule F F).prod C
  let e := Fin.consLinearEquiv F (fun _ : Fin (n + 1) ↦ F)
  refine ⟨P.map e.toLinearMap, fun w ↦ ?_, ?_⟩
  · rw [Submodule.mem_map_equiv, Submodule.mem_prod]
    exact ⟨And.right, fun hw ↦ ⟨Submodule.mem_top, hw⟩⟩
  · rw [← (P.equivMapOfInjective e.toLinearMap e.injective).finrank_eq,
      ((⊤ : Submodule F F).prodEquiv C).finrank_eq]
    rw [Module.finrank_prod, finrank_top, Module.finrank_self, Nat.add_comm]

/-- **Relative list radius at an integral threshold.** For a finite length-$n$ code $C$ over a
finite alphabet of $q$ letters with decidable equality, assume the list size is at most $L$
at the nonnegative integer radius $e=\rho n$, with $0\le\rho<1$. Its free extension at length
$n+1$ has list size at most $qL$ at the same relative radius $\rho$, using the floor to count
whole symbol errors.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.3(1), p. 151. The exercise asks for the extension
at 0<ρ<1 with ρn integral. Here the closed-ball floor at length n+1 is checked and the result
includes ρ=0. -/
theorem relative_list_bound {C : Finset (Fin n → A)} {e L : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (he : ρ * n = e) (h : IsListDecodable C e L) :
    IsListDecodable (extend C) ⌊ρ * (n + 1 : ℝ)⌋₊ (Fintype.card A * L) := by
  have hf : ⌊ρ * (n + 1 : ℝ)⌋₊ = e := by
    rw [Nat.floor_eq_iff (mul_nonneg hρ (by positivity)), mul_add, he, mul_one]
    exact ⟨by linarith, by linarith⟩
  rw [hf]; exact list_bound h

end MathlibExt.Combinatorics.Coding.FreeCoordinate
