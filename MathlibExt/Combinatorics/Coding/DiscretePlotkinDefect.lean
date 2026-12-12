/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.PlotkinBound
import Mathlib.Tactic

/-!
# The integrality correction in the Plotkin count

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.17(1)–(3), p. 92, asks for a row/column proof of the Plotkin bound above the
Plotkin threshold; the integer remainder correction and equality conditions are proved here. -/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.DiscretePlotkin

open Finset
variable {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
local notation "Code" => Finset (Fin n → A)

/-- **Column multiplicity.** In a finite code of length $n$ over a finite alphabet, count
how many words carry a specified symbol in a specified coordinate.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.17(1)–(3), p. 92, asks for a row/column proof of the Plotkin bound above the
Plotkin threshold; the column multiplicity used in this solution is defined here. -/
def count (C : Code) (j : Fin n) (u : A) : ℕ := (C.filter fun x ↦ x j = u).card

private def gap (h a : ℤ) : ℤ := (h-a)*(h-a-1)

private lemma gap_nonneg (h a : ℤ) : 0 ≤ gap h a := by
  by_cases hh : h ≤ a
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma gap_zero (h a : ℤ) : gap h a = 0 ↔ h = a ∨ h = a+1 := by
  rw [gap, mul_eq_zero]; omega

private lemma count_sum (C : Code) (j : Fin n) : ∑ u, (count C j u : ℤ) = C.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise (s := C) (f := fun x ↦ x j) (t := univ)
    (fun _ _ ↦ mem_univ _)).symm

private lemma column (C : Code) (j : Fin n) :
    (∑ x ∈ C, ∑ y ∈ C, (if y j ≠ x j then (1 : ℤ) else 0)) =
      (C.card : ℤ)^2 - ∑ u, (count C j u : ℤ)^2 := by
  have H (x : Fin n → A) : (∑ y ∈ C, if y j ≠ x j then (1 : ℤ) else 0) =
      C.card - count C j (x j) := by
    rw [sum_boole, count]; have hh := C.card_filter_add_card_filter_not (fun y ↦ y j = x j)
    change (C.filter fun y ↦ y j = x j).card + (C.filter fun y ↦ y j ≠ x j).card = C.card at hh
    omega
  have hg := sum_fiberwise_of_maps_to' (s := C) (t := (univ : Finset A))
    (g := fun x ↦ x j) (fun _ _ ↦ mem_univ _) (fun u ↦ (count C j u : ℤ))
  simp only [sum_const, nsmul_eq_mul] at hg
  simp_rw [H]; rw [sum_sub_distrib, ← hg]; simp [count, sq]

/-- **Exact integer defect of the column count.** For $M$ words on a finite alphabet of size
$q$, let $a$ and $r$ be the integer quotient and remainder of $M$ by $q$ (at $q=0$, $a=0,r=M$).
Let $S$ be the total distance of ordered pairs.
Then $n((q-1)M^2-r(q-r))-qS$ is $q$ times the sum of $(h-a)(h-a-1)$ over all symbol counts
$h$ in all columns. Every summand is a nonnegative integer.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.17(1)–(3), p. 92, asks for a row/column proof of the Plotkin bound above the
Plotkin threshold; the exact remainder defect for integer multiplicities is proved here. -/
theorem defect (C : Code) :
    let M : ℤ := C.card
    let q : ℤ := Fintype.card A
    let a : ℤ := C.card / Fintype.card A
    let r : ℤ := C.card % Fintype.card A
    n * ((q-1)*M^2-r*(q-r)) - q * (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℤ)) =
      q * ∑ j, ∑ u, ((count C j u : ℤ)-a)*((count C j u : ℤ)-a-1) := by
  intro M q a r
  have hm : q*a+r = M := by exact Int.mul_ediv_add_emod ..
  have hcol (j : Fin n) : (∑ u, (count C j u : ℤ)^2) =
      (∑ u, gap (count C j u) a) + (2*a+1)*M - q*a*(a+1) := by
    have hx (h : ℤ) : h^2 = gap h a + (2*a+1)*h - a*(a+1) := by unfold gap; ring
    simp_rw [hx]; rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, count_sum]; simp [q,M]; ring
  have htot : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℤ)) =
      ∑ j, (M^2 - ∑ u, (count C j u : ℤ)^2) := by
    have hxy (x y : Fin n → A) : (hammingDist x y : ℤ) = ∑ j, if y j ≠ x j then 1 else 0 := by
      rw [sum_boole, hammingDist_comm, hammingDist]
    simp_rw [hxy]; rw [sum_congr rfl (fun x _ ↦ sum_comm (s := C) (t := univ)), sum_comm]
    exact sum_congr rfl fun j _ ↦ column C j
  rw [htot]; simp_rw [hcol, ← sub_add, sub_add_eq_sub_sub]; simp only [sum_sub_distrib,
    sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ = q * ∑ j, ∑ u, gap (count C j u) a
  rw [← hm]; ring

omit [Fintype A] in
private lemma pair_bound (C : Code) {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    let S := ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℤ)
    (C.card : ℤ) * (C.card - 1) * d ≤ S ∧
      (S = (C.card : ℤ) * (C.card - 1) * d ↔
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y = d) := by
  intro S
  let f (x y : Fin n → A) : ℤ := if x = y then 0 else d
  have h (x) (hx : x ∈ C) (y) (hy : y ∈ C) : f x y ≤ hammingDist x y := by
    by_cases he : x = y
    · simp [f,he]
    · simpa [f, he] using hd x hx y hy he
  have total : (∑ x ∈ C, ∑ y ∈ C, f x y) = (C.card : ℤ)*(C.card-1)*d := by
    have hh (x) (hx : x ∈ C) : ∑ y ∈ C, f x y = ((C.card : ℤ)-1)*d := by
      rw [← sum_erase_add _ _ hx]; simp only [f, ite_true, eq_self, add_zero]
      rw [sum_eq_card_nsmul (b := (d : ℤ)) (fun y hy ↦ by simp [(ne_of_mem_erase hy).symm]),
        card_erase_of_mem hx, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨_,hx⟩), Nat.cast_one]
    rw [sum_eq_card_nsmul hh]; simp; ring
  rw [← total]; constructor
  · exact sum_le_sum fun x hx ↦ sum_le_sum (h x hx)
  · rw [eq_comm, sum_eq_sum_iff_of_le (fun x hx ↦ sum_le_sum (h x hx))]
    constructor
    · intro he x hx y hy hn
      have hc := (sum_eq_sum_iff_of_le (h x hx)).mp (he x hx) y hy
      simpa [f, hn, eq_comm] using hc
    · intro he x hx; apply sum_congr rfl; intro y hy
      by_cases hn : x = y <;> simp [f, hn, he x hx y hy]

/-- **Rounded Plotkin bound and equality criterion.** For $M$ words of length $n$ over $q>0$
symbols, assume each distinct pair has distance at least $d$. With $M=qa+r$, $0\le r<q$,
$qM(M-1)d\le n((q-1)M^2-r(q-r))$. Equality holds exactly when each pair of distinct words
has distance $d$ and each symbol occurs either $a$ or $a+1$ times in every coordinate.
All subtractions in this inequality are in the integers.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.17(1)–(3), p. 92, asks for a row/column proof of the Plotkin bound above the
Plotkin threshold; the rounded bound and joint equality criterion are proved here. -/
theorem rounded [Nonempty A] (C : Code) {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    let M : ℤ := C.card
    let q : ℤ := Fintype.card A
    let a : ℤ := C.card / Fintype.card A
    let r : ℤ := C.card % Fintype.card A
    let lhs := q*M*(M-1)*d
    let rhs := n*((q-1)*M^2-r*(q-r))
    lhs ≤ rhs ∧ (lhs = rhs ↔ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y = d) ∧
      ∀ j u, (count C j u : ℤ) = a ∨ (count C j u : ℤ) = a+1) := by
  intro M q a r lhs rhs
  let S := ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℤ)
  let L := M*(M-1)*d
  let E := ∑ j, ∑ u, gap (count C j u) a
  have hq : 0 < q := Int.natCast_pos.mpr Fintype.card_pos
  have he : rhs - q*S = q*E := defect C
  obtain ⟨hl,heq⟩ := pair_bound C hd
  change L ≤ S at hl
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ gap_nonneg ..
  have hzero : E = 0 ↔ ∀ j u, (count C j u : ℤ) = a ∨ (count C j u : ℤ) = a+1 := by
    simp [E, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ gap_nonneg ..),
      sum_eq_zero_iff_of_nonneg (fun _ _ ↦ gap_nonneg ..), gap_zero]
  have hh : q*L ≤ q*S := mul_le_mul_of_nonneg_left hl hq.le
  have hL : lhs = q*L := by dsimp [lhs,L]; ring
  rw [hL]; constructor
  · nlinarith only [hh,he,mul_nonneg hq.le hE]
  · constructor
    · intro h; have hem : E = 0 := by nlinarith only [h,hh,he,hE,hq]
      exact ⟨heq.mp (by change S = L; nlinarith only [h,he,hem,hq]), hzero.mp hem⟩
    · rintro ⟨h₁,h₂⟩; have h := heq.mpr h₁; change S = L at h
      rw [hzero.mpr h₂, h] at he; linarith

end MathlibExt.Combinatorics.Coding.DiscretePlotkin
