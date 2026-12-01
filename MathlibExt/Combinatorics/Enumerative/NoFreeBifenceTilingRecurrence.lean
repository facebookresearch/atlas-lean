/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FenceTilingWeightNormalization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted fence tilings with no free bifence

For nonzero weights $a$ and $b$ in a field, the weighted counts of tilings without free
bifences satisfy a second-order recurrence for boards of length $n \ge 2$. The possible fence
starts $2m$ and $2m + 1$ form column $m$. At most one start per column is used, and starts of
the same parity cannot occur in neighboring columns. Normalizing by the weight of the
completely uncovered board assigns each fence activity $(ab)^{-1}$.

## References

* Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic Fibonacci
  Numbers Squared*, The Fibonacci Quarterly 62(2) (2024), 136–146, Section 2 and Lemma 3.13,
  p. 143. The proof here conditions on the last start column instead of the last metatile.
-/

namespace MetaMathlibExt

open Finset

@[expose] public section

/-- **Weighted tilings with no free bifence.** For elements $a$, $b$ of a commutative semiring
and $n \ge 0$, number the cells of an $n$-board $1, \dots, n$ and its $2n$ half-cells
$0, \dots, 2n - 1$, half-cell $h$ lying in cell $\lfloor h/2 \rfloor + 1$. A
$(1/2, 1/2)$-fence at position $k$ has its posts on half-cells $k$ and $k + 2$. Then $R_n$ is
the sum of the weights of the tilings of the board by half-squares and such fences that contain
no free bifence, that is, no two fences at positions $k$ and $k + 1$ with $k$ even. The weight
of a tiling is the product over its half-squares of $a$ for a half-square in an odd cell and
$b$ for one in an even cell.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.13. -/
def noFreeBifenceTilingSum {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) : R :=
  ∑ F ∈ (fenceTilings n).filter (fun F => ∀ k ∈ F, Even k → k + 1 ∉ F), fenceTilingWeight a b n F

/-- **Tilings of the empty board with no free bifence.** For all elements $a$, $b$ of a
commutative semiring, the weighted number $R_0$ of tilings of the $0$-board by half-squares and
$(1/2, 1/2)$-fences with no free bifence, with half-squares weighted by $a$ and $b$, equals $1$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.13. -/
@[simp]
theorem noFreeBifenceTilingSum_zero {R : Type*} [CommSemiring R] (a b : R) :
    noFreeBifenceTilingSum a b 0 = 1 := by
  simp [noFreeBifenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton]

/-- **Tilings of the one-cell board with no free bifence.** For all elements $a$, $b$ of a
commutative semiring, the weighted number $R_1$ of tilings of the $1$-board with no free bifence,
with half-square weights $a$ and $b$, equals $a^2$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.13. -/
@[simp]
theorem noFreeBifenceTilingSum_one {R : Type*} [CommSemiring R] (a b : R) :
    noFreeBifenceTilingSum a b 1 = a ^ 2 := by
  simp [noFreeBifenceTilingSum, fenceTilings, fenceTilingWeight, filter_singleton, prod_range_succ,
    sq]

end

-- A start column contains two possible fence starts. At most one is used, and
-- starts of the same parity cannot occur in neighboring columns.
private def legalStarts (m : ℕ) : Finset (Finset ℕ) :=
  (range (2 * m)).powerset.filter fun F =>
    (∀ k ∈ F, k + 2 ∉ F) ∧ (∀ k ∈ F, Even k → k + 1 ∉ F)

private theorem mem_legalStarts {m : ℕ} {F : Finset ℕ} : F ∈ legalStarts m ↔
    (∀ k ∈ F, k < 2 * m) ∧ (∀ k ∈ F, k + 2 ∉ F) ∧ (∀ k ∈ F, Even k → k + 1 ∉ F) := by
  simp only [legalStarts, mem_filter, mem_powerset, Finset.subset_iff, mem_range]

private theorem noFreeBifenceTilingSum_eq_sum {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    noFreeBifenceTilingSum a b n = ∑ F ∈ legalStarts (n - 1), fenceTilingWeight a b n F := by
  have h : 2 * n - 2 = 2 * (n - 1) := by omega
  simp only [noFreeBifenceTilingSum, fenceTilings, filter_filter, legalStarts, h]

-- Truncating a board whose last start column is empty keeps exactly its legal starts.
private theorem filter_emptyColumn (m : ℕ) :
    (legalStarts (m + 1)).filter (fun F => 2 * m ∉ F ∧ 2 * m + 1 ∉ F) = legalStarts m := by
  ext F
  rw [mem_filter, mem_legalStarts, mem_legalStarts]
  constructor
  · rintro ⟨⟨hbound, hgap, hfree⟩, hl, hr⟩
    refine ⟨fun k hk => ?_, hgap, hfree⟩
    have := hbound k hk
    by_contra! h
    obtain rfl | rfl : k = 2 * m ∨ k = 2 * m + 1 := by omega
    · exact hl hk
    · exact hr hk
  · rintro ⟨hbound, hgap, hfree⟩
    exact ⟨⟨fun k hk => by have := hbound k hk; omega, hgap, hfree⟩,
      fun hk => by have := hbound _ hk; omega, fun hk => by have := hbound _ hk; omega⟩

-- Inserting a start in the new column only needs a vacancy on the same side of
-- the preceding column. For the first column the preceding set is empty.
private theorem insert_mem_legalStarts {m p : ℕ} {F : Finset ℕ} (hp : p < 2)
    (hF : F ∈ legalStarts m) (hprev : 2 * m + p - 2 ∉ F) :
    insert (2 * m + p) F ∈ legalStarts (m + 1) := by
  obtain ⟨hb, hg, hf⟩ := mem_legalStarts.mp hF
  refine mem_legalStarts.mpr ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · omega
    · have := hb k hk
      omega
  · intro k hk hnext
    rcases mem_insert.mp hk with rfl | hk
    · rcases mem_insert.mp hnext with heq | hnext
      · omega
      · have := hb _ hnext
        omega
    · rcases mem_insert.mp hnext with heq | hnext
      · exact hprev (by rwa [show 2 * m + p - 2 = k by omega])
      · exact hg k hk hnext
  · intro k hk he hnext
    rcases mem_insert.mp hk with rfl | hk
    · rcases mem_insert.mp hnext with heq | hnext
      · omega
      · have := hb _ hnext
        omega
    · rcases mem_insert.mp hnext with heq | hnext
      · have := hb k hk
        rw [Nat.even_iff] at he
        omega
      · exact hf k hk he hnext

private theorem filter_occupiedColumn (m p : ℕ) (hp : p < 2) :
    (legalStarts (m + 1)).filter (fun F => 2 * m + p ∈ F) =
      ((legalStarts m).filter (fun F => 2 * m + p - 2 ∉ F)).image (insert (2 * m + p)) := by
  ext F
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hF, hn⟩
    obtain ⟨hb, hg, hf⟩ := mem_legalStarts.mp hF
    have hbound (k : ℕ) (hk : k ∈ F.erase (2 * m + p)) : k < 2 * m := by
      obtain ⟨hne, hk⟩ := mem_erase.mp hk
      have := hb k hk
      by_contra! h
      have he : Even (2 * m) := by rw [Nat.even_iff]; omega
      obtain rfl | rfl : k = 2 * m ∨ k = 2 * m + 1 := by omega
      · have hp' : p = 1 := by omega
        exact hf _ hk he (by simpa [hp'] using hn)
      · have hp' : p = 0 := by omega
        exact hf _ (by simpa [hp'] using hn) he hk
    refine ⟨F.erase (2 * m + p), ⟨mem_legalStarts.mpr ⟨hbound, ?_, ?_⟩, ?_⟩, insert_erase hn⟩
    · exact fun k hk h => hg k (mem_of_mem_erase hk) (mem_of_mem_erase h)
    · exact fun k hk he h => hf k (mem_of_mem_erase hk) he (mem_of_mem_erase h)
    · intro hk
      have := hbound _ hk
      have hk' : 2 * m + p - 2 + 2 = 2 * m + p := by omega
      exact hg _ (mem_of_mem_erase hk) (hk'.symm ▸ hn)
  · rintro ⟨G, ⟨hG, hprev⟩, rfl⟩
    exact ⟨insert_mem_legalStarts hp hG hprev, mem_insert_self _ _⟩

private def activitySum {R : Type*} [CommSemiring R] (x : R) (m : ℕ) : R :=
  ∑ F ∈ legalStarts m, x ^ F.card

private theorem sum_occupiedColumn {R : Type*} [CommSemiring R] (x : R) (m p : ℕ) (hp : p < 2) :
    ∑ F ∈ (legalStarts (m + 1)).filter (fun F => 2 * m + p ∈ F), x ^ F.card =
      x * ∑ F ∈ (legalStarts m).filter (fun F => 2 * m + p - 2 ∉ F), x ^ F.card := by
  have fresh (F : Finset ℕ) (hF : F ∈ (legalStarts m).filter
      (fun F => 2 * m + p - 2 ∉ F)) : 2 * m + p ∉ F := by
    intro h
    have := (mem_legalStarts.mp (mem_filter.mp hF).1).1 _ h
    omega
  rw [filter_occupiedColumn m p hp, sum_image, mul_sum]
  · apply sum_congr rfl
    intro F hF
    rw [card_insert_of_notMem (fresh F hF), pow_succ', mul_comm]
  · intro F hF G hG h
    simpa only [erase_insert (fresh F hF), erase_insert (fresh G hG)] using
      congrArg (fun S : Finset ℕ => S.erase (2 * m + p)) h

private theorem activitySum_rec {R : Type*} [CommSemiring R] (x : R) (m : ℕ) :
    activitySum x (m + 2) = (1 + x) * activitySum x (m + 1) + x * activitySum x m := by
  have exclusive (t : ℕ) (F : Finset ℕ) (hF : F ∈ legalStarts (t + 1)) :
      2 * t ∈ F → 2 * t + 1 ∉ F :=
    fun h => (mem_legalStarts.mp hF).2.2 _ h (by rw [Nat.even_iff]; omega)
  have partition (t : ℕ) : activitySum x (t + 1) = activitySum x t +
      (∑ F ∈ (legalStarts (t + 1)).filter (fun F => 2 * t ∈ F), x ^ F.card) +
      ∑ F ∈ (legalStarts (t + 1)).filter (fun F => 2 * t + 1 ∈ F), x ^ F.card := by
    unfold activitySum
    rw [← filter_emptyColumn t, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro F hF
    by_cases hl : 2 * t ∈ F
    · simp [hl, exclusive t F hF hl]
    · by_cases hr : 2 * t + 1 ∈ F <;> simp [hl, hr]
  have vacancies :
      (∑ F ∈ (legalStarts (m + 1)).filter (fun F => 2 * m ∉ F), x ^ F.card) +
        (∑ F ∈ (legalStarts (m + 1)).filter (fun F => 2 * m + 1 ∉ F), x ^ F.card) =
      activitySum x (m + 1) + activitySum x m := by
    unfold activitySum
    rw [← filter_emptyColumn m, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro F hF
    by_cases hl : 2 * m ∈ F
    · simp [hl, exclusive m F hF hl]
    · by_cases hr : 2 * m + 1 ∈ F <;> simp [hl, hr]
  rw [partition (m + 1)]
  rw [← Nat.add_zero (2 * (m + 1)), sum_occupiedColumn x (m + 1) 0 (by omega),
    sum_occupiedColumn x (m + 1) 1 (by omega),
    show 2 * (m + 1) + 0 - 2 = 2 * m by omega,
    show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, add_assoc, ← mul_add, vacancies]
  ring

private theorem fenceTilingWeight_empty_succ {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    fenceTilingWeight a b (n + 1) ∅ =
      fenceTilingWeight a b n ∅ * (if n % 2 = 0 then a else b) ^ 2 := by
  simp only [fenceTilingWeight, image_empty, union_empty, sdiff_empty]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, prod_range_succ, prod_range_succ,
    show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega, pow_two, mul_assoc]

private theorem noFreeBifenceTilingSum_eq_activity {K : Type*} [Field K] {a b : K}
    (hab : a * b ≠ 0) (n : ℕ) :
    noFreeBifenceTilingSum a b n = fenceTilingWeight a b n ∅ * activitySum (a * b)⁻¹ (n - 1) := by
  rw [noFreeBifenceTilingSum_eq_sum, activitySum, mul_sum]
  apply sum_congr rfl
  intro F hF
  have htiling : F ∈ fenceTilings n := by
    have h := mem_legalStarts.mp hF
    simp only [fenceTilings, mem_filter, mem_powerset, Finset.subset_iff, mem_range]
    exact ⟨fun k hk => by have := h.1 k hk; omega, h.2.1⟩
  rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hab)]
  exact fenceTilingWeight_mul_pow_card_eq_empty a b htiling

-- The uncovered half-cells of a given set of starts can be enumerated on a small board.
private theorem smallWeight {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) (F U : Finset ℕ)
    (h : range (2 * n) \ (F ∪ F.image (· + 2)) = U) :
    fenceTilingWeight a b n F = ∏ k ∈ U, if k / 2 % 2 = 0 then a else b := by
  rw [fenceTilingWeight, h]

/-- **Two-cell tilings with no free bifence.** For weights $a,b$ in a commutative semiring,
the weighted count $R_2$ of two-cell tilings by half-squares and $(1/2,1/2)$-fences with no free
bifence is $a^2 b^2 + 2ab$. A half-square weighs $a$ in an odd cell and $b$ in an even cell,
numbering cells from $1$. There is one all-half-square tiling and two one-fence tilings. -/
public theorem noFreeBifenceTilingSum_two {R : Type*} [CommSemiring R] (a b : R) :
    noFreeBifenceTilingSum a b 2 = a ^ 2 * b ^ 2 + 2 * (a * b) := by
  have h : legalStarts 1 = {∅, {0}, {1}} := by decide
  rw [noFreeBifenceTilingSum_eq_sum, show 2 - 1 = 1 by decide, h]
  simp (disch := decide) only [sum_insert, sum_singleton]
  rw [smallWeight a b 2 ∅ {0, 1, 2, 3} (by decide),
    smallWeight a b 2 {0} {1, 3} (by decide), smallWeight a b 2 {1} {0, 2} (by decide)]
  simp (disch := decide) only [prod_insert, prod_singleton, ite_eq_left, ite_eq_right]
  ring

/-- **Three-cell tilings with no free bifence.** For weights $a,b$ in a commutative semiring,
the weighted count $R_3$ of three-cell tilings by half-squares and $(1/2,1/2)$-fences with no free
bifence is $a^4 b^2 + 4a^3b + 2a^2$. A half-square weighs $a$ in an odd cell and $b$ in an even
cell, numbering cells from $1$. One all-half-square tiling, four one-fence tilings, and two
two-fence tilings contribute the three terms, respectively. -/
public theorem noFreeBifenceTilingSum_three {R : Type*} [CommSemiring R] (a b : R) :
    noFreeBifenceTilingSum a b 3 = a ^ 4 * b ^ 2 + 4 * (a ^ 3 * b) + 2 * a ^ 2 := by
  have h : legalStarts 2 = {∅, {0}, {1}, {2}, {3}, {0, 3}, {1, 2}} := by decide
  rw [noFreeBifenceTilingSum_eq_sum, show 3 - 1 = 2 by decide, h]
  simp (disch := decide) only [sum_insert, sum_singleton]
  rw [smallWeight a b 3 ∅ {0, 1, 2, 3, 4, 5} (by decide),
    smallWeight a b 3 {0} {1, 3, 4, 5} (by decide),
    smallWeight a b 3 {1} {0, 2, 4, 5} (by decide),
    smallWeight a b 3 {2} {0, 1, 3, 5} (by decide),
    smallWeight a b 3 {3} {0, 1, 2, 4} (by decide),
    smallWeight a b 3 {0, 3} {1, 4} (by decide),
    smallWeight a b 3 {1, 2} {0, 5} (by decide)]
  simp (disch := decide) only [prod_insert, prod_singleton, ite_eq_left, ite_eq_right]
  ring

/-- **Recurrence for weighted tilings with no free bifence.** Let $a$ and $b$ be nonzero elements
of a field, and let $R_n$ be the weighted number of tilings of an $n$-board by half-squares and
$(1/2, 1/2)$-fences with no free bifence, where a half-square has weight $a$ in an odd cell and
$b$ in an even cell (cells numbered $1, \dots, n$). For every $n \ge 2$,
$$R_n = \frac{b}{a}(ab + 1) R_{n-1} + ab\, R_{n-2}$$
if $n$ is even, and
$$R_n = \frac{a}{b}(ab + 1) R_{n-1} + ab\, R_{n-2}$$
if $n$ is odd.

The initial values are $R_0 = 1$ and $R_1 = a^2$.

Source: Nassima Belaggoun and Hacène Belbachir, *Combinatorial Identities for the Bi-Periodic
Fibonacci Numbers Squared*, The Fibonacci Quarterly 62 (2024), Article belaggoun01132024,
Lemma 3.13 (`fq-2024-belaggoun01132024-lem-3.13`). -/
public theorem noFreeBifenceTilingSum_rec {K : Type*} [Field K] {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    noFreeBifenceTilingSum a b n =
      (if Even n then b / a else a / b) * (a * b + 1) * noFreeBifenceTilingSum a b (n - 1) +
        a * b * noFreeBifenceTilingSum a b (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  cases m with
  | zero =>
    rw [show (0 + 2 : ℕ) = 2 by decide, noFreeBifenceTilingSum_two]
    simp only [ite_eq_left (show Even 2 by decide), show 2 - 1 = 1 by decide,
      show 2 - 2 = 0 by decide, noFreeBifenceTilingSum_one, noFreeBifenceTilingSum_zero]
    field_simp
    ring
  | succ k =>
    change noFreeBifenceTilingSum a b (k + 3) =
      (if Even (k + 3) then b / a else a / b) * (a * b + 1) *
        noFreeBifenceTilingSum a b (k + 3 - 1) + a * b * noFreeBifenceTilingSum a b (k + 3 - 2)
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      noFreeBifenceTilingSum_eq_activity hab (k + 3),
      noFreeBifenceTilingSum_eq_activity hab (k + 2),
      noFreeBifenceTilingSum_eq_activity hab (k + 1),
      show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 1 - 1 = k by omega, activitySum_rec,
      fenceTilingWeight_empty_succ a b (k + 2), fenceTilingWeight_empty_succ a b (k + 1)]
    by_cases he : Even (k + 3)
    · have h := Nat.even_iff.mp he
      simp only [ite_eq_left he, ite_eq_right (show (k + 2) % 2 ≠ 0 by omega),
        ite_eq_left (show (k + 1) % 2 = 0 by omega)]
      field_simp
    · have h := mt Nat.even_iff.mpr he
      simp only [ite_eq_right he, ite_eq_left (show (k + 2) % 2 = 0 by omega),
        ite_eq_right (show (k + 1) % 2 ≠ 0 by omega)]
      field_simp

end MetaMathlibExt
