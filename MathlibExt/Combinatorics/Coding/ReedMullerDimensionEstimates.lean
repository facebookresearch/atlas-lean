/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
# Counting bounded exponent vectors

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Proposition 9.4.5, pp. 182–184. The book bounds the exponent
count and gives a polynomial comparison with universal constants. Here the half-integer bounds
are expressed without rounding and the comparison uses different constants.
-/

namespace MathlibExt.Combinatorics.Coding

open Finset

/-- **Bounded exponent count.** For natural $q,m,r$, count the $m$-tuples of exponents
with natural entries less than $q$ and sum at most $r$. An entry is represented by `Fin q`.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, (9.5), p. 181 and Proposition 9.4.5, p. 182. -/
@[expose] public def boundedExponentCount (q m r : ℕ) : ℕ :=
  #{a : Fin m → Fin q | ∑ i, (a i).val ≤ r}

private lemma slack_card (m r : ℕ) :
    ((univ : Finset (Fin (m + 1))).piAntidiag r).card = (m + r).choose r := by
  rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin, show m + 1 + r - 1 = m + r by omega]

private lemma upper (q m r : ℕ) :
    boundedExponentCount q m r ≤ min (q ^ m) ((m + r).choose r) := by
  apply le_min
  · simpa only [boundedExponentCount, card_univ, Fintype.card_fun, Fintype.card_fin] using
      card_filter_le univ (fun a : Fin m → Fin q ↦ ∑ i, (a i).val ≤ r)
  · let f (a : Fin m → Fin q) : Fin (m + 1) → ℕ :=
      Fin.cons (r - ∑ i, (a i).val) (fun i ↦ (a i).val)
    have h := card_le_card_of_injOn (t := (univ : Finset (Fin (m + 1))).piAntidiag r)
      (s := {a : Fin m → Fin q | ∑ i, (a i).val ≤ r}) f (by
        intro a ha
        have hr := (mem_filter.mp ha).2
        simp [f, Fin.sum_univ_succ, Nat.sub_add_cancel hr]) (by
        intro a _ b _ hab
        exact funext fun i ↦ Fin.ext (by simpa [f] using congrFun hab i.succ))
    exact h.trans_eq (slack_card m r)

-- Reflection exchanges the vectors above the cut with a subset of the complementary cut.
private lemma box_split (q m r : ℕ) : q ^ m ≤ boundedExponentCount q m r +
    boundedExponentCount q m (m * (q - 1) - r) := by
  let deg (a : Fin m → Fin q) := ∑ i, (a i).val
  let flip (a : Fin m → Fin q) (i : Fin m) := (a i).rev
  have hs (a : Fin m → Fin q) : deg (flip a) + deg a = m * (q - 1) := by
    simp only [deg, ← sum_add_distrib]
    have he (i : Fin m) : (flip a i).val + (a i).val = q - 1 := by
      simp only [flip, Fin.val_rev]; have := (a i).isLt; omega
    simp [he]
  have hle := card_le_card_of_injOn (s := {a : Fin m → Fin q | ¬ deg a ≤ r})
    (t := {a : Fin m → Fin q | deg a ≤ m * (q - 1) - r}) flip (by
      intro a ha
      have hh := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _, by have := hs a; omega⟩) (by
      intro a _ b _ hab
      funext i
      simpa [flip] using congrArg Fin.rev (congrFun hab i))
  have hcard := card_filter_add_card_filter_not (s := univ) (fun a ↦ deg a ≤ r)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard.symm.le.trans (Nat.add_le_add_left hle _)

private lemma high_half {q m r : ℕ} (hr : m * (q - 1) ≤ 2 * r) :
    q ^ m ≤ 2 * boundedExponentCount q m r := by
  have hmono : boundedExponentCount q m (m * (q - 1) - r) ≤ boundedExponentCount q m r :=
    card_le_card fun a ha ↦ mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp ha).2.trans (show m * (q - 1) - r ≤ r by omega)⟩
  have := box_split q m r
  omega

private lemma count_mono_base {q Q : ℕ} (hq : q ≤ Q) (m r : ℕ) :
    boundedExponentCount q m r ≤ boundedExponentCount Q m r := by
  apply card_le_card_of_injOn (fun a i ↦ Fin.castLE hq (a i))
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  · intro a _ b _ hab
    exact funext fun i ↦ Fin.castLE_injective hq (congrFun hab i)

private lemma choose_le_count {q : ℕ} (hq : 2 ≤ q) (m r : ℕ) :
    m.choose r ≤ boundedExponentCount q m r := by
  let f (s : Finset (Fin m)) (i : Fin m) : Fin q :=
    ⟨if i ∈ s then 1 else 0, by split <;> omega⟩
  rw [show m.choose r = ((univ : Finset (Fin m)).powersetCard r).card by simp]
  unfold boundedExponentCount
  apply card_le_card_of_injOn f
  · intro s hs
    have h := (mem_powersetCard.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _, by simp [f, h]⟩
  · intro s _ t _ he
    ext i
    have hh := congrArg Fin.val (congrFun he i)
    by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp_all [f]

/-- **Upper and lower estimates for bounded exponent vectors.** Take an alphabet of integer size
$q≥2$, a positive dimension $m$
and $r≥0$, let $K$ count the vectors in $\{0,\ldots,q-1\}^m$ of sum at most $r$, and
write $U(t)=\min(q^m,\binom{m+t}{t})$. Then $K≤U(r)$. When $2r≥m(q-1)$, both $q^m/2$
and $\max(0,q^m-U(\max(0,m(q-1)-r)))$ are lower bounds on $K$. When $2r<m(q-1)$, the lower
bounds are $\binom mr$ and $\lfloor(2r+m)/m\rfloor^m/2$. The halves in the statement
are expressed by doubling $K$, so no rounding weakens them.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Proposition 9.4.5, pp. 182–184 (bounds on the count). -/
public theorem boundedExponentCount_estimates {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (r : ℕ) :
    let K := boundedExponentCount q m r
    let U := fun t ↦ min (q ^ m) ((m + t).choose t)
    K ≤ U r ∧ (m * (q - 1) ≤ 2 * r → q ^ m ≤ 2 * K ∧ q ^ m - U (m * (q - 1) - r) ≤ K) ∧
      (2 * r < m * (q - 1) → m.choose r ≤ K ∧ ((2 * r + m) / m) ^ m ≤ 2 * K) := by
  intro K U
  refine ⟨upper .., fun h ↦ ⟨high_half h, ?_⟩, fun h ↦ ⟨choose_le_count hq m r, ?_⟩⟩
  · have := box_split q m r
    have := upper q m (m * (q - 1) - r)
    dsimp [K, U]; omega
  · rw [Nat.add_div_right _ hm]
    have hbase : 2 * r / m + 1 ≤ q := by
      have := (Nat.div_lt_iff_lt_mul hm).mpr ((Nat.mul_comm m (q - 1)) ▸ h)
      omega
    have hhalf : m * ((2 * r / m + 1) - 1) ≤ 2 * r := by simp [Nat.mul_div_le]
    exact (high_half hhalf).trans (Nat.mul_le_mul_left 2 (count_mono_base hbase m r))

-- For r at most half the dimension, Vandermonde's identity controls all small binomials
-- by the last one. The central binomial dominates the sum of the rth row of Pascal's triangle.
private lemma choose_small {m r : ℕ} (h : 2 * r ≤ m) :
    (m + r).choose r ≤ (m.choose r) ^ 2 := by
  have hstep (i : ℕ) (hi : i ≤ r) : m.choose i ≤ m.choose r := by
    induction hi using Nat.decreasingInduction with
    | self => rfl
    | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
  have hpow : 2 ^ r ≤ m.choose r := calc
    _ = ∑ j ∈ range (r + 1), r.choose j := (Nat.sum_range_choose r).symm
    _ ≤ ∑ j ∈ range (r + 1), (r.choose j) ^ 2 := sum_le_sum fun j _ ↦ Nat.le_self_pow (by decide) _
    _ = (2 * r).choose r := Nat.sum_range_choose_sq r
    _ ≤ _ := Nat.choose_le_choose r h
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ i ∈ range (r + 1), m.choose r * r.choose i := by
      refine sum_le_sum fun i hi ↦ ?_
      have hir := mem_range_succ_iff.mp hi
      rw [Nat.choose_symm hir]
      exact Nat.mul_le_mul_right _ (hstep i hir)
    _ = m.choose r * 2 ^ r := by rw [← mul_sum, Nat.sum_range_choose]
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ hpow

-- Encode m exponents by their quotients and remainders modulo s. If r ≤ m*s, the quotient
-- tuple has sum at most m, so it has at most (2m choose m) possibilities.
private lemma choose_block_bound {m r s : ℕ} (hs : 0 < s) (hr : r ≤ m * s) :
    (m + r).choose r ≤ (2 * m).choose m * s ^ m := by
  let T (k : ℕ) := (univ : Finset (Fin (m + 1))).piAntidiag k
  let quo (a : Fin (m + 1) → ℕ) (i : Fin m) := a i.succ / s
  let rem (a : Fin (m + 1) → ℕ) (i : Fin m) : Fin s := ⟨a i.succ % s, Nat.mod_lt _ hs⟩
  let pack (a : Fin (m + 1) → ℕ) : (Fin (m + 1) → ℕ) × (Fin m → Fin s) :=
    (Fin.cons (m - ∑ i, quo a i) (quo a), rem a)
  have hsum (a) (ha : a ∈ T r) : a 0 + ∑ i : Fin m, a i.succ = r := by
    simpa only [← Fin.sum_univ_succ] using (mem_piAntidiag.mp ha).1
  have hcount := card_le_card_of_injOn (s := T r) (t := T m ×ˢ (univ : Finset (Fin m → Fin s)))
    pack (by
      intro a ha
      have hq : (∑ i, quo a i) ≤ m := by
        apply Nat.le_of_mul_le_mul_left (c := s) _ hs
        rw [mul_sum, Nat.mul_comm s m]
        exact (sum_le_sum fun i _ ↦ Nat.mul_div_le (a i.succ) s).trans
          (by have := hsum a ha; omega)
      exact mem_product.mpr ⟨mem_piAntidiag.mpr ⟨by simp [pack, Fin.sum_univ_succ, hq],
        fun _ _ ↦ mem_univ _⟩, mem_univ _⟩) (by
      intro a ha b hb he
      have htail (i : Fin m) : a i.succ = b i.succ := by
        have hquot : a i.succ / s = b i.succ / s := by
          simpa [pack, quo] using congrFun (congrArg Prod.fst he) i.succ
        have hrem : a i.succ % s = b i.succ % s :=
          congrArg Fin.val (congrFun (congrArg Prod.snd he) i)
        rw [← Nat.div_add_mod (a i.succ) s, ← Nat.div_add_mod (b i.succ) s, hquot, hrem]
      funext i
      cases i using Fin.cases with
      | zero =>
        have hh := hsum a ha
        simp_rw [htail] at hh
        have := hsum b hb
        omega
      | succ i => exact htail i)
  simpa only [T, card_product, slack_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    two_mul] using hcount

/-- **Polynomial comparison of the explicit exponent-count bounds.** Take an alphabet of integer
size $q≥2$, a positive dimension $m$
and $r≥0$, let $K$ count the exponent tuples of length $m$, entries below $q$, and sum at most
$r$. Put $U(t)=\min(q^m,\binom{m+t}{t})$. Define $B$, twice the lower estimate, as
$\max(q^m,2\max(0,q^m-U(\max(0,m(q-1)-r))))$ if $2r≥m(q-1)$, and as
$\max(2\binom mr,\lfloor(2r+m)/m\rfloor^m)$ otherwise. For the half-integer $L=B/2$ the three
bounds are $L≤K≤U(r)≤8L^3$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §9.4, Proposition 9.4.5, pp. 182–184, gives a comparison with
constants $c_1<3.1$, $c_2<8.2$ sufficient. Here the proved inequality is $U\le8L^3$ for the
displayed lower estimate $L$; this does not establish the printed pair of constants. -/
public theorem boundedExponentBounds_polynomial {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (r : ℕ) :
    let U := fun t ↦ min (q ^ m) ((m + t).choose t)
    let B := if m * (q - 1) ≤ 2 * r then max (q ^ m) (2 * (q ^ m - U (m * (q - 1) - r)))
      else max (2 * m.choose r) (((2 * r + m) / m) ^ m)
    B ≤ 2 * boundedExponentCount q m r ∧ boundedExponentCount q m r ≤ U r ∧ U r ≤ B ^ 3 := by
  intro U B
  obtain ⟨hu, hhi, hlo⟩ := boundedExponentCount_estimates hq hm r
  refine ⟨?_, hu, ?_⟩
  · by_cases h : m * (q - 1) ≤ 2 * r
    · rw [show B = max (q ^ m) (2 * (q ^ m - U (m * (q - 1) - r))) from ite_eq_left h]
      exact max_le (hhi h).1 (Nat.mul_le_mul_left 2 (hhi h).2)
    · have he := hlo (Nat.lt_of_not_ge h)
      simpa only [B, ite_eq_right h, max_le_iff] using And.intro (Nat.mul_le_mul_left 2 he.1) he.2
  by_cases h : m * (q - 1) ≤ 2 * r
  · exact (min_le_left ..).trans ((le_max_left ..).trans (by
      simpa only [B, ite_eq_left h] using Nat.le_self_pow (by decide : 3 ≠ 0) B))
  · let s := (2 * r + m) / m
    have hbase : B = max (2 * m.choose r) (s ^ m) := ite_eq_right h
    rw [hbase]
    apply (min_le_right ..).trans
    by_cases half : 2 * r ≤ m
    · have hle : m.choose r ≤ max (2 * m.choose r) (s ^ m) :=
        le_trans (by omega) (le_max_left ..)
      exact (choose_small half).trans ((Nat.pow_le_pow_left hle 2).trans
        (Nat.pow_le_pow_right (by have := Nat.choose_pos (show r ≤ m by omega); omega) (by decide)))
    · have hs : 2 ≤ s := by
        rw [show s = 2 * r / m + 1 from Nat.add_div_right _ hm]
        have := (Nat.le_div_iff_mul_le hm).mpr (show 1 * m ≤ 2 * r by omega)
        omega
      have hr : r ≤ m * s := by
        rw [show s = 2 * r / m + 1 from Nat.add_div_right _ hm]
        have := Nat.lt_mul_div_succ (2 * r) hm
        omega
      have hcoef : 2 ^ (2 * m) ≤ (s ^ 2) ^ m := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hs _) _
      calc (m + r).choose r ≤ (2 * m).choose m * s ^ m := choose_block_bound (by omega) hr
           _ ≤ (s ^ 2) ^ m * s ^ m :=
             Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow ..).trans hcoef)
           _ = (s ^ m) ^ 3 := by rw [← mul_pow]; ring
           _ ≤ _ := Nat.pow_le_pow_left (le_max_right ..) _

end MathlibExt.Combinatorics.Coding
