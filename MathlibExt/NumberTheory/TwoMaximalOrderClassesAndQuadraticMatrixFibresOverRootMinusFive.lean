/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
import Mathlib

/-! # Maximal-order classes and quadratic matrix fibres -/

namespace MetaMathlibExt
open Finset
private def Red (a b c : ℤ) :=
  0 < a ∧
    |b| ≤ a ∧
      a ≤ c ∧ b ^ 2 - 4 * a * c = -20 ∧ ((|b| = a ∨ a = c) → 0 ≤ b) ∧ a.gcd (b.gcd c) = 1

private theorem reduce (a b c : ℤ) :
    Red a b c ↔ (a, b, c) = (1, 0, 5) ∨ (a, b, c) = (2, 2, 3) := by
  constructor
  · rintro ⟨ha, hb, hc, eq, sign, _⟩; obtain ⟨bl, bu⟩ := abs_le.mp hb;
    have b2 : b ^ 2 ≤ a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr bu) (show 0 ≤ a + b by omega)]
    have small : a ≤ 2 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc), sq_nonneg (a - 3)]
    interval_cases a <;> interval_cases b <;> norm_num at * <;> omega
  · rintro (e | e) <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
        unfold Red <;>
      decide

private def redset : Set (ℤ × ℤ × ℤ) :=
  {v | Red v.1 v.2.1 v.2.2}

private theorem twoClasses : Nat.card redset = 2 := by
  have e : redset = ({(1, 0, 5), (2, 2, 3)} : Finset (ℤ × ℤ × ℤ)) := by
    ext v
    rcases v with ⟨a, b, c⟩; simpa [redset] using reduce a b c
  rw [e]; simp

private theorem squareIdeal (a b : ℤ) :
    (2 ∣ a ∧ 2 ∣ b) ↔ ∃ i j k : ℤ, a = 4 * i + 2 * j - 4 * k ∧ b = 2 * j + 2 * k := by
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact ⟨2 * (x - y), y - (x - y), x - y, by ring, by ring⟩
  · rintro ⟨i, j, k, rfl, rfl⟩; exact ⟨⟨2 * i + j - 2 * k, by ring⟩, ⟨j + k, by ring⟩⟩

private theorem noNorm (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 2 := by
  intro e
  have h := congrArg (fun z : ℤ ↦ (z : ZMod 5)) e
  push_cast at h
  have z : (5 : ZMod 5) = 0 := by decide
  rw [z, zero_mul, add_zero] at h
  exact (by decide +kernel : ∀ a : ZMod 5, a ^ 2 ≠ 2) _ h

private def count {K : Type*} [Field K] [Fintype K] [DecidableEq K] (d : K) :=
  ∑ a : K, ∑ b : K, (univ.filter (fun c : K ↦ a * (d - a) - b * c = -1)).card

private theorem fibres {K : Type*} [Field K] [Fintype K] [DecidableEq K] (d : K) :
    count d =
      Fintype.card K *
        (Fintype.card K - 1 + (univ.filter (fun a : K ↦ a ^ 2 - d * a - 1 = 0)).card) := by
  let k (a : K) := 1 + a * (d - a)
  have cell (a b : K) :
    (univ.filter (fun c : K ↦ a * (d - a) - b * c = -1)).card =
      if b = 0 then (if k a = 0 then Fintype.card K else 0) else 1 := by
    have h (c : K) : a * (d - a) - b * c = -1 ↔ b * c = k a := by
      unfold k
      constructor <;> intro h <;> linear_combination -h
    simp_rw [h]; by_cases z : b = 0
    · subst b; simp [eq_comm (a := 0) (b := k a)]; split_ifs <;> simp_all
    · rw [ite_eq_right z];
      have f : univ.filter (fun c : K ↦ b * c = k a) = {k a / b} := by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_singleton];
        rw [eq_div_iff z, mul_comm c b]
      rw [f, card_singleton]
  have rowc (a : K) :
    (∑ b : K, (univ.filter (fun c : K ↦ a * (d - a) - b * c = -1)).card) =
      Fintype.card K - 1 + (if a ^ 2 - d * a - 1 = 0 then Fintype.card K else 0) := by
    simp_rw [cell]; rw [sum_ite];
    simp only [filter_eq', mem_univ, ite_true, filter_ne', sum_const, nsmul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ _), card_univ];
    rw [add_comm];
    have eq : k a = 0 ↔ a ^ 2 - d * a - 1 = 0 := by
      unfold k
      constructor <;> intro e <;> linear_combination -e
    simp [eq]
  unfold count; simp_rw [rowc]; rw [sum_add_distrib, ← sum_filter];
  simp [Nat.mul_add, mul_comm]

private def ps : Fin 11 → ℕ :=
  ![3, 7, 23, 29, 41, 43, 47, 61, 67, 83, 89]

private def res : Fin 11 → ℕ :=
  ![6, 42, 506, 870, 1722, 1806, 2162, 3782, 4422, 6806, 8010]

private theorem primeList :
    ∀ p ∈ Icc 3 97,
      (p.Prime ∧ p ≠ 5 ∧ ∃ v ∈ range p, (v * v + 5) % p = 0) ↔ ∃ i : Fin 11, p = ps i :=
  by decide +kernel

private theorem pprime : ∀ i : Fin 11, (ps i).Prime := by decide +kernel

private theorem numeric (i : Fin 11) :
    letI : Fact (ps i).Prime := ⟨pprime i⟩;
    ∀ d : ZMod (ps i),
      d ^ 2 = -5 →
        (ps i) *
              ((ps i) - 1 +
                (univ.filter (fun a : ZMod (ps i) ↦ a ^ 2 - d * a - 1 = 0)).card) =
            res i ∧
          (univ.filter (fun a : ZMod (ps i) ↦ a ^ 2 - d * a - 1 = 0)).card =
            (if ps i ∈ ({ 29, 41, 61, 89 } : Finset ℕ) then 2 else 0) :=
  by fin_cases i <;> dsimp [ps, res] <;> decide +kernel

private theorem localCount (i : Fin 11) :
    letI : Fact (ps i).Prime := ⟨pprime i⟩;
    ∀ d : ZMod (ps i),
      d ^ 2 = -5 →
        count d = res i ∧
          ((univ.filter (fun a : ZMod (ps i) ↦ a ^ 2 - d * a - 1 = 0)).card =
            if ps i ∈ ({ 29, 41, 61, 89 } : Finset ℕ) then 2 else 0) := by
  let prime : Fact (ps i).Prime := ⟨pprime i⟩; intro d hd; rw [fibres, ZMod.card]
  exact numeric i d hd

private def norm (x y : ℤ) :=
  x ^ 2 + 5 * y ^ 2

private theorem nprod (u v x y : ℤ) :
    norm u v * norm x y = norm (u * x - 5 * v * y) (u * y + v * x) := by unfold norm; ring

private theorem nonprincipal (u v : ℤ) :
    ¬∀ a b : ℤ, 2 ∣ a - b ↔ ∃ x y : ℤ, a = u * x - 5 * v * y ∧ b = u * y + v * x := by
  intro h; have par : 2 ∣ u - v := (h u v).mpr ⟨1, 0, by ring, by ring⟩
  have dvs (a b : ℤ) (hb : 2 ∣ a - b) : norm u v ∣ norm a b := by
    obtain ⟨x, y, rfl, rfl⟩ := (h a b).mp hb; exact ⟨norm x y, (nprod u v x y).symm⟩
  have four : norm u v ∣ 4 := dvs 2 0 (by
  decide)
  have six : norm u v ∣ 6 := dvs 1 1 (by decide)
  have two : norm u v ∣ 2 := dvd_sub six four
  obtain ⟨k, hk⟩ := par; have ue : u = v + 2 * k := by omega
  have even : 2 ∣ norm u v :=
    ⟨3 * v ^ 2 + 2 * k * v + 2 * k ^ 2, by unfold norm; rw [ue]; ring⟩
  have l : 0 ≤ norm u v := by unfold norm; positivity
  have up : norm u v ≤ 2 := Int.le_of_dvd (by decide) two
  have nz : norm u v ≠ 0 := by intro z; rw [z] at two; norm_num at two
  have eq : norm u v = 2 := by omega
  exact noNorm u v eq

private def pairs : Fin 4 → ℕ × ℕ :=
  ![(3, 2), (6, 1), (4, 3), (3, 4)]

private def fourp : Fin 4 → ℕ :=
  ![29, 41, 61, 89]

private theorem reps (i : Fin 11) :
    (∃ a b : ℕ, a ^ 2 + 5 * b ^ 2 = ps i) ↔ ps i ∈ ({ 29, 41, 61, 89 } : Finset ℕ) := by
  constructor
  · rintro ⟨a, b, h⟩; have hi : ps i ≤ 97 := (by decide +kernel : ∀ j : Fin 11, ps j ≤ 97) i
    have ha : a < 10 := by
      by_contra! t; have e : 100 ≤ a ^ 2 := Nat.pow_le_pow_left t 2
      omega
    have hb : b < 5 := by by_contra! t; have e : 25 ≤ b ^ 2 := Nat.pow_le_pow_left t 2; omega
    exact
      (by decide +kernel :
          ∀ j : Fin 11,
            ∀ x ∈ range 10,
              ∀ y ∈ range 5,
                x ^ 2 + 5 * y ^ 2 = ps j → ps j ∈ ({ 29, 41, 61, 89 } : Finset ℕ))
        i a (mem_range.mpr ha) b (mem_range.mpr hb) h
  · intro h;
    obtain ⟨j, e⟩ :=
      (by decide +kernel :
          ∀ j : Fin 11, ps j ∈ ({ 29, 41, 61, 89 } : Finset ℕ) → ∃ k : Fin 4, ps j = fourp k)
        i h
    exact
      ⟨(pairs j).1, (pairs j).2,
        ((by decide +kernel : ∀ k : Fin 4, (pairs k).1 ^ 2 + 5 * (pairs k).2 ^ 2 = fourp k)
              j).trans
          e.symm⟩

/-- **Two maximal-order classes and quadratic matrix fibres over the square root of minus five**

In $R=\mathbb Z[t]$, $t^2=-5$, the ideal $P=(2,1+t)$ has coefficient condition
$2\mid a-b$ for $a+bt$. Its square is $(2)$, and it is not principal. The reduced
primitive positive forms of discriminant $-20$ are $(1,0,5),(2,2,3)$. Given the
form-to-ideal and split maximal-order class correspondences, the class number is two.
The companion matrix $\begin{pmatrix}0&1\\1&t\end{pmatrix}$ satisfies $X^2-tX-1=0$;
its upper-right coefficient is not in $P$. This alone does not exclude other embeddings.
For either root $d^2=-5$ at an odd unramified split prime $p\le97$, count the matrices
$\begin{pmatrix}a&b\\c&d-a\end{pmatrix}$ of determinant $-1$. There are $p(p-1+r)$,
where $r$ counts the roots of $a^2-da-1$. For $p=3,7,23,29,41,43,47,61,67,83,89$
the counts are $6,42,506,870,1722,1806,2162,3782,4422,6806,8010$. Exactly
$29,41,61,89$ have $r=2$, with respective norm witnesses $(3,2),(6,1),(4,3),(3,4)$.

Source: John Voight, [Quaternion Algebras](https://jvoight.github.io/quat-book.pdf#page=577),
Example 31.1.1, (31.1.2)–(31.1.3), pp. 557–558. -/
public theorem two_maximal_order_classes_and_quadratic_matrix_fibres_over_root_minus_five :
    let forms : Set (ℤ × ℤ × ℤ) :=
      {v |
        let a := v.1;
        let b := v.2.1;
        let c := v.2.2;
        0 < a ∧
          |b| ≤ a ∧
            a ≤ c ∧
              b ^ 2 - 4 * a * c = -20 ∧ ((|b| = a ∨ a = c) → 0 ≤ b) ∧ a.gcd (b.gcd c) = 1}
    let P : Fin 11 → ℕ := ![3, 7, 23, 29, 41, 43, 47, 61, 67, 83, 89]
    let prime : ∀ i : Fin 11, (P i).Prime := by decide +kernel
    (∀ a b : ℤ,
        (2 ∣ a ∧ 2 ∣ b) ↔ ∃ i j k : ℤ, a = 4 * i + 2 * j - 4 * k ∧ b = 2 * j + 2 * k) ∧
      (∀ u v : ℤ,
          ¬∀ a b : ℤ, 2 ∣ a - b ↔ ∃ x y : ℤ, a = u * x - 5 * v * y ∧ b = u * y + v * x) ∧
        (∀ a b c : ℤ, (a, b, c) ∈ forms ↔ (a, b, c) = (1, 0, 5) ∨ (a, b, c) = (2, 2, 3)) ∧
          (∀ (C : Type), (C ≃ forms) → Nat.card C = 2) ∧
            (∀ (K : Type) [Field K] (t : K),
                let m : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, t];
                m * m - t • m - 1 = 0) ∧
              ¬((2 : ℤ) ∣ 1 - 0) ∧
                (∀ p ∈ Icc 3 97,
                    (p.Prime ∧ p ≠ 5 ∧ ∃ v ∈ range p, (v * v + 5) % p = 0) ↔
                      ∃ i : Fin 11, p = P i) ∧
                  (∀ i : Fin 11,
                      letI : Fact (P i).Prime := ⟨prime i⟩;
                      ∀ d : ZMod (P i),
                        d ^ 2 = -5 →
                          (∑ a : ZMod (P i),
                                ∑ b : ZMod (P i),
                                  (univ.filter
                                      (fun c : ZMod (P i) ↦ a * (d - a) - b * c = -1)).card) =
                              P i *
                                (P i - 1 +
                                  (univ.filter
                                      (fun a : ZMod (P i) ↦ a ^ 2 - d * a - 1 = 0)).card) ∧
                            (∑ a : ZMod (P i),
                                  ∑ b : ZMod (P i),
                                    (univ.filter
                                        (fun c : ZMod (P i) ↦
                                          a * (d - a) - b * c = -1)).card) =
                                ![6, 42, 506, 870, 1722, 1806, 2162, 3782, 4422, 6806, 8010]
                                  i ∧
                              (univ.filter
                                    (fun a : ZMod (P i) ↦ a ^ 2 - d * a - 1 = 0)).card =
                                (if P i ∈ ({ 29, 41, 61, 89 } : Finset ℕ) then 2 else 0)) ∧
                    (∀ i : Fin 11,
                        (∃ a b : ℕ, a ^ 2 + 5 * b ^ 2 = P i) ↔
                          P i ∈ ({ 29, 41, 61, 89 } : Finset ℕ)) ∧
                      ∀ j : Fin 4,
                        let v : ℕ × ℕ := ![(3, 2), (6, 1), (4, 3), (3, 4)] j;
                        v.1 ^ 2 + 5 * v.2 ^ 2 = ![29, 41, 61, 89] j := by
  intro F P h;
  refine
    ⟨squareIdeal, nonprincipal, reduce, fun C e ↦ (Nat.card_congr e).trans twoClasses, ?_, by
      decide, primeList, ?_, reps, by decide +kernel⟩
  · intro K inst t m; ext i j; fin_cases i <;> fin_cases j <;> simp [m]
  · intro i; let prime : Fact (P i).Prime := ⟨h i⟩; intro d hd;
    exact ⟨(fibres d).trans (by rw [ZMod.card]), localCount i d hd⟩

end MetaMathlibExt
