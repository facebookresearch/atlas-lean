/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LevelRookPolynomial
public import MathlibExt.Combinatorics.Enumerative.LevelRookZoneProduct
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Zone factorization of level-rook polynomials

The proof uses the two append recurrences for the full polynomial and the
part occupying the current top level, and keeps the last zone's remainder
sum as its second state.

Source: Barrese, Loehr, Remmel and Sagan, *m-Level rook placements*,
J. Combin. Theory Ser. A 124 (2014), Theorem 2.1.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem height_le_last {b : List ℕ} (hb : b.Pairwise (· ≤ ·))
    {a : ℕ} (ha : a ∈ b) : a ≤ b.getD (b.length - 1) 0 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hn : b.length - 1 < b.length := by omega
  rw [b.getD_eq_getElem _ hn]
  rcases (show i ≤ b.length - 1 by omega).eq_or_lt with he | hlt
  · subst i
    rfl
  · exact List.pairwise_iff_getElem.mp hb _ _ _ _ hlt

private theorem polynomial_nil (m : ℕ) (x : ℤ) : levelRookPolynomial m [] x = 1 := by
  simp [levelRookPolynomial, levelRookPlacements, filePlacements, ferrersBoardCells,
    mFallingFactorial, filter_singleton]

private theorem occupied_nil (m l : ℕ) (x : ℤ) :
    levelRookOccupiedPolynomial m [] l x = 0 := by
  simp [levelRookOccupiedPolynomial, levelRookPlacements, filePlacements, ferrersBoardCells,
    filter_singleton]

private theorem product_shape (m : ℕ) (b : List ℕ) (x : ℤ) (hb : 0 < b.length) :
    levelRookZoneProduct m b x = levelRookZonePrefix m b x *
      (x + (b.getD (b.length - 1) 0 / m * m : ℕ) - m * ((b.length - 1 : ℕ) : ℤ) +
        levelRookZoneRemainder m b (b.getD (b.length - 1) 0 / m)) := by
  rw [levelRookZoneProduct_eq_prefix m b x hb]
  congr 1
  simp only [levelRookZoneFactor, show b.length - 1 + 1 = b.length by omega,
    true_or, ite_true]

private theorem product_append_shape (m : ℕ) (b : List ℕ) (h : ℕ) (x : ℤ) :
    levelRookZoneProduct m (b ++ [h]) x = levelRookZonePrefix m (b ++ [h]) x *
      (x + (h / m * m : ℕ) - m * b.length + levelRookZoneRemainder m (b ++ [h]) (h / m)) := by
  have hl : (b ++ [h]).getD b.length 0 = h := by
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel, hl] using
    product_shape m (b ++ [h]) x (by simp)

private theorem remainder_zero_above_last (m : ℕ) (b : List ℕ) (l : ℕ)
    (hb : b.Pairwise (· ≤ ·)) (hlt : b.getD (b.length - 1) 0 / m < l) :
    levelRookZoneRemainder m b l = 0 := by
  unfold levelRookZoneRemainder
  apply sum_eq_zero
  intro i hi
  have hi := mem_range.mp hi
  have hh := height_le_last hb (List.getElem_mem hi)
  have hd := Nat.div_le_div_right (c := m) hh
  have he : b.getD i 0 / m ≠ l := by
    rw [b.getD_eq_getElem _ hi]
    omega
  simp only [ite_eq_right he]

/-- For `m > 0` and a nonempty board with weakly increasing column heights, the m-level rook
polynomial equals the zone product. If the last column has height `h`, the contribution from
placements occupying level `h / m` is that zone's remainder multiplied by the zone product with
the last column's factor omitted. -/
theorem levelRook_zone_invariant (m : ℕ) (hm : 0 < m) (x : ℤ) (b : List ℕ)
    (hb : b.Pairwise (· ≤ ·)) (hne : b ≠ []) :
    levelRookPolynomial m b x = levelRookZoneProduct m b x ∧
      levelRookOccupiedPolynomial m b (b.getD (b.length - 1) 0 / m) x =
        levelRookZonePrefix m b x * levelRookZoneRemainder m b (b.getD (b.length - 1) 0 / m) := by
  induction b using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton b h ih =>
    obtain ⟨hbold, _, hmax⟩ := List.pairwise_append.mp hb
    simp only [List.mem_singleton, forall_eq] at hmax
    have hlast : (b ++ [h]).getD ((b ++ [h]).length - 1) 0 = h := by
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp
    rw [hlast]
    have hp := levelRookPolynomial_append m hm b h hmax x
    have hh := levelRookOccupiedPolynomial_append m hm b h hmax x
    have hd := Nat.div_add_mod h m
    rw [Nat.mul_comm m (h / m)] at hd
    have hd' : (h : ℤ) = (h / m * m : ℕ) + (h % m : ℕ) := by exact_mod_cast hd.symm
    by_cases hbempty : b = []
    · subst b
      simp only [List.nil_append] at hp hh ⊢
      have hprefix : levelRookZonePrefix m [h] x = 1 := by simp [levelRookZonePrefix]
      have hrem : levelRookZoneRemainder m [h] (h / m) = (h % m : ℕ) := by
        simp [levelRookZoneRemainder]
      have hprod := product_append_shape m [] h x
      simp only [List.nil_append] at hprod
      constructor
      · rw [hp, hprod, hprefix, hrem, polynomial_nil, occupied_nil]
        simp only [List.length_nil, Nat.cast_zero, mul_zero, sub_zero, mul_one, add_zero, one_mul]
        omega
      · rw [hh, hprefix, hrem, polynomial_nil, occupied_nil]
        simp
    · have hb0 : 0 < b.length := List.length_pos_iff.mpr hbempty
      obtain ⟨ihp, ihh⟩ := ih hbold hbempty
      have hmLast : b.getD (b.length - 1) 0 ∈ b := by
        rw [b.getD_eq_getElem _ (by omega)]
        exact List.getElem_mem _
      have hfloorle : b.getD (b.length - 1) 0 / m ≤ h / m :=
        Nat.div_le_div_right (hmax _ hmLast)
      by_cases he : h / m = b.getD (b.length - 1) 0 / m
      · have hprefix := levelRookZonePrefix_append_same m b h x hbold hb0 he
        have hrem : levelRookZoneRemainder m (b ++ [h]) (b.getD (b.length - 1) 0 / m) =
            levelRookZoneRemainder m b (b.getD (b.length - 1) 0 / m) + (h % m : ℕ) := by
          rw [levelRookZoneRemainder_append]
          simp [he]
        have hd'' : (h : ℤ) = (b.getD (b.length - 1) 0 / m * m : ℕ) + (h % m : ℕ) := by
          simpa only [he] using hd'
        constructor
        · rw [hp, product_append_shape, ihp, he, ihh, product_shape m b x hb0, hprefix, hrem,
            Nat.cast_sub (show 1 ≤ b.length by omega), hd'']
          ring
        · rw [hh, ihp, he, ihh, product_shape m b x hb0, hprefix, hrem,
            Nat.cast_sub (show 1 ≤ b.length by omega)]
          ring
      · have hlt : b.getD (b.length - 1) 0 / m < h / m := by omega
        have hzero : levelRookOccupiedPolynomial m b (h / m) x = 0 := by
          apply levelRookOccupiedPolynomial_eq_zero m hm b (h / m) _ x
          intro a ha
          have hbound : b.getD (b.length - 1) 0 < h / m * m :=
            (Nat.div_lt_iff_lt_mul hm).mp hlt
          exact (height_le_last hbold ha).trans hbound.le
        have hprefix := levelRookZonePrefix_append_lt m b h x hbold hb0 hlt
        have hrem : levelRookZoneRemainder m (b ++ [h]) (h / m) = (h % m : ℕ) := by
          rw [levelRookZoneRemainder_append, remainder_zero_above_last m b (h / m) hbold hlt]
          simp
        constructor
        · rw [hp, product_append_shape, hzero, ihp, hprefix, hrem, hd']
          ring
        · rw [hh, hzero, ihp, hprefix, hrem]
          ring

/-- **Zone factorization of the $m$-level rook polynomial.** Let $m \ge 1$ and let
$B = (b_1, \dots, b_n)$ be a Ferrers board, that is $b_1 \le \dots \le b_n$. Write
$\lfloor b \rfloor_m = m \lfloor b/m \rfloor$ for the largest multiple of $m$ that is at most $b$,
and $\rho_i = b_i - \lfloor b_i \rfloor_m$. The zone of column $i$ is the set $z$ of columns $k$
with $\lfloor b_k \rfloor_m = \lfloor b_i \rfloor_m$ (a maximal run of consecutive columns, since
the heights increase weakly), and $\rho_z = \sum_{k \in z} \rho_k$. Column $i$ is last in its zone
when $i = n$ or $\lfloor b_{i+1} \rfloor_m \ne \lfloor b_i \rfloor_m$. Let $\varepsilon_i = \rho_z$,
for $z$ the zone of $i$, if column $i$ is last in its zone, and $\varepsilon_i = 0$ otherwise.
Then for every integer $x$,
$$
\sum_{k=0}^{n} r_{k,m}(B)\, x\downarrow_{n-k,m} =
\prod_{i=1}^{n} \bigl(x + \lfloor b_i \rfloor_m - m(i-1) + \varepsilon_i\bigr),
$$
where $r_{k,m}(B)$ is the $k$-th $m$-level rook number of $B$ and
$x\downarrow_{k,m} = x(x-m)\cdots(x-(k-1)m)$ is the $m$-falling factorial.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Theorem 3 (Barrese, Loehr, Remmel and Sagan) (`integers-2024-A58-thm-3`). -/
theorem levelRookNumber_factorization_zones (m : ℕ) (hm : 1 ≤ m) (b : List ℕ)
    (hb : b.Pairwise (· ≤ ·)) (x : ℤ) :
    ∑ k ∈ range (b.length + 1),
        (levelRookNumber m b k : ℤ) * mFallingFactorial x (b.length - k) m =
      ∏ i ∈ range b.length,
        (x + (b.getD i 0 / m * m : ℕ) - m * i +
          if i + 1 = b.length ∨ b.getD (i + 1) 0 / m ≠ b.getD i 0 / m then
            ∑ k ∈ (range b.length).filter (fun k => b.getD k 0 / m = b.getD i 0 / m),
              ((b.getD k 0 % m : ℕ) : ℤ)
          else 0) := by
  have hp : levelRookPolynomial m b x = levelRookZoneProduct m b x := by
    by_cases hne : b = []
    · subst b
      simp [polynomial_nil, levelRookZoneProduct]
    · exact (levelRook_zone_invariant m (by omega) x b hb hne).1
  rw [levelRookPolynomial_eq_sum] at hp
  simpa only [levelRookZoneProduct, levelRookZoneFactor, levelRookZoneRemainder, sum_filter]
    using hp

end

end MetaMathlibExt
