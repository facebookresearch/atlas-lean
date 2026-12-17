/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitions
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsDoublePerfectNcard
import MathlibExt.Combinatorics.Enumerative.DoublePerfectPartitionsTypeADoublePerfectForms
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Halved perfect partitions

Let $\beta$ be the perfect partition of $2(r+1) - 1$ attached to the factorization
$a_1 \cdots a_j = 2(r+1)$, and $\gamma$ the perfect partition of $C - 1$ attached to
$a_{j+1} \cdots a_k = C$. When $a_j > 2$, every part of $\beta$ is below $r + 1$, so a
submultiset of $\beta + (r+1)\gamma$ splits into a submultiset of $\beta$ and one of
$(r+1)\gamma$. Since both are perfect, the submultisets with sum $m$ correspond to the $v < C$
with $(r+1)v \le m < (r+1)(v+2)$: there are two when $r + 1 \le m < (r+1)C$ and one otherwise.
This is the double-perfect pattern of order $r$ for the total $N = r + (r+1)C$. The partition is
not of Type A: it has at most $r$ parts $1$ when $j \ge 2$, and at least two parts $r + 1$ when
$a_{j+1} > 2$.

## References

* Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
  Article A109, Section 5, Theorem 5 with conditions (23)-(25) and display (26).
-/

namespace MetaMathlibExt

namespace halvedPerfect_isDoublePerfect_not_typeA

private theorem sum_le_of_le {s l : Multiset ℕ} (h : s ≤ l) : s.sum ≤ l.sum := by
  obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp h
  simp

private theorem mem_subpartitions {l s : Multiset ℕ} {m : ℕ} :
    s ∈ l.powerset.toFinset.filter (fun s => s.sum = m) ↔ s ≤ l ∧ s.sum = m := by
  simp

private theorem sum_map_mul (d : ℕ) (s : Multiset ℕ) : (s.map (d * ·)).sum = d * s.sum := by
  rw [Multiset.sum_map_mul_left, Multiset.map_id']

/-- A submultiset of `γ.map (d * ·)` is the image of a submultiset of `γ`. -/
private theorem le_map_mul {d : ℕ} (hd : 0 < d) {γ t : Multiset ℕ} (ht : t ≤ γ.map (d * ·)) :
    t.map (· / d) ≤ γ ∧ (t.map (· / d)).map (d * ·) = t := by
  refine ⟨?_, ?_⟩
  · have h := Multiset.map_le_map (f := (· / d)) ht
    have e : (γ.map (d * ·)).map (· / d) = γ := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id γ]
      exact Multiset.map_congr rfl fun p _ => Nat.mul_div_cancel_left p hd
    rwa [e] at h
  · rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id t]
    refine Multiset.map_congr rfl fun x hx => ?_
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le ht hx)
    exact congrArg (d * ·) (Nat.mul_div_cancel_left p hd)

/-- With `β` a perfect partition of `2d - 1` whose parts are below `d` and `γ` a perfect partition
of `C - 1`, the submultisets of `β + γ.map (d * ·)` with sum `m` correspond, through the sum
`d v` of their parts at least `d`, to the `v < C` with `d v ≤ m < d v + 2d`. -/
private theorem count_eq_card {d C m : ℕ} (hd : 0 < d) (hC : 1 ≤ C) {β γ : Multiset ℕ}
    (hβ : IsPerfectPartition (2 * d - 1) β) (hβd : ∀ x ∈ β, x < d)
    (hγ : IsPerfectPartition (C - 1) γ) :
    subpartitionCount (β + γ.map (d * ·)) m =
      ((Finset.range C).filter fun v => d * v ≤ m ∧ m < d * v + 2 * d).card := by
  obtain ⟨hβsum, hβu⟩ := isPerfectPartition_iff_existsUnique.mp hβ
  obtain ⟨hγsum, hγu⟩ := isPerfectPartition_iff_existsUnique.mp hγ
  have hTd : ∀ x ∈ γ.map (d * ·), d ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.le_mul_of_pos_right d (hγ.1 p hp)
  -- The parts below `d` come from `β`, the others from `γ.map (d * ·)`.
  have hlow (u : Multiset ℕ) (hu : u ≤ β + γ.map (d * ·)) :
      u.filter (fun x => ¬ d ≤ x) ≤ β := by
    refine (Multiset.filter_le_filter _ hu).trans (le_of_eq ?_)
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr fun x hx => by have := hβd x hx; omega,
      Multiset.filter_eq_nil.mpr fun x hx => by have := hTd x hx; omega, add_zero]
  have hv (u : Multiset ℕ) (hu : u ≤ β + γ.map (d * ·)) :
      ∃ t ≤ γ, u.filter (d ≤ ·) = t.map (d * ·) := by
    have hhigh : u.filter (d ≤ ·) ≤ γ.map (d * ·) := by
      refine (Multiset.filter_le_filter _ hu).trans (le_of_eq ?_)
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun x hx => by have := hβd x hx; omega,
        Multiset.filter_eq_self.mpr hTd, zero_add]
    obtain ⟨h1, h2⟩ := le_map_mul hd hhigh
    exact ⟨_, h1, h2.symm⟩
  have hsplit (u : Multiset ℕ) :
      (u.filter (d ≤ ·)).sum + (u.filter (fun x => ¬ d ≤ x)).sum = u.sum := by
    rw [← Multiset.sum_add]
    exact congrArg Multiset.sum (Multiset.filter_add_not _ u)
  unfold subpartitionCount
  refine Finset.card_bij (fun u _ => (u.filter (d ≤ ·)).sum / d) ?_ ?_ ?_
  · intro u hu
    rw [mem_subpartitions] at hu
    obtain ⟨t, ht, he⟩ := hv u hu.1
    have hs := sum_le_of_le (hlow u hu.1)
    have ht' := sum_le_of_le ht
    have hu' := hsplit u
    rw [he, sum_map_mul] at hu'
    rw [he, sum_map_mul, Nat.mul_div_cancel_left _ hd, Finset.mem_filter, Finset.mem_range]
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_subpartitions] at hu₁ hu₂
    obtain ⟨t₁, ht₁, he₁⟩ := hv u₁ hu₁.1
    obtain ⟨t₂, ht₂, he₂⟩ := hv u₂ hu₂.1
    simp only [he₁, he₂, sum_map_mul, Nat.mul_div_cancel_left _ hd] at heq
    have htt : t₁ = t₂ :=
      (hγu t₁.sum (by have := sum_le_of_le ht₁; omega)).unique ⟨ht₁, rfl⟩ ⟨ht₂, heq.symm⟩
    have hs₁ := hsplit u₁
    have hs₂ := hsplit u₂
    rw [he₁, sum_map_mul, htt] at hs₁
    rw [he₂, sum_map_mul] at hs₂
    have hk := sum_le_of_le (hlow u₁ hu₁.1)
    have hss : u₁.filter (fun x => ¬ d ≤ x) = u₂.filter (fun x => ¬ d ≤ x) :=
      (hβu _ (by omega)).unique ⟨hlow u₁ hu₁.1, rfl⟩ ⟨hlow u₂ hu₂.1, by omega⟩
    calc u₁ = u₁.filter (d ≤ ·) + u₁.filter (fun x => ¬ d ≤ x) :=
          (Multiset.filter_add_not _ u₁).symm
      _ = u₂.filter (d ≤ ·) + u₂.filter (fun x => ¬ d ≤ x) := by rw [he₁, he₂, htt, hss]
      _ = u₂ := Multiset.filter_add_not _ u₂
  · intro v hv'
    rw [Finset.mem_filter, Finset.mem_range] at hv'
    obtain ⟨s, ⟨hs, hssum⟩, -⟩ := hβu (m - d * v) (by omega)
    obtain ⟨t, ⟨ht, htsum⟩, -⟩ := hγu v (by omega)
    have hlo : s.filter (d ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx => by have := hβd x (Multiset.mem_of_le hs hx); omega
    have hhi : (t.map (d * ·)).filter (d ≤ ·) = t.map (d * ·) :=
      Multiset.filter_eq_self.mpr fun x hx =>
        hTd x (Multiset.mem_of_le (Multiset.map_le_map ht) hx)
    refine ⟨s + t.map (d * ·), ?_, ?_⟩
    · rw [mem_subpartitions]
      refine ⟨add_le_add hs (Multiset.map_le_map ht), ?_⟩
      rw [Multiset.sum_add, hssum, sum_map_mul, htsum]
      omega
    · simp only [Multiset.filter_add, hlo, hhi, zero_add, sum_map_mul, htsum,
        Nat.mul_div_cancel_left _ hd]

/-- For `m < d C + d`, the `v < C` with `d v ≤ m < d v + 2d` are `m / d - 1` and `m / d` when
`d ≤ m < d C`, and only one of them otherwise. -/
private theorem card_window {d C m : ℕ} (hd : 0 < d) (hC : 1 ≤ C) (hm : m < d * C + d) :
    ((Finset.range C).filter fun v => d * v ≤ m ∧ m < d * v + 2 * d).card =
      if d ≤ m ∧ m + 1 ≤ d * C then 2 else 1 := by
  have key (v : ℕ) : (d * v ≤ m ∧ m < d * v + 2 * d) ↔ (v ≤ m / d ∧ m / d < v + 2) := by
    rw [Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd, Nat.add_mul, mul_comm v d]
  have hq : m / d < C + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, one_mul, mul_comm C d]; exact hm)
  have h1 : d ≤ m ↔ 1 ≤ m / d := by rw [Nat.le_div_iff_mul_le hd, one_mul]
  have h2 : m + 1 ≤ d * C ↔ m / d < C := by
    rw [Nat.div_lt_iff_lt_mul hd, mul_comm C d]
    omega
  rw [Finset.filter_congr (fun v _ => key v)]
  generalize m / d = q at hq h1 h2
  split_ifs with h
  · have hq' : 1 ≤ q ∧ q < C := ⟨h1.mp h.1, h2.mp h.2⟩
    refine Finset.card_eq_two.mpr ⟨q - 1, q, by omega, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hq' : ¬ (1 ≤ q ∧ q < C) := fun h' => h ⟨h1.mpr h'.1, h2.mpr h'.2⟩
    refine Finset.card_eq_one.mpr ⟨q - 1, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega

/-- If the last factor of `a_1 ⋯ a_j = 2d` exceeds `2`, every part of MacMahon's partition of the
factorization is below `d`. -/
private theorem parts_lt {b : List ℕ} {d : ℕ} (hb : ∀ a ∈ b, 2 ≤ a) (hne : b ≠ [])
    (hlast : 2 < b.getLast hne) (hbprod : b.prod = 2 * d) :
    ∀ x ∈ perfectPartitionOfFactorization b, x < d := by
  intro z hz
  have hsplit := List.dropLast_concat_getLast hne
  have h0 : ∀ a ∈ b.dropLast, 1 ≤ a := fun a ha => by
    have := hb a (List.dropLast_subset b ha)
    omega
  have hprod0 : b.dropLast.prod * b.getLast hne = 2 * d := by
    have h := congrArg List.prod hsplit
    rwa [List.prod_append, List.prod_singleton, hbprod] at h
  have h3 : b.dropLast.prod * 3 ≤ b.dropLast.prod * b.getLast hne := Nat.mul_le_mul_left _ hlast
  have hs := perfectPartitionOfFactorization_sum_add_one _ h0
  rw [← hsplit, perfectPartitionOfFactorization_append_singleton] at hz
  rcases Multiset.mem_add.mp hz with hz | hz
  · have := Multiset.le_sum_of_mem hz
    omega
  · rw [Multiset.eq_of_mem_replicate hz]
    omega

/-- If `a_1 a_2 ⋯ = 2d` has at least two factors `≥ 2`, MacMahon's partition of the
factorization has at most `d - 1` parts `1`. -/
private theorem count_one_le {b : List ℕ} {d : ℕ} (hb : ∀ a ∈ b, 2 ≤ a) (hblen : 2 ≤ b.length)
    (hbprod : b.prod = 2 * d) : (perfectPartitionOfFactorization b).count 1 ≤ d - 1 := by
  obtain ⟨a, b₁, rfl⟩ : ∃ a b₁, b = a :: b₁ :=
    List.exists_cons_of_ne_nil (by rintro rfl; simp at hblen)
  obtain ⟨y, b₂, rfl⟩ : ∃ y b₂, b₁ = y :: b₂ :=
    List.exists_cons_of_ne_nil (by rintro rfl; simp at hblen)
  have ha := hb a (by simp)
  have hy := hb y (by simp)
  have hb₂ : 0 < b₂.prod := List.prod_pos fun x hx => by
    have := hb x (by simp [hx])
    omega
  rw [count_one_perfectPartitionOfFactorization a ha]
  simp only [List.prod_cons] at hbprod
  have h : a * 2 ≤ a * (y * b₂.prod) := Nat.mul_le_mul_left a (Nat.mul_le_mul hy hb₂)
  omega

/-- If the first factor exceeds `2`, scaling MacMahon's partition by `d` gives at least two parts
`d`. -/
private theorem count_scaled_ge {c : List ℕ} (hc0 : c ≠ []) (hcj : ∀ x ∈ c.head?, 2 < x)
    (d : ℕ) : 2 ≤ ((perfectPartitionOfFactorization c).map (d * ·)).count d := by
  obtain ⟨y, c₁, rfl⟩ := List.exists_cons_of_ne_nil hc0
  have hy : 2 < y := hcj y rfl
  simp only [perfectPartitionOfFactorization, Multiset.map_add, Multiset.map_replicate, mul_one,
    Multiset.count_add, Multiset.count_replicate_self]
  omega

end halvedPerfect_isDoublePerfect_not_typeA

open halvedPerfect_isDoublePerfect_not_typeA

/-- **Halved perfect partitions are double-perfect but not of Type A.** For integers
$a_1, \dots, a_k \ge 2$ write $P(a_1, \dots, a_k)$ for the perfect partition
$(1^{a_1-1}, a_1^{a_2-1}, (a_1a_2)^{a_3-1}, \dots, (a_1 \cdots a_{k-1})^{a_k-1})$. Let $N$ and
$r \ge 1$ be natural numbers, let $a_1, \dots, a_k \ge 2$ and $1 < j < k$ with
$a_1 \cdots a_j = 2(r+1)$, $a_1 \cdots a_k = 2(N - r)$, $a_j > 2$ and $a_{j+1} > 2$. Let
$\lambda$ consist of the parts of $P(a_1, \dots, a_j)$ together with $r + 1$ times each part of
$P(a_{j+1}, \dots, a_k)$, that is,
$\lambda = (1^{a_1-1}, a_1^{a_2-1}, \dots, (a_1 \cdots a_{j-1})^{a_j-1},
(a_1 \cdots a_j/2)^{a_{j+1}-1}, \dots, (a_1 \cdots a_{k-1}/2)^{a_k-1})$. Then $\lambda$ is a
double-perfect partition of $N$ of order $r$ and is not a Type-A double-perfect partition of $N$
of order $r$.

Source: Augustine O. Munagi, *Double Perfect Partitions of Higher Order*, INTEGERS 25 (2025),
Article A109, Theorem 5 with conditions (23)-(25) and display (26)
(`integers-2025-A109-thm-5`). -/
public theorem halvedPerfect_isDoublePerfect_not_typeA (r N : ℕ) (hr : 1 ≤ r)
    (b c : List ℕ) (hb : ∀ a ∈ b, 2 ≤ a) (hc : ∀ a ∈ c, 2 ≤ a) (hblen : 2 ≤ b.length)
    (hc0 : c ≠ []) (hbprod : b.prod = 2 * (r + 1)) (hprod : (b ++ c).prod = 2 * (N - r))
    (hbj : ∀ x ∈ b.getLast?, 2 < x) (hcj : ∀ x ∈ c.head?, 2 < x) :
    IsDoublePerfectOfOrder r N
        (perfectPartitionOfFactorization b +
          (perfectPartitionOfFactorization c).map ((r + 1) * ·)) ∧
      ¬ IsTypeADoublePerfect r N
        (perfectPartitionOfFactorization b +
          (perfectPartitionOfFactorization c).map ((r + 1) * ·)) := by
  have hd : 0 < r + 1 := Nat.succ_pos r
  have hne : b ≠ [] := by rintro rfl; simp at hblen
  have hβd := parts_lt hb hne (hbj _ (List.getLast?_eq_some_getLast hne)) hbprod
  have hβ : IsPerfectPartition (2 * (r + 1) - 1) (perfectPartitionOfFactorization b) := by
    have h := isPerfectPartition_perfectPartitionOfFactorization b hb
    rwa [hbprod] at h
  have hγ := isPerfectPartition_perfectPartitionOfFactorization c hc
  have hC2 : 2 ≤ c.prod := by
    obtain ⟨y, c₁, rfl⟩ := List.exists_cons_of_ne_nil hc0
    have hy : 2 < y := hcj y rfl
    have hc₁ : 0 < c₁.prod := List.prod_pos (s := c₁) fun a ha => by
      have := hc a (by simp [ha])
      omega
    have h := Nat.mul_le_mul (show 2 ≤ y by omega) (show 1 ≤ c₁.prod from hc₁)
    rw [List.prod_cons]
    omega
  have hX : (r + 1) * 2 ≤ (r + 1) * c.prod := Nat.mul_le_mul_left _ hC2
  have hN : N = r + (r + 1) * c.prod := by
    rw [List.prod_append, hbprod, mul_assoc] at hprod
    omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hβ.1 a ha
    · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
      exact Nat.mul_pos hd (hγ.1 p hp)
  · rw [Multiset.sum_add, hβ.2.1, sum_map_mul, hγ.2.1, hN, Nat.mul_sub_one]
    omega
  · intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    rw [count_eq_card hd (by omega) hβ hβd hγ, card_window hd (by omega) (by omega)]
    split_ifs <;> omega
  · intro hA
    have hT1 : ((perfectPartitionOfFactorization c).map ((r + 1) * ·)).count 1 = 0 :=
      Multiset.count_eq_zero_of_notMem fun h1 => by
        obtain ⟨p, hp, hp1⟩ := Multiset.mem_map.mp h1
        have := Nat.le_mul_of_pos_right (r + 1) (hγ.1 p hp)
        omega
    have hβ1 : (perfectPartitionOfFactorization b).count (r + 1) = 0 :=
      Multiset.count_eq_zero_of_notMem fun h1 => by have := hβd _ h1; omega
    obtain ⟨β, -, ⟨-, h⟩ | ⟨-, hnot, h⟩⟩ := (isTypeADoublePerfect_iff r N hr (by omega) _).mp hA
    · have h1 := congrArg (Multiset.count 1) h
      simp only [Multiset.count_add, Multiset.count_replicate_self, hT1] at h1
      have := count_one_le hb hblen hbprod
      omega
    · have h2 := congrArg (Multiset.count (r + 1)) h
      simp only [Multiset.count_add, Multiset.count_singleton_self, hβ1,
        Multiset.count_eq_zero_of_notMem hnot] at h2
      have := count_scaled_ge hc0 hcj (r + 1)
      omega

end MetaMathlibExt
