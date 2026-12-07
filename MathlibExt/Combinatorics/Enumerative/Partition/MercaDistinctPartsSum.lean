/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort
import MathlibExt.Combinatorics.Enumerative.Partition.Counting

/-!
# Merca's sums of different parts

Merca's identities express two sums over the partitions of `n` in terms of partition numbers.
The first sums distinct parts in a residue class, and the second sums distinct parts occurring
at least `m` times. The module also gives the values of these sums, Dyson's rank and the
partition crank on small partitions. For $0 \le r < m$, the signed shifted sum of $a_{r,m}$
counts weighted Garden of Eden partitions. For $m \ge 1$, the same shift applied to $s_m$
counts Garden of Eden partitions with multiplicity shifts $mj$ and weights $j$.

## References

- Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of Different
  Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024), Article A15,
  pp. 1–14, especially Theorem 10 (ii), p. 12.
  https://math.colgate.edu/~integers/y15/y15.pdf
- Brian Hopkins and James A. Sellers, *Exact Enumeration of Garden of Eden Partitions*,
  INTEGERS 7(2) (2007), Article A19, pp. 1–5, §3, the rank involution used in Theorem 10.
  https://math.colgate.edu/~integers/a19int2005/a19int2005.pdf
- Mircea Merca, *Linear inequalities concerning the sum of the distinct parts congruent to r
  modulo m in all the partitions of n*, Quaestiones Mathematicae 46(12) (2023), pp. 2637–2659,
  Corollaries 6.2 and 6.3, as cited by Ballantine.

The positive-rank identity uses the adjacent-layer bijection of Bressoud and Zeilberger as in
Ballantine's proof of Theorem 8 (ii). The private `weighted_convolution` shares the finite-sum
interchange with the Garden of Eden identities.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Sum of different parts congruent to $r$ modulo $m$.** For natural numbers $m$, $r$, $n$,
$a_{r,m}(n)$ is the sum, over all partitions $\mu$ of $n$, of the different parts $x$ of $\mu$
with $x \bmod m = r$; a part contributes $x$ once regardless of its multiplicity. It is used
with $0 \le r < m$, where $x \bmod m = r$ means $x \equiv r \pmod m$.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 1 (definition of `a_{r,m}(n)`). -/
public def sumDistinctPartsModEq (m r n : ℕ) : ℕ :=
  ∑ μ : n.Partition, ∑ x ∈ μ.parts.toFinset.filter (fun x => x % m = r), x

/-- **Sum of different parts appearing at least $m$ times.** For natural numbers $m$ and $n$,
$s_m(n)$ is the sum, over all partitions $\mu$ of $n$, of the different parts of $\mu$ that
appear at least $m$ times in $\mu$; such a part $j$ contributes $j$ once regardless of its
multiplicity.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 1 (definition of `s_m(n)`). -/
public def sumDistinctPartsMultAtLeast (m n : ℕ) : ℕ :=
  ∑ μ : n.Partition, ∑ x ∈ μ.parts.toFinset.filter (fun x => m ≤ μ.parts.count x), x

/-- **Small values of Merca's distinct-part sums.** For natural numbers $m$, $r$ and $n$, let
$a_{r,m}(n)$ be the sum, over all partitions of $n$, of the different parts $x$ of the partition
with $x \bmod m = r$, and let $s_m(n)$ be the sum, over all partitions of $n$, of the different
parts that occur at least $m$ times in the partition; each such part counts once per partition.
Then $a_{r,m}(0) = 0$ and $s_m(0) = 0$ for all $m$ and $r$, and moreover $a_{0,1}(1) = 1$,
$s_1(1) = 1$ and $s_2(1) = 0$.

The empty partition of $0$ has no parts, and $1$ has the single partition $1$.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 1 (definitions of `a_{r,m}(n)` and `s_m(n)`). -/
public theorem sumDistinctParts_small_values (m r : ℕ) :
    sumDistinctPartsModEq m r 0 = 0 ∧ sumDistinctPartsMultAtLeast m 0 = 0 ∧
      sumDistinctPartsModEq 1 0 1 = 1 ∧ sumDistinctPartsMultAtLeast 1 1 = 1 ∧
      sumDistinctPartsMultAtLeast 2 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sumDistinctPartsModEq, sumDistinctPartsMultAtLeast, Finset.filter_singleton,
      Nat.Partition.partition_zero_parts, Nat.Partition.partition_one_parts]

/-- **Dyson's rank of a partition.** The rank of a partition $\mu$ of $n$ is the integer
$r(\mu) = \mu_1 - \ell(\mu)$, the largest part $\mu_1$ of $\mu$ minus its number of parts
$\ell(\mu)$, where the largest part of the empty partition is taken to be $0$. In particular the
empty partition has rank $0$.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 2 (definition of the rank before Theorem 8). -/
public def dysonRank {n : ℕ} (μ : n.Partition) : ℤ :=
  (μ.parts.sup : ℤ) - μ.parts.card

/-- **Garden of Eden rank criterion.** A partition has Dyson rank at most $-2$ exactly
when its number of parts exceeds its largest part by at least two. -/
public theorem dyson_rank_le_neg_two_iff {n : ℕ} (μ : n.Partition) :
    dysonRank μ ≤ -2 ↔ μ.parts.sup + 2 ≤ μ.parts.card := by
  rw [dysonRank]
  omega

/-- **Rank of the partitions of $0$ and $1$.** The empty partition of $0$ and the partition $(1)$
of $1$ both have Dyson rank $0$.

Consequently the number of partitions of $k$ with nonnegative rank is $1$ for $k = 0$ and
$k = 1$, no partition of $1$ has positive rank, and no partition of $0$ has rank at most $-2$.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 2 (definition of the rank before Theorem 8). -/
public theorem dysonRank_small_values (μ : Nat.Partition 0) (ν : Nat.Partition 1) :
    dysonRank μ = 0 ∧ dysonRank ν = 0 := by
  refine ⟨?_, ?_⟩ <;>
    simp [dysonRank, Nat.Partition.partition_zero_parts, Nat.Partition.partition_one_parts]

/-- **Crank of a partition.** Let $\mu$ be a partition of $n$ and let $\omega(\mu)$ be the number
of parts of $\mu$ equal to $1$. The crank of $\mu$ (Andrews and Garvan) is the integer defined as
follows: if $\omega(\mu) = 0$, it is the largest part of $\mu$, where the largest part of the
empty partition is taken to be $0$; if $\omega(\mu) > 0$, it is the number of parts of $\mu$
larger than $\omega(\mu)$, counted with multiplicity, minus $\omega(\mu)$.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 2 (definition of the crank before Theorem 11). -/
public def partitionCrank {n : ℕ} (μ : n.Partition) : ℤ :=
  if μ.parts.count 1 = 0 then (μ.parts.sup : ℤ)
  else ((μ.parts.filter (fun x => μ.parts.count 1 < x)).card : ℤ) - μ.parts.count 1

/-- **Crank of the partitions of $0$ and $1$.** The empty partition of $0$ has crank $0$, and the
partition $(1)$ of $1$ has crank $0 - 1 = -1$.

Consequently the number of partitions of $0$ with nonnegative crank is $1$, and no partition of
$1$ has nonnegative crank.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Section 2 (definition of the crank before Theorem 11). -/
public theorem partitionCrank_small_values (μ : Nat.Partition 0) (ν : Nat.Partition 1) :
    partitionCrank μ = 0 ∧ partitionCrank ν = -1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [partitionCrank, Nat.Partition.partition_zero_parts, Nat.Partition.partition_one_parts]

/-- **Merca's identity for different parts in a residue class.** Let $m$, $r$ and $n$ be natural
numbers with $r < m$, let $a_{r,m}(n)$ be the sum, over all partitions of $n$, of the different
parts congruent to $r$ modulo $m$, each counted once per partition whatever its multiplicity, and
let $p(k)$ be the number of partitions of $k$. Then
$$a_{r,m}(n) = \sum_{j \ge 0,\ mj + r \le n} (mj + r)\, p(n - mj - r).$$

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 1 (i) (`integers-2024-A15-thm-1`). -/
public theorem sumDistinctPartsModEq_eq_sum_partition (m r n : ℕ) (hrm : r < m) :
    sumDistinctPartsModEq m r n =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j + r ≤ n),
        (m * j + r) * Fintype.card (Nat.Partition (n - (m * j + r))) := by
  let partSizes := (Finset.range (n + 1)).filter (fun x => x % m = r)
  calc
    sumDistinctPartsModEq m r n =
        ∑ x ∈ partSizes, ∑ _μ ∈ Finset.univ.filter (fun μ : n.Partition => x ∈ μ.parts), x := by
      apply Finset.sum_comm' (f := fun _ x => x)
      intro μ x
      simp only [partSizes, Finset.mem_univ, true_and, Finset.mem_filter, Multiset.mem_toFinset,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun ⟨hx, hr⟩ => ⟨hx, μ.le_of_mem_parts hx, hr⟩, fun ⟨hx, _, hr⟩ => ⟨hx, hr⟩⟩
    _ = ∑ x ∈ partSizes, x * Fintype.card (Nat.Partition (n - x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain rfl | hxpos := Nat.eq_zero_or_pos x
      · simp
      have hxn := Finset.mem_range_succ_iff.mp (Finset.mem_filter.mp hx).1
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Fintype.card_subtype,
        Fintype.card_congr (Nat.Partition.partitionWithPartEquiv hxpos hxn)]
    _ = _ := by
      symm
      apply Finset.sum_bij (fun j _ => m * j + r)
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr (Finset.mem_filter.mp hj).2,
          (Nat.mul_add_mod ..).trans (Nat.mod_eq_of_lt hrm)⟩
      · intro i _ j _ hij
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_right_cancel hij)
      · intro x hx
        obtain ⟨hxn, hxr⟩ := Finset.mem_filter.mp hx
        have hrepr : m * (x / m) + r = x := hxr ▸ Nat.div_add_mod x m
        refine ⟨x / m, Finset.mem_filter.mpr ⟨?_, ?_⟩, hrepr⟩
        · exact Finset.mem_range.mpr ((Nat.div_le_self ..).trans_lt (Finset.mem_range.mp hxn))
        · exact hrepr.le.trans (Finset.mem_range_succ_iff.mp hxn)
      · intros
        rfl

open Finset

/-- **Merca's identity for $s_m(n)$.** Let $m \ge 1$ and $n$ be natural numbers, write $s_m(n)$
for the sum of the different parts that appear at least $m$ times in partitions of $n$, and
$p(k)$ for the number of partitions of $k$. Then $s_m(n) = \sum_{j \ge 0,\ mj \le n} j\, p(n - mj)$.

The paper's hypothesis $0 \le r < m$ forces $m \ge 1$; for $m = 0$ the condition $mj \le n$ would
no longer bound $j$ in the sum.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 1 (ii) (`integers-2024-A15-thm-1`). -/
public theorem sumDistinctPartsMultAtLeast_eq_sum_partition (m n : ℕ) (hm : 0 < m) :
    sumDistinctPartsMultAtLeast m n =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
        j * Fintype.card (Nat.Partition (n - m * j)) := by
  let sizes := (range (n + 1)).filter (fun j => m * j ≤ n)
  have parts_eq (μ : n.Partition) :
      μ.parts.toFinset.filter (fun j => m ≤ μ.parts.count j) =
        sizes.filter (fun j => m ≤ μ.parts.count j) := by
    ext j
    simp only [sizes, mem_filter, Multiset.mem_toFinset, mem_range]
    constructor
    · rintro ⟨hj, hcount⟩
      refine ⟨⟨Nat.lt_succ_of_le (μ.le_of_mem_parts hj), ?_⟩, hcount⟩
      obtain ⟨rest, hrest⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hcount)
      rw [← μ.parts_sum, hrest, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      exact Nat.le_add_right _ _
    · exact fun ⟨_, hcount⟩ => ⟨Multiset.count_pos.mp (hm.trans_le hcount), hcount⟩
  calc
    sumDistinctPartsMultAtLeast m n =
        ∑ μ : n.Partition, ∑ j ∈ sizes, if m ≤ μ.parts.count j then j else 0 := by
      unfold sumDistinctPartsMultAtLeast
      exact sum_congr rfl fun μ _ => by rw [parts_eq, sum_filter]
    _ = ∑ j ∈ sizes, ∑ μ : n.Partition, if m ≤ μ.parts.count j then j else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j hj => ?_
      obtain rfl | hjpos := Nat.eq_zero_or_pos j
      · simp
      · rw [← sum_filter, sum_const, smul_eq_mul,
          ← Fintype.card_subtype (fun μ : n.Partition => m ≤ μ.parts.count j),
          Nat.Partition.card_count_ge hjpos (mem_filter.mp hj).2, mul_comm]

end


namespace MercaGardenOfEden

-- Hopkins–Sellers, INTEGERS 7(2) (2007), A19, §3: their worked example determines
-- the new leading part as `length - 3 * (j + 1)`, not `length - 3 * j + 3`.
-- A zero leading slot is omitted; the empty partition and its all-ones partner are included.

private def offset (j : Nat) : Nat := 3 * (j * (j + 1)) / 2

private theorem offset_succ (j : Nat) : offset (j + 1) = offset j + 3 * (j + 1) := by
  have h : 3 * ((j + 1) * (j + 1 + 1)) = 3 * (j * (j + 1)) + 2 * (3 * (j + 1)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  unfold offset
  rw [h]
  omega

private theorem le_offset (j : Nat) : j ≤ offset j := by
  induction j with
  | zero => decide
  | succ j ih => rw [offset_succ]; omega

private theorem offset_increases (j : Nat) : offset j < offset (j + 1) := by
  rw [offset_succ]
  omega

private def lowerParts : List Nat → List Nat
  | [] => []
  | a :: as => if 2 ≤ a then (a - 1) :: lowerParts as else lowerParts as

private def up (j : Nat) (xs : List Nat) : List Nat :=
  let a := xs.length - 3 * (j + 1)
  if a = 0 then lowerParts xs else a :: lowerParts xs

private def down (j : Nat) (xs : List Nat) : List Nat :=
  xs.tail.map Nat.succ ++ List.replicate (xs.headD 0 + 3 * j - xs.tail.length) 1

private def step (j : Nat) (xs : List Nat) : Nat × List Nat :=
  if xs.headD 0 + 3 * j + 2 ≤ xs.length then (j + 1, up j xs) else (j - 1, down j xs)

private theorem lower_replicate_ones (k : Nat) : lowerParts (List.replicate k 1) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, lowerParts, ih]

private theorem lower_down_tail (xs : List Nat) (k : Nat) (pos : ∀ x ∈ xs, 0 < x) :
    lowerParts (xs.map Nat.succ ++ List.replicate k 1) = xs := by
  induction xs with
  | nil => exact lower_replicate_ones k
  | cons a as ih =>
      have ha : 2 ≤ a.succ := by
        have := pos a (by simp)
        omega
      have htail : ∀ x ∈ as, 0 < x := fun x hx => pos x (List.mem_cons_of_mem a hx)
      simp [lowerParts, ha, ih htail]

private theorem down_length (j : Nat) (xs : List Nat)
    (enough : xs.tail.length ≤ xs.headD 0 + 3 * j) :
    (down j xs).length = xs.headD 0 + 3 * j := by
  simp only [down, List.length_append, List.length_map, List.length_replicate]
  omega

private theorem up_down (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (enough : xs.tail.length ≤ xs.headD 0 + 3 * j) (pos : ∀ x ∈ xs, 0 < x) :
    up (j - 1) (down j xs) = xs := by
  have hlead : (down j xs).length - 3 * (j - 1 + 1) = xs.headD 0 := by
    rw [Nat.sub_add_cancel hj, down_length j xs enough]
    omega
  have htail : ∀ x ∈ xs.tail, 0 < x := by
    intro x hx
    apply pos x
    cases xs with
    | nil => simp at hx
    | cons a as => exact List.mem_cons_of_mem a hx
  have hlower : lowerParts (down j xs) = xs.tail := lower_down_tail xs.tail _ htail
  simp only [up, hlead, hlower]
  cases xs with
  | nil => simp
  | cons a as =>
      have ha : a ≠ 0 := Nat.ne_of_gt (pos a (by simp))
      simp [ha]

private theorem all_ones (xs : List Nat) (h : ∀ x ∈ xs, x = 1) :
    xs = List.replicate xs.length 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      have ha := h a (by simp)
      have ht : ∀ x ∈ as, x = 1 := fun x hx => h x (List.mem_cons_of_mem a hx)
      rw [List.length_cons, List.replicate_succ, ← ih ht, ha]

private theorem head_le_one_all_ones (xs : List Nat) (b : xs.headD 0 ≤ 1)
    (pos : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    xs = List.replicate xs.length 1 := by
  apply all_ones
  cases xs with
  | nil => simp
  | cons a as =>
      intro x hx
      have hp := pos x hx
      have hxa : x ≤ a := by
        rcases List.mem_cons.mp hx with e | e
        · exact Nat.le_of_eq e
        · exact (List.pairwise_cons.mp ord).1 x e
      change a ≤ 1 at b
      omega

private theorem restore_lower (xs : List Nat) (pos : ∀ x ∈ xs, 0 < x)
    (ord : xs.Pairwise fun a b => b ≤ a) :
    (lowerParts xs).map Nat.succ ++ List.replicate (xs.length - (lowerParts xs).length) 1 = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      by_cases ha : 2 ≤ a
      · have htail : ∀ x ∈ as, 0 < x := fun x hx => pos x (List.mem_cons_of_mem a hx)
        have hs : (a - 1).succ = a := by omega
        have hn : as.length + 1 - ((lowerParts as).length + 1) =
            as.length - (lowerParts as).length := by omega
        simp only [lowerParts, ite_eq_left ha, List.map_cons, List.length_cons, List.cons_append]
        rw [hs, hn, ih htail (List.pairwise_cons.mp ord).2]
      · have hl : (a :: as).headD 0 ≤ 1 := by change a ≤ 1; omega
        have he := head_le_one_all_ones (a :: as) hl pos ord
        have hz : lowerParts (a :: as) = [] := he ▸ lower_replicate_ones _
        simpa only [hz, List.map_nil, List.length_nil, Nat.sub_zero, List.nil_append] using he.symm

private theorem down_up (j : Nat) (xs : List Nat) (enough : 3 * (j + 1) ≤ xs.length)
    (branch : xs.headD 0 + 3 * j + 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    down (j + 1) (up j xs) = xs := by
  by_cases hz : xs.length - 3 * (j + 1) = 0
  · have he : xs.length = 3 * (j + 1) := by omega
    have hb : xs.headD 0 ≤ 1 := by omega
    have hr := head_le_one_all_ones xs hb pos ord
    have hl : lowerParts xs = [] := hr ▸ lower_replicate_ones _
    have hu : up j xs = [] := by simp only [up, hz, ite_true, hl]
    rw [hu, down]
    simpa only [List.tail_nil, List.map_nil, List.nil_append, List.headD_nil, Nat.zero_add,
      List.length_nil, Nat.sub_zero, ← he] using hr.symm
  · unfold up
    rw [ite_eq_right hz]
    have hlen : xs.length - 3 * (j + 1) + 3 * (j + 1) = xs.length := by omega
    simpa only [down, List.tail_cons, List.headD_cons, hlen] using restore_lower xs pos ord

private theorem lower_sum (xs : List Nat) (pos : ∀ x ∈ xs, 0 < x) :
    (lowerParts xs).sum + xs.length = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      have hp := pos a (by simp)
      have hk := ih (fun x hx => pos x (List.mem_cons_of_mem a hx))
      by_cases h : 2 ≤ a
      · simp only [lowerParts, ite_eq_left h, List.length_cons, List.sum_cons]
        omega
      · simp only [lowerParts, ite_eq_right h, List.length_cons, List.sum_cons]
        omega

private theorem succ_sum (xs : List Nat) : (xs.map Nat.succ).sum = xs.sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem ones_sum (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega

private theorem up_sum (j : Nat) (xs : List Nat) (h : 3 * (j + 1) ≤ xs.length)
    (pos : ∀ a ∈ xs, 0 < a) : (up j xs).sum + 3 * (j + 1) = xs.sum := by
  have ht := lower_sum xs pos
  by_cases hz : xs.length - 3 * (j + 1) = 0
  · simp only [up, hz, ite_true]
    omega
  · simp only [up, ite_eq_right hz, List.sum_cons]
    omega

private theorem down_sum (j : Nat) (xs : List Nat) (h : xs.tail.length ≤ xs.headD 0 + 3 * j) :
    (down j xs).sum = xs.sum + 3 * j := by
  have head_tail : xs.headD 0 + xs.tail.sum = xs.sum := by cases xs <;> rfl
  simp only [down, List.sum_append, succ_sum, ones_sum]
  omega

private theorem up_grade (j : Nat) (xs : List Nat) (h : 3 * (j + 1) ≤ xs.length)
    (pos : ∀ a ∈ xs, 0 < a) : (up j xs).sum + offset (j + 1) = xs.sum + offset j := by
  have hs := up_sum j xs h pos
  rw [offset_succ]
  omega

private theorem down_grade (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (h : xs.tail.length ≤ xs.headD 0 + 3 * j) :
    (down j xs).sum + offset (j - 1) = xs.sum + offset j := by
  have hs := down_sum j xs h
  have hgrade := offset_succ (j - 1)
  rw [Nat.sub_add_cancel hj] at hgrade
  omega

private theorem tail_member {xs : List Nat} {a : Nat} (h : a ∈ xs.tail) : a ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x ys => exact List.mem_cons_of_mem x h

private theorem tail_order {xs : List Nat} (h : xs.Pairwise fun a b => b ≤ a) :
    xs.tail.Pairwise fun a b => b ≤ a := by
  cases xs with
  | nil => exact List.Pairwise.nil
  | cons x ys => exact (List.pairwise_cons.mp h).2

private theorem le_head_of_mem {xs : List Nat} (h : xs.Pairwise fun a b => b ≤ a)
    {a : Nat} (ha : a ∈ xs) : a ≤ xs.headD 0 := by
  cases xs with
  | nil => simp at ha
  | cons x ys =>
      rcases List.mem_cons.mp ha with eq | mem
      · exact Nat.le_of_eq eq
      · exact (List.pairwise_cons.mp h).1 a mem

private theorem head_le_of_bound (xs : List Nat) (n : Nat) (h : ∀ x ∈ xs, x ≤ n) :
    xs.headD 0 ≤ n := by
  cases xs with
  | nil => exact Nat.zero_le n
  | cons a as => exact h a (by simp)

private theorem lower_origin (xs : List Nat) (y : Nat) (hy : y ∈ lowerParts xs) :
    ∃ x ∈ xs, 2 ≤ x ∧ y = x - 1 := by
  induction xs with
  | nil => simp [lowerParts] at hy
  | cons a as ih =>
      by_cases ha : 2 ≤ a
      · simp only [lowerParts, ite_eq_left ha, List.mem_cons] at hy
        rcases hy with e | m
        · exact ⟨a, by simp, ha, e⟩
        · obtain ⟨x, hx, htwo, r⟩ := ih m
          exact ⟨x, List.mem_cons_of_mem a hx, htwo, r⟩
      · simp only [lowerParts, ite_eq_right ha] at hy
        obtain ⟨x, hx, htwo, r⟩ := ih hy
        exact ⟨x, List.mem_cons_of_mem a hx, htwo, r⟩

private theorem lower_length (xs : List Nat) : (lowerParts xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      by_cases ha : 2 ≤ a
      · simp only [lowerParts, ite_eq_left ha, List.length_cons]; omega
      · simp only [lowerParts, ite_eq_right ha, List.length_cons]; omega

private theorem lower_order (xs : List Nat) (h : xs.Pairwise fun a b => b ≤ a) :
    (lowerParts xs).Pairwise fun a b => b ≤ a := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
      by_cases ha : 2 ≤ a
      · simp only [lowerParts, ite_eq_left ha, List.pairwise_cons]
        refine ⟨fun y hy => ?_, ih tail⟩
        obtain ⟨x, hx, htwo, r⟩ := lower_origin as y hy
        have hp := head x hx
        omega
      · simp only [lowerParts, ite_eq_right ha]
        exact ih tail

private theorem up_enough (j : Nat) (xs : List Nat) (branch : xs.headD 0 + 3 * j + 2 ≤ xs.length)
    (pos : ∀ a ∈ xs, 0 < a) : 3 * (j + 1) ≤ xs.length := by
  cases xs with
  | nil => simp at branch
  | cons a as =>
      have ha := pos a (by simp)
      change a + 3 * j + 2 ≤ (a :: as).length at branch
      omega

private theorem down_enough (j : Nat) (xs : List Nat)
    (branch : ¬xs.headD 0 + 3 * j + 2 ≤ xs.length) :
    xs.tail.length ≤ xs.headD 0 + 3 * j := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a as =>
      change ¬a + 3 * j + 2 ≤ as.length + 1 at branch
      change as.length ≤ a + 3 * j
      omega

private theorem up_pos (j : Nat) (xs : List Nat) : ∀ y ∈ up j xs, 0 < y := by
  intro y hy
  have hp (p : Nat) (h : p ∈ lowerParts xs) : 0 < p := by
    obtain ⟨x, _, htwo, e⟩ := lower_origin xs p h
    omega
  by_cases hz : xs.length - 3 * (j + 1) = 0
  · simp only [up, hz, ite_true] at hy
    exact hp y hy
  · simp only [up, ite_eq_right hz, List.mem_cons] at hy
    rcases hy with e | m
    · omega
    · exact hp y m

private theorem up_order (j : Nat) (xs : List Nat)
    (branch : xs.headD 0 + 3 * j + 2 ≤ xs.length)
    (ord : xs.Pairwise fun a b => b ≤ a) : (up j xs).Pairwise fun a b => b ≤ a := by
  by_cases hz : xs.length - 3 * (j + 1) = 0
  · simp only [up, hz, ite_true]
    exact lower_order xs ord
  · simp only [up, ite_eq_right hz, List.pairwise_cons]
    refine ⟨fun y hy => ?_, lower_order xs ord⟩
    obtain ⟨x, hx, htwo, e⟩ := lower_origin xs y hy
    have hmax := le_head_of_mem ord hx
    omega

private theorem down_pos (j : Nat) (xs : List Nat) : ∀ y ∈ down j xs, 0 < y := by
  intro y hy
  simp only [down, List.mem_append, List.mem_map, List.mem_replicate] at hy
  rcases hy with ⟨a, _, rfl⟩ | ⟨_, rfl⟩ <;> omega

private theorem down_order (j : Nat) (xs : List Nat) (ord : xs.Pairwise fun a b => b ≤ a) :
    (down j xs).Pairwise fun a b => b ≤ a := by
  simp only [down, List.pairwise_append, List.pairwise_map, List.pairwise_replicate]
  refine ⟨(tail_order ord).imp (fun h => Nat.succ_le_succ h), Or.inr (by decide), ?_⟩
  intro a ha b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hb
  omega

private theorem down_head_bound (j : Nat) (xs : List Nat) (h : xs.Pairwise fun a b => b ≤ a) :
    (down j xs).headD 0 ≤ xs.headD 0 + 1 := by
  apply head_le_of_bound
  intro y hy
  simp only [down, List.mem_append, List.mem_map, List.mem_replicate] at hy
  rcases hy with ⟨a, ha, rfl⟩ | ⟨_, rfl⟩
  · have h0 := le_head_of_mem h (tail_member ha)
    omega
  · omega

private theorem down_next_branch (j : Nat) (xs : List Nat) (hj : 1 ≤ j)
    (ord : xs.Pairwise fun a b => b ≤ a) (enough : xs.tail.length ≤ xs.headD 0 + 3 * j) :
    (down j xs).headD 0 + 3 * (j - 1) + 2 ≤ (down j xs).length := by
  rw [down_length j xs enough]
  have h := down_head_bound j xs ord
  omega

private theorem up_next_branch (j : Nat) (xs : List Nat)
    (branch : xs.headD 0 + 3 * j + 2 ≤ xs.length)
    (pos : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    ¬(up j xs).headD 0 + 3 * (j + 1) + 2 ≤ (up j xs).length := by
  have enough := up_enough j xs branch pos
  have hl := lower_length xs
  by_cases hz : xs.length - 3 * (j + 1) = 0
  · have hb : xs.headD 0 ≤ 1 := by omega
    have hr := head_le_one_all_ones xs hb pos ord
    have h : lowerParts xs = [] := hr ▸ lower_replicate_ones _
    simp only [up, hz, ite_true, h, List.headD_nil, List.length_nil]
    omega
  · simp only [up, ite_eq_right hz, List.headD_cons, List.length_cons]
    omega

private def allowed (j : Nat) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, 0 < x) ∧ (xs.Pairwise fun a b => b ≤ a) ∧ (j = 0 → xs.headD 0 + 2 ≤ xs.length)

private theorem step_graded_involution (j : Nat) (xs : List Nat) (v : allowed j xs) :
    allowed (step j xs).1 (step j xs).2 ∧
    (step j xs).2.sum + offset (step j xs).1 = xs.sum + offset j ∧
    step (step j xs).1 (step j xs).2 = (j, xs) ∧ (step j xs).1 % 2 ≠ j % 2 := by
  obtain ⟨pos, ord, z⟩ := v
  by_cases b : xs.headD 0 + 3 * j + 2 ≤ xs.length
  · have enough := up_enough j xs b pos
    simp only [step, ite_eq_left b, ite_eq_right (up_next_branch j xs b pos ord)]
    refine ⟨⟨up_pos j xs, up_order j xs b ord, fun h => by omega⟩,
      up_grade j xs enough pos, ?_, by omega⟩
    rw [down_up j xs enough b pos ord, Nat.add_sub_cancel]
  · have hj : 1 ≤ j := by
      by_cases h0 : j = 0
      · have h1 := z h0
        omega
      · omega
    have enough := down_enough j xs b
    have next := down_next_branch j xs hj ord enough
    simp only [step, ite_eq_right b, ite_eq_left next]
    refine ⟨⟨down_pos j xs, down_order j xs ord, fun h => ?_⟩,
      down_grade j xs hj enough, ?_, by omega⟩
    · omega
    · rw [up_down j xs hj enough pos, Nat.sub_add_cancel hj]

private def sortedParts {k : ℕ} (p : Nat.Partition k) : List ℕ := p.parts.sort (fun a b => b ≤ a)

private theorem sortedParts_order {k : ℕ} (p : Nat.Partition k) :
    (sortedParts p).Pairwise fun a b => b ≤ a := Multiset.pairwise_sort _ _

private theorem sortedParts_pos {k : ℕ} (p : Nat.Partition k) : ∀ x ∈ sortedParts p, 0 < x := by
  intro x hx
  exact p.parts_pos ((Multiset.mem_sort _).mp hx)

private theorem sortedParts_sum {k : ℕ} (p : Nat.Partition k) : (sortedParts p).sum = k := by
  rw [← Multiset.sum_coe, sortedParts, Multiset.sort_eq, p.parts_sum]

private theorem sup_eq_sorted_head {k : ℕ} (p : Nat.Partition k) :
    p.parts.sup = (sortedParts p).headD 0 := by
  apply le_antisymm
  · exact Multiset.sup_le.mpr fun a ha =>
      le_head_of_mem (sortedParts_order p) ((Multiset.mem_sort _).mpr ha)
  · cases h : sortedParts p with
    | nil => exact Nat.zero_le _
    | cons a as =>
        have ha : a ∈ sortedParts p := by simp [h]
        exact Multiset.le_sup ((Multiset.mem_sort _).mp ha)

private theorem rank_iff_head {k : ℕ} (p : Nat.Partition k) :
    dysonRank p ≤ -2 ↔ (sortedParts p).headD 0 + 2 ≤ (sortedParts p).length := by
  have hcard : (sortedParts p).length = p.parts.card := Multiset.length_sort _
  rw [dyson_rank_le_neg_two_iff, sup_eq_sorted_head p, hcard]

private theorem sortedParts_inj {k : ℕ} : Function.Injective (sortedParts (k := k)) := by
  intro p q h
  apply Nat.Partition.ext
  simpa only [sortedParts, Multiset.sort_eq] using congrArg (fun xs : List ℕ => (xs : Multiset ℕ)) h

private def toPartition (xs : List ℕ) (k : ℕ) (hs : xs.sum = k) (hp : ∀ x ∈ xs, 0 < x) :
    Nat.Partition k where
  parts := xs
  parts_pos hx := hp _ (Multiset.mem_coe.mp hx)
  parts_sum := (Multiset.sum_coe _).trans hs

private theorem sortedParts_toPartition (xs : List ℕ) (k : ℕ) (hs : xs.sum = k)
    (hp : ∀ x ∈ xs, 0 < x) (ord : xs.Pairwise fun a b => b ≤ a) :
    sortedParts (toPartition xs k hs hp) = xs := by
  simp only [sortedParts, toPartition, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ ord

private noncomputable def bin (n j : ℕ) : Finset (ℕ × List ℕ) := by
  classical
  exact if offset j ≤ n then
    ((Finset.univ : Finset (Nat.Partition (n - offset j))).filter
      (fun p => j = 0 → dysonRank p ≤ -2)).image (fun p => (j, sortedParts p))
    else ∅

private theorem mem_bin (n j : ℕ) (a : ℕ × List ℕ) : a ∈ bin n j ↔
    a.1 = j ∧ allowed j a.2 ∧ a.2.sum + offset j = n := by
  classical
  by_cases h : offset j ≤ n
  · simp only [bin, ite_eq_left h, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨p, hr, rfl⟩
      refine ⟨rfl, ⟨sortedParts_pos p, sortedParts_order p, ?_⟩, ?_⟩
      · exact fun h0 => (rank_iff_head p).mp (hr h0)
      · change (sortedParts p).sum + offset j = n
        rw [sortedParts_sum]
        omega
    · rcases a with ⟨i,xs⟩
      rintro ⟨hi, ⟨pos, ord, z⟩, grade⟩
      change xs.sum + offset j = n at grade
      have hs : xs.sum = n - offset j := by omega
      let p := toPartition xs (n - offset j) hs pos
      have e : sortedParts p = xs := sortedParts_toPartition xs _ hs pos ord
      refine ⟨p, fun h0 => (rank_iff_head p).mpr ?_, ?_⟩
      · rw [e]
        exact z h0
      · exact Prod.ext hi.symm e
  · simp only [bin, ite_eq_right h, Finset.notMem_empty, false_iff]
    rintro ⟨_, _, hx⟩
    omega

private noncomputable def states (n : ℕ) : Finset (ℕ × List ℕ) := by
  classical
  exact (Finset.range (n + 1)).biUnion (bin n)

private theorem mem_states (n : ℕ) (a : ℕ × List ℕ) : a ∈ states n ↔
    allowed a.1 a.2 ∧ a.2.sum + offset a.1 = n := by
  classical
  simp only [states, Finset.mem_biUnion, Finset.mem_range_succ_iff, mem_bin]
  constructor
  · rintro ⟨j, _, e, a, b⟩
    exact e ▸ ⟨a,b⟩
  · rintro ⟨h,v⟩
    have hle := le_offset a.1
    exact ⟨a.1, by omega, rfl, h, v⟩

private theorem signed_states (n : ℕ) : ∑ a ∈ states n, (-1 : ℤ) ^ a.1 = 0 := by
  classical
  refine Finset.sum_involution (fun a _ => step a.1 a.2) ?_ ?_ ?_ ?_
  · intro a ha
    rcases a with ⟨j, xs⟩
    obtain ⟨h, _⟩ := (mem_states n (j,xs)).mp ha
    change allowed j xs at h
    by_cases b : xs.headD 0 + 3 * j + 2 ≤ xs.length
    · simp only [step, ite_eq_left b, pow_succ, mul_neg, mul_one, add_neg_cancel]
    · obtain ⟨_, _, z⟩ := h
      have hj : 1 ≤ j := by
        by_cases e : j = 0
        · have h0 := z e
          omega
        · omega
      have he := pow_succ (-1 : ℤ) (j - 1)
      rw [Nat.sub_add_cancel hj] at he
      simp only [step, ite_eq_right b, he, mul_neg, mul_one, neg_add_cancel]
  · intro a ha _ e
    have t := (step_graded_involution a.1 a.2 ((mem_states n a).mp ha).1).2.2.2
    exact t (congrArg (fun p : ℕ × List ℕ => p.1 % 2) e)
  · intro a ha
    obtain ⟨h, g⟩ := (mem_states n a).mp ha
    obtain ⟨v, e, _, _⟩ := step_graded_involution a.1 a.2 h
    exact (mem_states n _).mpr ⟨v, e.trans g⟩
  · intro a ha
    exact (step_graded_involution a.1 a.2 ((mem_states n a).mp ha).1).2.2.1

private theorem disjoint_bins (n : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (bin n i) (bin n j) := by
  classical
  refine Finset.disjoint_left.mpr fun x hi hj => h ?_
  exact ((mem_bin n i x).mp hi).1.symm.trans ((mem_bin n j x).mp hj).1

private theorem sum_bin (n j : ℕ) : (∑ a ∈ bin n j, (-1 : ℤ) ^ a.1) =
    if offset j ≤ n then (-1 : ℤ) ^ j *
      ((Finset.univ.filter fun p : Nat.Partition (n-offset j) => j = 0 → dysonRank p ≤ -2).card : ℤ)
    else 0 := by
  classical
  by_cases h : offset j ≤ n
  · simp only [bin, ite_eq_left h]
    rw [Finset.sum_image]
    · change (∑ _x ∈ Finset.univ.filter
        (fun p : Nat.Partition (n - offset j) => j = 0 → dysonRank p ≤ -2), (-1 : ℤ) ^ j) = _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro x _ y _ e
      exact sortedParts_inj (congrArg Prod.snd e)
  · simp only [bin, ite_eq_right h, Finset.sum_empty]

private theorem gardenOfEden_card_eq_signed_sum (n : ℕ) :
    ((Finset.univ.filter fun p : Nat.Partition n => dysonRank p ≤ -2).card : ℤ) =
      ∑ j ∈ (Finset.Icc 1 n).filter (fun j => offset j ≤ n),
        (-1 : ℤ) ^ (j + 1) * (Fintype.card (Nat.Partition (n - offset j)) : ℤ) := by
  classical
  let s := (Finset.range (n + 1)).filter (fun j => offset j ≤ n)
  let f (j : ℕ) : ℤ := (-1 : ℤ) ^ j *
    ((Finset.univ.filter fun p : Nat.Partition (n - offset j) => j = 0 → dysonRank p ≤ -2).card : ℤ)
  let t := (Finset.Icc 1 n).filter (fun j => offset j ≤ n)
  let g (j : ℕ) : ℤ := (-1 : ℤ) ^ j * (Fintype.card (Nat.Partition (n - offset j)) : ℤ)
  have hdisjoint : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (bin n) := by
    intro i _ j _ h
    exact disjoint_bins n h
  have hsum := signed_states n
  rw [states, Finset.sum_biUnion hdisjoint] at hsum
  simp_rw [sum_bin] at hsum
  change (∑ j ∈ Finset.range (n + 1), if offset j ≤ n then f j else 0) = 0 at hsum
  rw [← Finset.sum_filter] at hsum
  change ∑ j ∈ s, f j = 0 at hsum
  have h0 : 0 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), (show offset 0 ≤ n from Nat.zero_le n)⟩
  have hs : s.erase 0 = t := by
    ext j
    simp only [s, t, Finset.mem_erase, Finset.mem_filter, Finset.mem_range_succ_iff, Finset.mem_Icc]
    omega
  have hrest : ∑ j ∈ s.erase 0, f j = ∑ j ∈ t, g j := by
    rw [hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      omega
    simp [f, g, hj0]
  have hz : f 0 = ((Finset.univ.filter fun p : Nat.Partition n => dysonRank p ≤ -2).card : ℤ) := by
    simp only [f, pow_zero, one_mul, eq_self, true_implies]
    apply congrArg (fun a : Finset (Nat.Partition n) => (a.card : ℤ))
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change dysonRank p ≤ -2 ↔
      (show Nat.Partition n from p) ∈ Finset.univ.filter
        (fun q : Nat.Partition n => dysonRank q ≤ -2)
    constructor
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro hp
      exact (Finset.mem_filter.mp hp).2
  rw [← Finset.add_sum_erase s f h0, hz, hrest] at hsum
  calc
    _ = -(∑ j ∈ t, g j) := by omega
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [g, pow_succ]

end MercaGardenOfEden

-- Convolve a signed partition sum with an arbitrary weighted family of shifts.
private theorem weighted_convolution (n : ℕ) (offset a : ℕ → ℕ) (w A : ℕ → ℤ)
    {G : ℕ → ℤ} (hoff : ∀ i, i ≤ offset i)
    (hG : ∀ k, G k = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => offset i ≤ k),
      (-1 : ℤ) ^ (i + 1) * (Fintype.card (Nat.Partition (k - offset i)) : ℤ))
    (ha : ∀ j, j ≤ a j)
    (hA : ∀ k, A k = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => a j ≤ k),
      w j * (Fintype.card (Nat.Partition (k - a j)) : ℤ)) :
    ∑ i ∈ (Finset.Icc 1 n).filter (fun i => offset i ≤ n),
        (-1 : ℤ) ^ (i + 1) * A (n - offset i)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => a j ≤ n), w j * G (n - a j) := by
  let S (k : ℕ) := (Finset.Icc 1 k).filter (fun i => offset i ≤ k)
  let T (k : ℕ) := (Finset.range (k + 1)).filter (fun j => a j ≤ k)
  let P (k : ℕ) : ℤ := (Fintype.card (Nat.Partition k) : ℤ)
  let sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ (i + 1)
  let F (i j : ℕ) : ℤ := sgn i * (w j * P (n - offset i - a j))
  change (∑ i ∈ S n, sgn i * A (n - offset i)) =
    ∑ j ∈ T n, w j * G (n - a j)
  calc
    _ = ∑ i ∈ S n, ∑ j ∈ T (n - offset i), F i j := by
      simp only [hA, Finset.mul_sum, F, T, P]
    _ = ∑ j ∈ T n, ∑ i ∈ S (n - a j), F i j := by
      refine Finset.sum_comm' (s := S n) (t := fun i => T (n - offset i))
        (t' := T n) (s' := fun j => S (n - a j)) (f := F) ?_
      intro i j
      have hi := hoff i
      have hj := ha j
      simp only [S, T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range_succ_iff]
      constructor <;> rintro ⟨⟨⟨hi₁, _⟩, hbi⟩, ⟨_, haj⟩⟩ <;>
        exact ⟨⟨⟨hi₁, by omega⟩, by omega⟩, ⟨by omega, by omega⟩⟩
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG (n - a j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : n - offset i - a j = n - a j - offset i := by
        simp only [Nat.sub_sub, Nat.add_comm]
      dsimp only [F]
      rw [hsub]
      exact mul_left_comm _ _ _

namespace MercaPositiveRank

open Finset MercaGardenOfEden

private def pentagonalOffset (j : ℕ) : ℕ := j * (3 * j + 1) / 2

private lemma pentagonalOffset_succ (j : ℕ) :
    pentagonalOffset (j + 1) = pentagonalOffset j + (3 * j + 2) := by
  have h : (j + 1) * (3 * (j + 1) + 1) = j * (3 * j + 1) + 2 * (3 * j + 2) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  unfold pentagonalOffset
  rw [h]
  omega

private lemma le_pentagonalOffset (j : ℕ) : j ≤ pentagonalOffset j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pentagonalOffset_succ]; omega

private def large (j : ℕ) (xs : List ℕ) : Prop := xs.length + 3 * j < xs.headD 0

-- Bressoud–Zeilberger, as used by Ballantine on p. 11: remove the first row,
-- increment the remaining parts, then pad with ones to the prescribed length.
private def raiseIndex (j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.tail.map Nat.succ ++ List.replicate (xs.headD 0 - (3 * j + 2) - xs.tail.length) 1

-- This is the reverse move from layer j+1 to j: remove the first column
-- (and drop its zero parts), then insert a new first row.
private def lowerIndex (j : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.length + (3 * j + 2)) :: lowerParts xs

private lemma raise_enough (j : ℕ) (xs : List ℕ) (h : large j xs) :
    (3 * j + 2) + xs.tail.length ≤ xs.headD 0 := by
  cases xs with
  | nil => simp [large] at h
  | cons a as =>
    change as.length + 1 + 3 * j < a at h
    change 3 * j + 2 + as.length ≤ a
    omega

private lemma raise_sum (j : ℕ) (xs : List ℕ) (h : large j xs) :
    (raiseIndex j xs).sum + (3 * j + 2) = xs.sum := by
  have hhead : xs.headD 0 + xs.tail.sum = xs.sum := by cases xs <;> rfl
  have hlen := raise_enough j xs h
  simp only [raiseIndex, List.sum_append, succ_sum, ones_sum]
  omega

private lemma raise_length (j : ℕ) (xs : List ℕ) (h : large j xs) :
    (raiseIndex j xs).length + (3 * j + 2) = xs.headD 0 := by
  have hlen := raise_enough j xs h
  simp only [raiseIndex, List.length_append, List.length_map, List.length_replicate]
  omega

private lemma raise_pos (j : ℕ) (xs : List ℕ) : ∀ x ∈ raiseIndex j xs, 0 < x := by
  intro x hx
  simp only [raiseIndex, List.mem_append, List.mem_map, List.mem_replicate] at hx
  rcases hx with ⟨a, _, rfl⟩ | ⟨_, rfl⟩ <;> omega

private lemma raise_order (j : ℕ) (xs : List ℕ) (ord : xs.Pairwise fun a b => b ≤ a) :
    (raiseIndex j xs).Pairwise fun a b => b ≤ a := by
  simp only [raiseIndex, List.pairwise_append, List.pairwise_map, List.pairwise_replicate]
  refine ⟨(tail_order ord).imp (fun h => Nat.succ_le_succ h), Or.inr (by decide), ?_⟩
  intro a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hb
  omega

private lemma raise_not_large (j : ℕ) (xs : List ℕ) (h : large j xs)
    (ord : xs.Pairwise fun a b => b ≤ a) : ¬large (j + 1) (raiseIndex j xs) := by
  have hbound : (raiseIndex j xs).headD 0 ≤ xs.headD 0 + 1 := by
    apply head_le_of_bound
    intro x hx
    simp only [raiseIndex, List.mem_append, List.mem_map, List.mem_replicate] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨_, rfl⟩
    · exact Nat.succ_le_succ (le_head_of_mem ord (tail_member ha))
    · omega
  have hlen := raise_length j xs h
  unfold large
  omega

private lemma lower_pos (j : ℕ) (xs : List ℕ) : ∀ x ∈ lowerIndex j xs, 0 < x := by
  intro x hx
  rcases List.mem_cons.mp hx with e | h
  · omega
  · obtain ⟨a, _, ha, e⟩ := lower_origin xs x h
    omega

private lemma lower_order (j : ℕ) (xs : List ℕ) (h : ¬large (j + 1) xs)
    (ord : xs.Pairwise fun a b => b ≤ a) : (lowerIndex j xs).Pairwise fun a b => b ≤ a := by
  refine List.pairwise_cons.mpr ⟨fun x hx => ?_, MercaGardenOfEden.lower_order xs ord⟩
  obtain ⟨a, ha, htwo, rfl⟩ := lower_origin xs x hx
  have hbound := le_head_of_mem ord ha
  unfold large at h
  omega

private lemma lower_large (j : ℕ) (xs : List ℕ) : large j (lowerIndex j xs) := by
  have h := lower_length xs
  simp only [large, lowerIndex, List.length_cons, List.headD_cons]
  omega

private lemma lower_sum (j : ℕ) (xs : List ℕ) (pos : ∀ x ∈ xs, 0 < x) :
    (lowerIndex j xs).sum = xs.sum + (3 * j + 2) := by
  have h := MercaGardenOfEden.lower_sum xs pos
  simp only [lowerIndex, List.sum_cons]
  omega

private lemma lower_raise (j : ℕ) (xs : List ℕ) (h : large j xs) (pos : ∀ x ∈ xs, 0 < x) :
    lowerIndex j (raiseIndex j xs) = xs := by
  have hp : ∀ x ∈ xs.tail, 0 < x := fun x hx => pos x (tail_member hx)
  unfold lowerIndex
  rw [raise_length j xs h]
  simp only [raiseIndex, lower_down_tail _ _ hp]
  cases xs with
  | nil => simp [large] at h
  | cons a as => rfl

private lemma raise_lower (j : ℕ) (xs : List ℕ) (pos : ∀ x ∈ xs, 0 < x)
    (ord : xs.Pairwise fun a b => b ≤ a) : raiseIndex j (lowerIndex j xs) = xs := by
  simpa only [raiseIndex, lowerIndex, List.headD_cons, List.tail_cons, Nat.add_sub_cancel] using
    restore_lower xs pos ord

private abbrev LargeRank (j : ℕ) {k : ℕ} (p : Nat.Partition k) : Prop :=
  3 * (j : ℤ) < dysonRank p

private lemma largeRank_iff (j : ℕ) {k : ℕ} (p : Nat.Partition k) :
    LargeRank j p ↔ large j (sortedParts p) := by
  have hcard : (sortedParts p).length = p.parts.card := Multiset.length_sort _
  change 3 * (j : ℤ) < dysonRank p ↔ (sortedParts p).length + 3 * j < (sortedParts p).headD 0
  rw [hcard, dysonRank, sup_eq_sorted_head p]
  omega

private abbrev SortedLayer (k : ℕ) (q : List ℕ → Prop) :=
  {xs : List ℕ // xs.sum = k ∧ (∀ x ∈ xs, 0 < x) ∧ (xs.Pairwise fun a b => b ≤ a) ∧ q xs}

private def sortedLayerEquiv {k : ℕ} {p : Nat.Partition k → Prop} {q : List ℕ → Prop}
    (h : ∀ μ, p μ ↔ q (sortedParts μ)) : {μ // p μ} ≃ SortedLayer k q where
  toFun μ := ⟨sortedParts μ.1, sortedParts_sum μ.1, sortedParts_pos μ.1, sortedParts_order μ.1,
    (h μ.1).mp μ.2⟩
  invFun xs := by
    let μ := toPartition xs.1 k xs.2.1 xs.2.2.1
    refine ⟨μ, (h μ).mpr ?_⟩
    rw [sortedParts_toPartition _ _ _ _ xs.2.2.2.1]
    exact xs.2.2.2.2
  left_inv μ := by
    apply Subtype.ext
    apply sortedParts_inj
    change sortedParts (toPartition (sortedParts μ.1) k (sortedParts_sum μ.1)
      (sortedParts_pos μ.1)) = sortedParts μ.1
    exact sortedParts_toPartition _ _ _ _ (sortedParts_order μ.1)
  right_inv xs := by
    apply Subtype.ext
    exact sortedParts_toPartition xs.1 k xs.2.1 xs.2.2.1 xs.2.2.2.1

private def listBridge (j k : ℕ) :
    SortedLayer (k + (3 * j + 2)) (large j) ≃ SortedLayer k (fun xs => ¬large (j + 1) xs) where
  toFun xs := by
    obtain ⟨hs, _, ord, rank⟩ := xs.2
    have hsum := raise_sum j xs.1 rank
    rw [hs] at hsum
    exact ⟨raiseIndex j xs.1, Nat.add_right_cancel hsum, raise_pos j xs.1, raise_order j xs.1 ord,
      raise_not_large j xs.1 rank ord⟩
  invFun xs := by
    obtain ⟨hs, pos, ord, rank⟩ := xs.2
    exact ⟨lowerIndex j xs.1, (lower_sum j xs.1 pos).trans (congrArg (· + (3 * j + 2)) hs),
      lower_pos j xs.1, lower_order j xs.1 rank ord, lower_large j xs.1⟩
  left_inv xs := Subtype.ext (lower_raise j xs.1 xs.2.2.2.2 xs.2.2.1)
  right_inv xs := Subtype.ext (raise_lower j xs.1 xs.2.2.1 xs.2.2.2.1)

private def adjacentEquiv (j k : ℕ) :
    {p : Nat.Partition (k + (3 * j + 2)) // LargeRank j p} ≃
    {p : Nat.Partition k // ¬LargeRank (j + 1) p} :=
  (sortedLayerEquiv (largeRank_iff j)).trans
    ((listBridge j k).trans (sortedLayerEquiv fun p => not_congr (largeRank_iff (j + 1) p)).symm)

private def partitionCount (n j : ℕ) : ℤ :=
  if pentagonalOffset j ≤ n then Fintype.card (Nat.Partition (n - pentagonalOffset j)) else 0

private def largeCount (n j : ℕ) : ℤ :=
  if pentagonalOffset j ≤ n then
    Fintype.card {p : Nat.Partition (n - pentagonalOffset j) // LargeRank j p}
  else 0

-- In adjacent layers, partitions on the two sides of the rank cutoff are paired.
-- Outside the cutoff both counts are zero: a partition in the raising branch supplies
-- at least the required weight difference, including when the output partition is empty.
private lemma largeCount_add_succ (n j : ℕ) :
    largeCount n j + largeCount n (j + 1) = partitionCount n (j + 1) := by
  by_cases hn : pentagonalOffset (j + 1) ≤ n
  · have hj : pentagonalOffset j ≤ n := by rw [pentagonalOffset_succ] at hn; omega
    have hs : n - pentagonalOffset j = (n - pentagonalOffset (j + 1)) + (3 * j + 2) := by
      have h := pentagonalOffset_succ j
      omega
    simp only [largeCount, partitionCount, ite_eq_left hj, ite_eq_left hn]
    rw [hs]
    have he := Fintype.card_congr (adjacentEquiv j (n - pentagonalOffset (j + 1)))
    rw [he, Fintype.card_subtype_compl]
    have hb := Fintype.card_subtype_le
      (p := LargeRank (j + 1) (k := n - pentagonalOffset (j + 1)))
    omega
  · have hzero : largeCount n j = 0 := by
      unfold largeCount
      split
      next hj =>
        let _ : IsEmpty {p : Nat.Partition (n - pentagonalOffset j) // LargeRank j p} :=
          ⟨fun p => by
            have h := raise_sum j (sortedParts p.1) ((largeRank_iff j p.1).mp p.2)
            rw [sortedParts_sum] at h
            rw [pentagonalOffset_succ] at hn
            omega⟩
        rw [Fintype.card_of_isEmpty, Nat.cast_zero]
      next => rfl
    rw [hzero]
    simp only [largeCount, partitionCount, ite_eq_right hn, add_zero]

private lemma alternating_prefix (n k : ℕ) :
    ∑ j ∈ range k, (-1 : ℤ) ^ j * partitionCount n (j + 1) =
      largeCount n 0 - (-1 : ℤ) ^ k * largeCount n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ, ← largeCount_add_succ n k, mul_add, mul_neg, mul_one, neg_mul]
    omega

private lemma posRank_card_eq_signed_sum (n : ℕ) :
    ((univ.filter fun p : Nat.Partition n => 0 < dysonRank p).card : ℤ) =
      ∑ j ∈ (Icc 1 n).filter (fun j => pentagonalOffset j ≤ n),
        (-1 : ℤ) ^ (j + 1) * (Fintype.card (Nat.Partition (n - pentagonalOffset j)) : ℤ) := by
  have hz : largeCount n (n + 1) = 0 := by
    have hn : ¬pentagonalOffset (n + 1) ≤ n := by have h := le_pentagonalOffset (n + 1); omega
    simp only [largeCount, ite_eq_right hn]
  have h0 : largeCount n 0 =
      ((univ.filter fun p : Nat.Partition n => 0 < dysonRank p).card : ℤ) := by
    rw [largeCount, show pentagonalOffset 0 = 0 from rfl, ite_eq_left (Nat.zero_le n)]
    change (Fintype.card {p : Nat.Partition n // 0 < dysonRank p} : ℤ) = _
    rw [Fintype.card_subtype]
  have h := alternating_prefix n (n + 1)
  rw [hz, mul_zero, sub_zero, h0] at h
  rw [← h]
  simp only [partitionCount, mul_ite, mul_zero, ← sum_filter]
  apply sum_bij (fun j _ => j + 1)
  · intro j hj
    have hn := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _, (le_pentagonalOffset _).trans hn⟩, hn⟩
  · intro i _ j _ he
    exact Nat.add_right_cancel he
  · intro j hj
    obtain ⟨hb, hcut⟩ := mem_filter.mp hj
    obtain ⟨hjpos, hjn⟩ := mem_Icc.mp hb
    exact ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hjpos]⟩,
      Nat.sub_add_cancel hjpos⟩
  · intro j _
    simp only [pow_succ, mul_neg, mul_one, neg_neg]

end MercaPositiveRank

open MercaPositiveRank in
/-- **Different parts in a residue class and partitions of positive rank.** Let $m$, $r$ and $n$
be natural numbers with $r < m$, and for $k \ge 0$ let $a_{r,m}(k)$ be the sum, over all
partitions of $k$, of the different parts congruent to $r$ modulo $m$, each counted once per
partition whatever its multiplicity. Let $R(k)$ be the number of partitions of $k$ whose Dyson
rank (largest part minus number of parts) is positive. Then
$$\sum_{j \ge 1,\ j(3j+1)/2 \le n} (-1)^{j+1} a_{r,m}(n - j(3j+1)/2)
= \sum_{j \ge 0,\ mj + r \le n} (mj + r)\, R(n - mj - r).$$

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 8 (ii) (`integers-2024-A15-thm-8`). -/
public theorem sumDistinctPartsModEq_pentagonal_eq_posRank (m r n : ℕ) (hrm : r < m) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsModEq m r (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j + r ≤ n),
          ((m * j + r : ℕ) : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - (m * j + r)) =>
              0 < dysonRank μ).card : ℤ) := by
  refine weighted_convolution n pentagonalOffset (fun j => m * j + r) (fun j => (m * j + r : ℕ))
    (fun k => (sumDistinctPartsModEq m r k : ℤ))
    (G := fun k => ((Finset.univ.filter fun μ : Nat.Partition k => 0 < dysonRank μ).card : ℤ))
    le_pentagonalOffset posRank_card_eq_signed_sum ?_ ?_
  · intro j
    have hj : j ≤ m * j := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right j (show 1 ≤ m by omega)
    exact hj.trans (Nat.le_add_right _ _)
  · intro k
    rw [sumDistinctPartsModEq_eq_sum_partition m r k hrm]
    simp only [Nat.cast_sum, Nat.cast_mul]

private lemma dysonRank_eq_rowLen_sub_colLen {n : ℕ} (μ : n.Partition) :
    dysonRank μ = ((YoungDiagram.ofPartition μ).rowLen 0 : ℤ) -
      (YoungDiagram.ofPartition μ).colLen 0 := by
  let d := YoungDiagram.ofPartition μ
  change (μ.parts.sup : ℤ) - μ.parts.card = (d.rowLen 0 : ℤ) - d.colLen 0
  have hrows : d.rowLens = μ.parts.sort (· ≥ ·) := YoungDiagram.rowLens_ofPartition_eq_sort_parts μ
  have hcard : μ.parts.card = d.colLen 0 := by
    rw [← YoungDiagram.length_rowLens, hrows, Multiset.length_sort]
  have hfirst : μ.parts.sup = d.rowLen 0 := by
    apply le_antisymm
    · refine Multiset.sup_le.mpr fun a ha => ?_
      have hm : a ∈ d.rowLens := by
        rw [hrows]
        exact (Multiset.mem_sort (· ≥ ·)).mpr ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      rw [YoungDiagram.get_rowLens]
      exact d.rowLen_anti 0 i (Nat.zero_le i)
    · by_cases h : 0 < d.rowLens.length
      · apply Multiset.le_sup
        apply (Multiset.mem_sort (· ≥ ·)).mp
        rw [← hrows, ← YoungDiagram.get_rowLens (h := h)]
        exact List.getElem_mem h
      · have hz : d.rowLen 0 = 0 := by
          apply Nat.eq_zero_of_not_pos
          intro hp
          apply h
          rw [YoungDiagram.length_rowLens]
          exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hp)
        exact hz.le.trans (Nat.zero_le _)
  rw [hfirst, hcard]

private lemma dysonRank_conjugate {n : ℕ} (μ : n.Partition) :
    dysonRank μ.conjugate = -dysonRank μ := by
  rw [dysonRank_eq_rowLen_sub_colLen, dysonRank_eq_rowLen_sub_colLen,
    Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose]
  exact (neg_sub _ _).symm

private lemma card_nonnegRank_add_card_posRank (n : ℕ) :
    ((Finset.univ.filter fun μ : n.Partition => 0 ≤ dysonRank μ).card : ℤ) +
      ((Finset.univ.filter fun μ : n.Partition => 0 < dysonRank μ).card : ℤ) =
      (Fintype.card n.Partition : ℤ) := by
  have hneg : (Finset.univ.filter fun μ : n.Partition => dysonRank μ < 0).card =
      (Finset.univ.filter fun μ : n.Partition => 0 < dysonRank μ).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    let e := (show Function.Involutive (Nat.Partition.conjugate (n := n)) from
      Nat.Partition.conjugate_conjugate).toPerm
    apply Fintype.card_congr (e.subtypeEquiv fun μ => ?_)
    change dysonRank μ < 0 ↔ 0 < dysonRank μ.conjugate
    rw [dysonRank_conjugate, neg_pos]
  have hcompl := Fintype.card_subtype_compl (p := fun μ : n.Partition => 0 ≤ dysonRank μ)
  have hle := Fintype.card_subtype_le (p := fun μ : n.Partition => 0 ≤ dysonRank μ)
  simp only [Fintype.card_subtype, not_le, hneg] at hcompl
  rw [Fintype.card_subtype] at hle
  omega

/-- **Different parts in a residue class and partitions of nonnegative rank.** Let $m$, $r$ and
$n$ be natural numbers with $r < m$, and for $k \ge 0$ let $a_{r,m}(k)$ be the sum, over all
partitions of $k$, of the different parts congruent to $r$ modulo $m$, each counted once per
partition whatever its multiplicity. Let $N(k)$ be the number of partitions of $k$ whose Dyson
rank (largest part minus number of parts) is nonnegative. Then
$$\sum_{j \ge 0,\ j(3j+1)/2 \le n} (-1)^j a_{r,m}(n - j(3j+1)/2)
= \sum_{j \ge 0,\ mj + r \le n} (mj + r)\, N(n - mj - r).$$

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 8 (i) (`integers-2024-A15-thm-8`). -/
public theorem sumDistinctPartsModEq_pentagonal_eq_nonnegRank (m r n : ℕ)
    (hrm : r < m) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (3 * j + 1) / 2 ≤ n),
        (-1 : ℤ) ^ j * (sumDistinctPartsModEq m r (n - j * (3 * j + 1) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j + r ≤ n),
          ((m * j + r : ℕ) : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - (m * j + r)) =>
              0 ≤ dysonRank μ).card : ℤ) := by
  let s := (Finset.range (n + 1)).filter (fun j => j * (3 * j + 1) / 2 ≤ n)
  let t := (Finset.Icc 1 n).filter (fun j => j * (3 * j + 1) / 2 ≤ n)
  let f (j : ℕ) : ℤ := (-1 : ℤ) ^ j * (sumDistinctPartsModEq m r (n - j * (3 * j + 1) / 2) : ℤ)
  have h0 : 0 ∈ s := by simp [s]
  have htail : s.erase 0 = t := by
    ext j
    simp only [s, t, Finset.mem_erase, Finset.mem_filter, Finset.mem_range_succ_iff, Finset.mem_Icc]
    omega
  have hsign : (∑ j ∈ t, f j) =
      -(∑ j ∈ t, (-1 : ℤ) ^ (j + 1) *
        (sumDistinctPartsModEq m r (n - j * (3 * j + 1) / 2) : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [f, pow_succ]
  have hf0 : f 0 = (sumDistinctPartsModEq m r n : ℤ) := by simp [f]
  -- The zero term gives the unrestricted count; the tail subtracts the positive ranks.
  change (∑ j ∈ s, f j) = _
  rw [← Finset.add_sum_erase s f h0, htail, hsign, hf0,
    sumDistinctPartsModEq_pentagonal_eq_posRank m r n hrm, ← sub_eq_add_neg,
    sumDistinctPartsModEq_eq_sum_partition m r n hrm, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, ← mul_sub]
  congr 1
  have h := card_nonnegRank_add_card_posRank (n - (m * j + r))
  omega

open MercaGardenOfEden in
/-- **Different parts in a residue class and Garden of Eden partitions.** Let $m$, $r$ and $n$ be
natural numbers with $r < m$, and for $k \ge 0$ let $a_{r,m}(k)$ be the sum, over all partitions
of $k$, of the different parts congruent to $r$ modulo $m$, each counted once per partition
whatever its multiplicity. Let $G(k)$ be the number of Garden of Eden partitions of $k$, that is,
partitions of $k$ whose Dyson rank (largest part minus number of parts) is at most $-2$. Then
$$\sum_{j \ge 1,\ 3j(j+1)/2 \le n} (-1)^{j+1} a_{r,m}(n - 3j(j+1)/2)
= \sum_{j \ge 0,\ mj + r \le n} (mj + r)\, G(n - mj - r).$$

The sum on the left starts at $j = 1$. Starting it at $j = 0$ makes the identity false: for
$m = 1$, $r = 0$ and $n = 1$ the left side becomes $-a_{0,1}(1) = -1$ while the right side is $0$.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 10 (i) (`integers-2024-A15-thm-10`). -/
public theorem sumDistinctPartsModEq_eq_gardenOfEden (m r n : ℕ) (hrm : r < m) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 3 * (j * (j + 1)) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsModEq m r (n - 3 * (j * (j + 1)) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j + r ≤ n),
          ((m * j + r : ℕ) : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - (m * j + r)) =>
              dysonRank μ ≤ -2).card : ℤ) := by
  refine weighted_convolution n offset (fun j => m * j + r) (fun j => (m * j + r : ℕ))
    (fun k => (sumDistinctPartsModEq m r k : ℤ))
    (G := fun k => ((Finset.univ.filter fun μ : Nat.Partition k => dysonRank μ ≤ -2).card : ℤ))
    le_offset gardenOfEden_card_eq_signed_sum ?_ ?_
  · intro j
    have hj : j ≤ m * j := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right j (show 1 ≤ m by omega)
    exact hj.trans (Nat.le_add_right _ _)
  · intro k
    rw [sumDistinctPartsModEq_eq_sum_partition m r k hrm]
    simp only [Nat.cast_sum, Nat.cast_mul]

open MercaGardenOfEden in
/-- **Garden of Eden identity for $s_m$.** Let $m \ge 1$ and $n$ be natural numbers. Write
$s_m(k)$ for the sum of the different parts that appear at least $m$ times in partitions of
$k$, and $G(k)$ for the number of Garden of Eden partitions of $k$, those whose Dyson rank is
at most $-2$ (so $G(0) = 0$). Then
$$
\sum_{j \ge 1,\ 3j(j+1)/2 \le n} (-1)^{j+1} s_m\bigl(n - 3j(j+1)/2\bigr)
= \sum_{j \ge 0,\ mj \le n} j\, G(n - mj).
$$

The paper assumes $0 \le r < m$, which forces $m \ge 1$; $r$ does not enter this identity.

Source: Cristina Ballantine, *Combinatorial Proofs of Merca's Identities Involving the Sum of
Different Parts Congruent to r Modulo m in All Partitions of n*, INTEGERS 24 (2024),
Article A15, Theorem 10 (ii) (`integers-2024-A15-thm-10`). -/
public theorem sumDistinctPartsMultAtLeast_eq_gardenOfEden (m n : ℕ) (hm : 0 < m) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => 3 * (j * (j + 1)) / 2 ≤ n),
        (-1 : ℤ) ^ (j + 1) * (sumDistinctPartsMultAtLeast m (n - 3 * (j * (j + 1)) / 2) : ℤ)
      = ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m * j ≤ n),
          (j : ℤ) *
            ((Finset.univ.filter fun μ : Nat.Partition (n - m * j) =>
              dysonRank μ ≤ -2).card : ℤ) := by
  refine weighted_convolution n offset (fun j => m * j) (fun j => (j : ℤ))
    (fun k => (sumDistinctPartsMultAtLeast m k : ℤ))
    (G := fun k => ((Finset.univ.filter fun μ : Nat.Partition k => dysonRank μ ≤ -2).card : ℤ))
    le_offset gardenOfEden_card_eq_signed_sum ?_ ?_
  · intro j
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right j hm
  · intro k
    rw [sumDistinctPartsMultAtLeast_eq_sum_partition m k hm]
    simp only [Nat.cast_sum, Nat.cast_mul]

end MetaMathlibExt
