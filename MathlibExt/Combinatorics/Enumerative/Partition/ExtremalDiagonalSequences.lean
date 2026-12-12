/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequences
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Diagonal sequences of the maximal and minimal partitions

The two conjugate partitions associated with a diagonal normal form realize that form,
and its entries are the parts of the minimal partition with multiplicity.

The number of partitions with a given diagonal sequence is a product of binomial
coefficients. Row `i` of a partition, counted from `0`, ends on the diagonal `αᵢ + i`, where
`αᵢ = 0` for the rows past the last part. The diagonal sequence fixes the multiset of these
ends for the rows `0, …, L`, where `L` is its last nonzero index, and the ends form a word
that ends at `L` and whose steps go up by at most one. Conversely, every such arrangement of
that multiset comes from exactly one partition of the class. Deleting the smallest letter `a`
leaves a word of the same kind; the deleted letters stand in blocks immediately before the
letters `a + 1`, so the word is recovered from the shorter word and the sizes of the blocks.
When the number of parts is the staircase height, the zero rows form a fixed suffix, and
removing it leaves an arrangement with one fewer copy of each letter and no prescribed ending.
For a partition with the prescribed diagonal normal form, the largest part (zero for the empty
partition) is the staircase height or the last index of a positive-height block. If the top row
ends after the staircase, the row-end word must visit that endpoint again after reaching the
staircase height, forcing a strict drop in the diagonal sequence there.

For a diagonal normal form of staircase height `q ≥ 1` with arbitrary natural multiplicities
`s₁, …, s_q` after the staircase, capping each at two preserves the size of the diagonal class.
In the binomial product, deleting a copy from three equal consecutive heights removes a unit
factor.

For a diagonal normal form of staircase height `q ≥ 1`, if each multiplicity `sᵢ` with
`1 ≤ i < q` is at least two, two consecutive steps after the staircase cannot both drop.
Thus exactly one partition in the class has `q` parts. If also `s_q ≥ 1`, the first drop
is zero, and the class size is the product of one plus each drop from `q` to the last
nonzero diagonal (including the drop from that diagonal to zero).

For every natural number `n`, including zero, the number of diagonal sequences of partitions of
`n` equals the number of partitions into distinct parts and the number of partitions into odd
parts. Each diagonal class has exactly one partition into distinct parts: with `L` a bound on
the nonzero diagonal indices, reserve one copy of each end diagonal from the least through `L`
for the zero rows, and sort the remaining ends in descending order. For `n = 0` the prefix is
empty and the same construction applies. In a class with a prescribed diagonal normal form,
any partition other than the maximal one has two adjacent equal parts. By transposition, any
partition other than the minimal one has a gap of at least two between successive lengths,
allowing the zero row just after the last part.

For two partitions of the same size, conjugation reverses the order of their prefix sums.
The row and column prefixes count cells in two strips sharing a rectangle.

In each diagonal class the maximal partition majorizes every member, and every member
majorizes the minimal partition. On each diagonal the rows that contain a cell of the
maximal partition form an initial segment because its parts strictly decrease. Every member
has the same number of cells on that diagonal, so none has more in the first `k` rows.
Summing over diagonals gives the upper bound. Conjugation preserves diagonal counts and
reverses majorization, giving the lower bound.

For any partition of a natural number, including the empty partition of zero, the sum of
the squared row and column lengths is a weighted sum of the diagonal cell counts. In
particular it is constant on each diagonal class.

## References

* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*, INTEGERS 25
  (2025), Article A60, pp. 1–17. Corollary 3 (p. 5), Proposition 8 (p. 10), Theorem 1 (p. 12),
  and Corollary 6 (1)–(2) (pp. 12–13) and (5) (p. 13). The distinct-parts representative
  corresponds to Proposition 1 (pp. 4–5) and gives the count in Corollary 2 (p. 5).
  The formula for the sum of squares is Proposition 4 (p. 7), and the majorization bounds
  are Proposition 5 (p. 7).
* The proof of Proposition 5 (p. 7) of Neubauer and Vargas cites the conjugation rule from
  Albert W. Marshall, Ingram Olkin, and Barry C. Arnold, *Inequalities: Theory of Majorization
  and Its Applications*, 2nd ed., Springer Series in Statistics, Springer, New York, 2011,
  Theorem 7.B.5 (https://doi.org/10.1007/978-0-387-68276-1).
* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*, INTEGERS 25
  (2025), Article A60, pp. 1–17, Proposition 3 (p. 6). The proof here uses the row-end count
  `rowEnds_eq_sum_replicate` and the crossing lemma `mem_of_le_of_le` in this module. The private
  `rowLen_zero_eq_sup_parts` here adapts the argument in
  `litCellsIncreasing_generatingFunction.card_conjugate` from
  `MathlibExt.Combinatorics.Enumerative.Partition.LitCellsIncreasing`.
* The row-end construction reuses `rowEnds_bijOn` in this module,
  `MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences`, and follows the
  fixed-suffix step of `card_diagonalClass_filter_eq_ncard_freeWords` here.
* The distinct/odd equality uses Euler's partition theorem,
  `Nat.Partition.card_odds_eq_card_distincts` in Mathlib's
  `Mathlib.Combinatorics.Enumerative.Partition.Glaisher`.
* Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*, INTEGERS 25
  (2025), Article A60, pp. 1–17, Corollary 4 (p. 5), using the distinct-parts representative
  of Proposition 1 and its conjugate from Proposition 2 (pp. 4–5). The size comparison groups
  cells by diagonal as in `sum_sq_eq_diagonal_weight` below, here without weights.
* The staircase sum uses the same reduction to `Finset.sum_range_id` as `staircase_sum` in
  `MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexSum`.
-/

namespace MetaMathlibExt

namespace diagonalSequence_max_eq_min_and_multiset

open Finset

-- The rows meeting a fixed column form an initial segment of the row indices.
private theorem lt_count_rows {f : ℕ → ℕ} (hf : Antitone f) (n i b : ℕ) :
    i < ((Multiset.range n).map f).countP (b ≤ ·) ↔ i < n ∧ b ≤ f i := by
  rw [Multiset.countP_map]
  change i < ((range n).filter fun j => b ≤ f j).card ↔ _
  constructor
  · intro h
    have hin := (card_filter_le (range n) (fun j => b ≤ f j)).trans_eq (card_range n)
    refine ⟨by omega, ?_⟩
    by_contra! hlt
    have hsub : ((range n).filter fun j => b ≤ f j) ⊆ range i := by
      intro j hj
      apply mem_range.mpr
      by_contra! hle
      exact hlt.not_ge ((mem_filter.mp hj).2.trans (hf hle))
    have := (card_le_card hsub).trans_eq (card_range i)
    omega
  · rintro ⟨hin, hb⟩
    have hsub : range (i + 1) ⊆ (range n).filter fun j => b ≤ f j := by
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mem_filter.mpr ⟨mem_range.mpr (hji.trans_lt hin), hb.trans (hf hji)⟩
    simpa using card_le_card hsub

-- Transposing a cell interchanges its row and column while preserving its diagonal.
private theorem conjugate_cell (rows : Multiset ℕ) (i j : ℕ) :
    j < (conjugateParts rows).countP (i + 1 ≤ ·) ↔ i < rows.countP (j < ·) := by
  have anti : Antitone (fun k : ℕ => rows.countP (k < ·)) := by
    intro a b hab
    dsimp only
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.monotone_filter_right rows fun _ h => hab.trans_lt h)
  rw [conjugateParts, lt_count_rows anti]
  constructor
  · exact And.right
  · intro h
    obtain ⟨x, hx, hj⟩ := Multiset.countP_pos.mp (Nat.zero_lt_of_lt h)
    exact ⟨hj.trans_le (Multiset.le_sup hx), h⟩

private theorem diagonal_conjugate (rows : Multiset ℕ) :
    diagonalSequence rows = diagonalSequence (conjugateParts rows) := by
  funext k
  unfold diagonalSequence
  let flip (i : ℕ) := k + 1 - i
  have flip_mem {i} (hi : i ∈ Icc 1 k) : flip i ∈ Icc 1 k := by
    simp only [mem_Icc, flip] at *
    omega
  have invol {i} (hi : i ∈ Icc 1 k) : flip (flip i) = i := by
    simp only [mem_Icc, flip] at *
    omega
  have cell {i} (hi : i ∈ Icc 1 k) :
      flip i ≤ (conjugateParts rows).countP (i ≤ ·) ↔ i ≤ rows.countP (flip i ≤ ·) := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hi).1)
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp (flip_mem hi)).1)
    rw [hb, ha]
    exact conjugate_cell rows a b
  apply card_bij (fun i _ => flip i)
  · intro i hi
    obtain ⟨hit, hc⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨flip_mem hit, ?_⟩
    change flip i ≤ (conjugateParts rows).countP (flip (flip i) ≤ ·)
    rw [invol hit]
    exact (cell hit).mpr hc
  · intro i hi j hj h
    simpa only [invol (mem_filter.mp hi).1, invol (mem_filter.mp hj).1] using congrArg flip h
  · intro j hj
    obtain ⟨hjt, hc⟩ := mem_filter.mp hj
    refine ⟨flip j, mem_filter.mpr ⟨flip_mem hjt, ?_⟩, invol hjt⟩
    exact (cell (flip_mem hjt)).mp (by simpa only [invol hjt] using hc)

-- The weakly decreasing tail consists of a block of length s j at each height j.
private def blocks (q : ℕ) (s : ℕ → ℕ) : List ℕ :=
  (List.range q).reverse.flatMap fun j => List.replicate (s (j + 1)) (j + 1)

private theorem blocks_succ (q : ℕ) (s : ℕ → ℕ) :
    blocks (q + 1) s = List.replicate (s (q + 1)) (q + 1) ++ blocks q s := by
  simp [blocks, List.range_succ]

private theorem le_blocks_getD (q : ℕ) (s : ℕ → ℕ) (h m : ℕ) (hh : 0 < h) :
    h ≤ (blocks q s).getD m 0 ↔ h ≤ q ∧ m < ∑ j ∈ Icc h q, s j := by
  induction q generalizing m with
  | zero => simp [blocks, hh.ne']
  | succ q ih =>
    rw [blocks_succ]
    by_cases hm : m < s (q + 1)
    · rw [List.getD_append _ _ _ _ (by simpa using hm), List.getD_replicate _ hm]
      refine ⟨fun hq => ⟨hq, ?_⟩, And.left⟩
      rw [sum_Icc_succ_top hq]
      omega
    · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hm),
        List.length_replicate, ih]
      by_cases hq : h ≤ q
      · rw [sum_Icc_succ_top (by omega : h ≤ q + 1)]
        omega
      · by_cases heq : h = q + 1
        · subst h
          simp [hm]
        · omega

-- At height h the normal form occupies exactly the diagonals from h to
-- q + s h + ... + s q, including both endpoints.
private theorem le_normalForm (q : ℕ) (s : ℕ → ℕ) (h k : ℕ) (hh : 0 < h) :
    h ≤ diagonalOfList (diagonalNormalForm q s) k ↔
      h ≤ k ∧ h ≤ q ∧ k ≤ q + ∑ j ∈ Icc h q, s j := by
  cases k with
  | zero => simp [diagonalOfList, hh.ne']
  | succ k =>
    change h ≤ (List.range' 1 q ++ blocks q s).getD k 0 ↔ _
    by_cases hk : k < q
    · have hlen : k < (List.range' 1 q).length := by simpa using hk
      rw [List.getD_append _ _ _ _ hlen, List.getD_eq_getElem _ _ hlen, List.getElem_range'_1]
      omega
    · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hk),
        List.length_range', le_blocks_getD _ _ _ _ hh]
      omega

private theorem diagonal_max (q : ℕ) (s : ℕ → ℕ) :
    diagonalSequence ↑(diagonalMaxPartition q s) = diagonalOfList (diagonalNormalForm q s) := by
  let row (i : ℕ) := q - i + ∑ j ∈ Icc (i + 1) q, s j
  have anti : Antitone row := by
    intro a b hab
    exact Nat.add_le_add (Nat.sub_le_sub_left hab q)
      (sum_le_sum_of_subset (Icc_subset_Icc (by omega) le_rfl))
  funext k
  unfold diagonalSequence
  -- Row i meets diagonal k precisely when the normal form there has height at least i.
  suffices ((Icc 1 k).filter fun i =>
      i ≤ (↑(diagonalMaxPartition q s) : Multiset ℕ).countP (k + 1 - i ≤ ·)) =
      Icc 1 (diagonalOfList (diagonalNormalForm q s) k) by
    rw [this, Nat.card_Icc]
    omega
  ext i
  simp only [mem_filter, mem_Icc]
  cases i with
  | zero => simp
  | succ i =>
    rw [le_normalForm _ _ _ _ (by omega)]
    simp only [diagonalMaxPartition, ← Multiset.map_coe, Multiset.coe_range]
    change (_ ∧ i < ((Multiset.range q).map row).countP (k + 1 - (i + 1) ≤ ·)) ↔ _
    rw [lt_count_rows anti]
    dsimp [row]
    omega

private theorem normalForm_parts (q : ℕ) (s : ℕ → ℕ) :
    (↑(diagonalNormalForm q s) : Multiset ℕ) = ↑(diagonalMinPartition q s) := by
  change ↑(List.range' 1 q ++ blocks q s) = (↑(blocks q fun k => s k + 1) : Multiset ℕ)
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [← Multiset.coe_add] at ih
    rw [List.range'_concat, blocks_succ, blocks_succ]
    simp only [one_mul, Nat.one_add, ← Multiset.coe_add, Multiset.coe_replicate,
      Multiset.replicate_succ, Multiset.coe_singleton, ← Multiset.singleton_add]
    rw [← ih]
    ac_rfl

end diagonalSequence_max_eq_min_and_multiset

open diagonalSequence_max_eq_min_and_multiset in
/-- **Equal diagonal sequences of the maximal and minimal partitions.** Let $q \ge 0$ and
$s_1, \dots, s_q \ge 0$ be natural numbers, write $v^{(m)}$ for $m$ copies of $v$, and let
$\bar\alpha$ and $\underline\alpha$ be the partitions with parts
$\bar\alpha_i = q - i + 1 + s_i + s_{i+1} + \dots + s_q$ for $1 \le i \le q$ and
$\underline\alpha = (q^{(s_q + 1)}, (q-1)^{(s_{q-1} + 1)}, \dots, 1^{(s_1 + 1)})$. Then
$\bar\alpha$ and $\underline\alpha$ have the same diagonal sequence; this diagonal sequence,
indexed from $0$, is $(0, 1, 2, \dots, q, q^{(s_q)}, \dots, 1^{(s_1)}, 0, 0, \dots)$; and the
multiset of its nonzero entries $1, 2, \dots, q, q^{(s_q)}, \dots, 1^{(s_1)}$ equals the multiset
of parts of $\underline\alpha$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 3. -/
public theorem diagonalSequence_max_eq_min_and_multiset (q : ℕ) (s : ℕ → ℕ) :
    diagonalSequence ↑(diagonalMaxPartition q s) =
        diagonalSequence ↑(diagonalMinPartition q s) ∧
      diagonalSequence ↑(diagonalMinPartition q s) = diagonalOfList (diagonalNormalForm q s) ∧
      (↑(diagonalNormalForm q s) : Multiset ℕ) = ↑(diagonalMinPartition q s) := by
  have h := diagonal_conjugate (↑(diagonalMaxPartition q s))
  rw [conjugateParts_diagonalMaxPartition] at h
  exact ⟨h, h.symm.trans (diagonal_max q s), normalForm_parts q s⟩

namespace card_diagonalClass_eq_prod_choose

open Finset

/-! ### Words whose steps go up by at most one -/

-- Steps of the word go up by at most one.
public abbrev Vn (w : List ℕ) : Prop := w.IsChain fun x y => y ≤ x + 1

-- The words with letters `F`, steps up by at most one, and last letter `top`.
@[expose] public def words (F : Multiset ℕ) (top : ℕ) : Set (List ℕ) :=
  {w | (w : Multiset ℕ) = F ∧ Vn w ∧ w.getLast? = some top}

-- The weak compositions of `n` into `k` parts.
@[expose] public def comps (n k : ℕ) : Set (List ℕ) := {g | g.length = k ∧ g.sum = n}

private def incHead : List ℕ → List ℕ
  | [] => []
  | g :: gs => (g + 1) :: gs

private theorem incHead_injective : Function.Injective incHead := by
  intro g h hgh
  cases g <;> cases h <;> simp_all [incHead]

-- There are `C(n + k, n)` weak compositions of `n` into `k + 1` parts.
public theorem ncard_comps (k : ℕ) : ∀ n, (comps n (k + 1)).ncard = (n + k).choose n := by
  induction k with
  | zero =>
    intro n
    have : comps n 1 = {[n]} := by
      ext g
      simp only [comps, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_one_iff]
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩
        simp_all
      · rintro rfl
        exact ⟨⟨n, rfl⟩, by simp⟩
    simp [this]
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      have : comps 0 (k + 1 + 1) = {List.replicate (k + 2) 0} := by
        ext g
        simp only [comps, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.sum_eq_zero_iff,
          List.eq_replicate_iff]
      simp [this]
    | succ n ihn =>
      have hsplit : comps (n + 1) (k + 1 + 1) =
          (List.cons 0 '' comps (n + 1) (k + 1)) ∪ (incHead '' comps n (k + 1 + 1)) := by
        ext g
        simp only [comps, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hlen, hsum⟩
          match g, hlen, hsum with
          | 0 :: g', hlen, hsum =>
            exact Or.inl ⟨g', ⟨by simpa using hlen, by simpa using hsum⟩, rfl⟩
          | (x + 1) :: g', hlen, hsum =>
            refine Or.inr ⟨x :: g', ⟨by simpa using hlen, ?_⟩, rfl⟩
            simp only [List.sum_cons] at hsum ⊢
            omega
        · rintro (⟨g', ⟨hlen, hsum⟩, rfl⟩ | ⟨g', ⟨hlen, hsum⟩, rfl⟩)
          · exact ⟨by simpa using hlen, by simpa using hsum⟩
          · match g', hlen, hsum with
            | x :: g'', hlen, hsum =>
              refine ⟨by simpa [incHead] using hlen, ?_⟩
              simp only [incHead, List.sum_cons] at hsum ⊢
              omega
      have hA := ihk (n + 1)
      have hB := ihn
      have hA' : (List.cons 0 '' comps (n + 1) (k + 1)).ncard = (n + 1 + k).choose (n + 1) := by
        rw [Set.ncard_image_of_injective _ (List.cons_injective), hA]
      have hB' : (incHead '' comps n (k + 1 + 1)).ncard = (n + (k + 1)).choose n := by
        rw [Set.ncard_image_of_injective _ incHead_injective, hB]
      have hposA : 0 < (List.cons 0 '' comps (n + 1) (k + 1)).ncard := by
        rw [hA']
        exact Nat.choose_pos (by omega)
      have hposB : 0 < (incHead '' comps n (k + 1 + 1)).ncard := by
        rw [hB']
        exact Nat.choose_pos (by omega)
      rw [hsplit, Set.ncard_union_eq ?_ (Set.finite_of_ncard_pos hposA)
        (Set.finite_of_ncard_pos hposB), hA', hB']
      · rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.choose_succ_succ,
          show n + 1 + k = n + k + 1 by omega, show n + (k + 1) = n + k + 1 by omega,
          Nat.succ_eq_add_one]
        omega
      · rw [Set.disjoint_left]
        rintro g ⟨g', _, rfl⟩ ⟨g'', _, h⟩
        cases g'' <;> simp [incHead] at h

/-! ### Peeling off the smallest letter -/

-- For each occurrence of `a + 1`, the number of letters `a` immediately before it.
private def runs (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if y = a then incHead (runs a ys) else if y = a + 1 then 0 :: runs a ys
      else runs a ys

-- Put `g j` letters `a` immediately before the `j`-th occurrence of `a + 1`.
private def expand (a : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | y :: ys, g => if y = a + 1 then List.replicate (g.headD 0) a ++ y :: expand a ys g.tail
      else y :: expand a ys g

private theorem length_runs (a : ℕ) (w : List ℕ) : (runs a w).length = w.count (a + 1) := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    by_cases h1 : y = a
    · subst h1
      have : (runs y ys).length = (incHead (runs y ys)).length := by
        cases runs y ys <;> rfl
      simp [runs, ← this, ih]
    · by_cases h2 : y = a + 1
      · subst h2
        simp [runs, ih]
      · simp [runs, h1, h2, ih]

-- Words in which every letter is at least `a` and the last letter is not `a`.
private def Good (a : ℕ) (w : List ℕ) : Prop :=
  Vn w ∧ (∀ x ∈ w, a ≤ x) ∧ ∀ x ∈ w.getLast?, x ≠ a

private theorem Good.tail {a y : ℕ} {ys : List ℕ} (h : Good a (y :: ys)) : Good a ys := by
  refine ⟨(List.isChain_cons.mp h.1).2, fun x hx => h.2.1 x (List.mem_cons_of_mem _ hx), ?_⟩
  intro x hx
  apply h.2.2 x
  rw [List.getLast?_cons, hx]
  rfl

private theorem Good.ne_nil {a y : ℕ} {ys : List ℕ} (h : Good a (y :: ys)) (hy : y = a) :
    ys ≠ [] := by
  rintro rfl
  exact h.2.2 y rfl hy

private theorem Good.head_le {a y : ℕ} {ys : List ℕ} (h : Good a (y :: ys)) (hy : y = a) :
    ∀ x ∈ ys.head?, x ≤ a + 1 := by
  intro x hx
  have := (List.isChain_cons.mp h.1).1 x hx
  omega

-- After a block of letters `a`, the next letter other than `a` is `a + 1`.
private theorem head?_filter {a : ℕ} : ∀ {ys : List ℕ}, Good a ys → ys ≠ [] →
    (∀ x ∈ ys.head?, x ≤ a + 1) → (ys.filter (· ≠ a)).head? = some (a + 1)
  | [], _, hne, _ => absurd rfl hne
  | z :: zs, hg, _, hh => by
    by_cases hz : z = a
    · rw [List.filter_cons, ite_eq_right (by simpa using hz)]
      exact head?_filter hg.tail (hg.ne_nil hz) (hg.head_le hz)
    · have hle := hh z rfl
      have hge := hg.2.1 z List.mem_cons_self
      have hza : z = a + 1 := by omega
      rw [List.filter_cons, ite_eq_left (by simpa using hz)]
      simp [hza]

private theorem runs_ne_nil {a : ℕ} {ys : List ℕ} (hg : Good a ys) (hne : ys ≠ [])
    (hh : ∀ x ∈ ys.head?, x ≤ a + 1) : runs a ys ≠ [] := by
  have hmem : a + 1 ∈ ys :=
    (List.mem_filter.mp (List.mem_of_mem_head? (head?_filter hg hne hh))).1
  intro h
  have := length_runs a ys
  rw [h, List.length_nil] at this
  exact (List.count_pos_iff.mpr hmem).ne this

private theorem sum_runs {a : ℕ} : ∀ {w : List ℕ}, Good a w → (runs a w).sum = w.count a
  | [], _ => rfl
  | y :: ys, hg => by
    by_cases h1 : y = a
    · subst h1
      have hne := runs_ne_nil hg.tail (hg.ne_nil rfl) (hg.head_le rfl)
      have ih := sum_runs hg.tail
      obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hne
      simp only [runs, List.count_cons, beq_self_eq_true, ite_true]
      rw [hgs] at ih ⊢
      simp only [incHead, List.sum_cons] at ih ⊢
      omega
    · by_cases h2 : y = a + 1
      · subst h2
        simp [runs, sum_runs hg.tail]
      · simp [runs, h1, h2, sum_runs hg.tail]

private theorem expand_succ {a : ℕ} {w : List ℕ} (hw : w.head? = some (a + 1)) (g : ℕ)
    (gs : List ℕ) : expand a w ((g + 1) :: gs) = a :: expand a w (g :: gs) := by
  cases w with
  | nil => simp at hw
  | cons x xs =>
    obtain rfl : x = a + 1 := by simpa using hw
    simp [expand, List.replicate_succ]

private theorem expand_filter_runs {a : ℕ} : ∀ {w : List ℕ}, Good a w →
    expand a (w.filter (· ≠ a)) (runs a w) = w
  | [], _ => rfl
  | y :: ys, hg => by
    by_cases h1 : y = a
    · subst h1
      have hne := runs_ne_nil hg.tail (hg.ne_nil rfl) (hg.head_le rfl)
      have hhead := head?_filter hg.tail (hg.ne_nil rfl) (hg.head_le rfl)
      have ih := expand_filter_runs hg.tail
      obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hne
      rw [List.filter_cons, ite_eq_right (by simp), runs, ite_eq_left rfl, hgs, incHead,
        expand_succ hhead, ← hgs, ih]
    · by_cases h2 : y = a + 1
      · subst h2
        rw [List.filter_cons, ite_eq_left (by simp), runs, ite_eq_right h1,
          ite_eq_left rfl, expand, ite_eq_left rfl, List.headD_cons, List.tail_cons,
          List.replicate_zero, List.nil_append, expand_filter_runs hg.tail]
      · rw [List.filter_cons, ite_eq_left (by simpa using h1), runs, ite_eq_right h1,
          ite_eq_right h2, expand, ite_eq_right h2, expand_filter_runs hg.tail]

private theorem filter_expand {a : ℕ} : ∀ {w : List ℕ} (g : List ℕ), (∀ x ∈ w, a + 1 ≤ x) →
    (expand a w g).filter (· ≠ a) = w
  | [], _, _ => rfl
  | y :: ys, g, hw => by
    have hy : y ≠ a := by have := hw y List.mem_cons_self; omega
    have ih (g' : List ℕ) := filter_expand (a := a) (w := ys) g'
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    by_cases h : y = a + 1
    · rw [expand, ite_eq_left h, List.filter_append, List.filter_cons,
        ite_eq_left (by simpa using hy), ih, List.filter_eq_nil_iff.mpr (by simp)]
      rfl
    · rw [expand, ite_eq_right h, List.filter_cons, ite_eq_left (by simpa using hy), ih]

private theorem runs_replicate_append (a n : ℕ) (l : List ℕ) :
    runs a (List.replicate n a ++ l) = incHead^[n] (runs a l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, runs, ite_eq_left rfl, ih,
      Function.iterate_succ_apply']

private theorem incHead_iterate (n : ℕ) (gs : List ℕ) : incHead^[n] (0 :: gs) = n :: gs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, incHead]

private theorem runs_expand {a : ℕ} : ∀ {w : List ℕ} {g : List ℕ}, (∀ x ∈ w, a + 1 ≤ x) →
    g.length = w.count (a + 1) → runs a (expand a w g) = g
  | [], g, _, hg => by
    rw [List.count_nil, List.length_eq_zero_iff] at hg
    subst hg
    rfl
  | y :: ys, g, hw, hg => by
    have hy : y ≠ a := by have := hw y List.mem_cons_self; omega
    have hw' : ∀ x ∈ ys, a + 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    by_cases h : y = a + 1
    · subst h
      rw [List.count_cons, ite_eq_left (by simp)] at hg
      cases g with
      | nil => simp at hg
      | cons g0 gs =>
        rw [expand, ite_eq_left rfl, runs_replicate_append, runs, ite_eq_right hy,
          ite_eq_left rfl, List.tail_cons, runs_expand hw' (by simpa using hg), List.headD_cons]
        exact incHead_iterate g0 gs
    · rw [List.count_cons, ite_eq_right (by simpa using h), Nat.add_zero] at hg
      rw [expand, ite_eq_right h, runs, ite_eq_right hy, ite_eq_right h, runs_expand hw' hg]

private theorem coe_expand {a : ℕ} : ∀ {w : List ℕ} {g : List ℕ}, g.length = w.count (a + 1) →
    (expand a w g : Multiset ℕ) = w + Multiset.replicate g.sum a
  | [], g, hg => by
    rw [List.count_nil, List.length_eq_zero_iff] at hg
    subst hg
    rfl
  | y :: ys, g, hg => by
    by_cases h : y = a + 1
    · subst h
      rw [List.count_cons, ite_eq_left (by simp)] at hg
      cases g with
      | nil => simp at hg
      | cons g0 gs =>
        rw [expand, ite_eq_left rfl, ← Multiset.coe_add, ← Multiset.cons_coe, List.tail_cons,
          coe_expand (by simpa using hg)]
        simp only [List.headD_cons, List.sum_cons, Multiset.coe_replicate,
          ← Multiset.cons_coe, Multiset.replicate_add]
        rw [Multiset.add_cons, Multiset.cons_add, add_left_comm]
    · rw [List.count_cons, ite_eq_right (by simpa using h), Nat.add_zero] at hg
      rw [expand, ite_eq_right h, ← Multiset.cons_coe, coe_expand hg, ← Multiset.cons_coe,
        Multiset.cons_add]

private theorem vn_replicate_append (a n : ℕ) {l : List ℕ} (hl : Vn l)
    (hh : ∀ x ∈ l.head?, x ≤ a + 1) : Vn (List.replicate n a ++ l) := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    apply List.IsChain.cons ih
    intro x hx
    cases n with
    | zero => exact hh x (by simpa using hx)
    | succ n =>
      rw [List.replicate_succ, List.cons_append] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      omega

private theorem vn_expand {a : ℕ} : ∀ {w : List ℕ} (g : List ℕ), Vn w → (∀ x ∈ w, a + 1 ≤ x) →
    Vn (expand a w g) ∧ ∀ x ∈ (expand a w g).head?, x = a ∨ x ∈ w.head?
  | [], _, _, _ => ⟨List.isChain_nil, by simp [expand]⟩
  | y :: ys, g, hv, hw => by
    have hy := hw y List.mem_cons_self
    have hw' : ∀ x ∈ ys, a + 1 ≤ x := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hv' := (List.isChain_cons.mp hv).2
    have hstep := (List.isChain_cons.mp hv).1
    by_cases h : y = a + 1
    · obtain ⟨ih1, ih2⟩ := vn_expand (a := a) g.tail hv' hw'
      have htail : Vn (y :: expand a ys g.tail) := by
        apply List.IsChain.cons ih1
        intro x hx
        rcases ih2 x hx with rfl | hx'
        · omega
        · exact hstep x hx'
      rw [expand, ite_eq_left h]
      refine ⟨vn_replicate_append a _ htail (by simp [h]), ?_⟩
      intro x hx
      cases hg : g.headD 0 with
      | zero => simp_all
      | succ m =>
        rw [hg, List.replicate_succ, List.cons_append] at hx
        simp_all
    · obtain ⟨ih1, ih2⟩ := vn_expand (a := a) g hv' hw'
      rw [expand, ite_eq_right h]
      refine ⟨List.IsChain.cons ih1 ?_, by simp⟩
      intro x hx
      rcases ih2 x hx with rfl | hx'
      · omega
      · exact hstep x hx'

private theorem getLast?_expand {a : ℕ} : ∀ (w g : List ℕ),
    (expand a w g).getLast? = w.getLast?
  | [], _ => rfl
  | y :: ys, g => by
    by_cases h : y = a + 1
    · rw [expand, ite_eq_left h, List.getLast?_append, List.getLast?_cons, List.getLast?_cons,
        getLast?_expand ys]
      rfl
    · rw [expand, ite_eq_right h, List.getLast?_cons, List.getLast?_cons, getLast?_expand ys]

private theorem vn_filter {a : ℕ} : ∀ {w : List ℕ}, Vn w → (∀ x ∈ w, a ≤ x) →
    Vn (w.filter (· ≠ a)) ∧ ∀ y, (∀ x ∈ w.head?, x ≤ y + 1) →
      ∀ x ∈ (w.filter (· ≠ a)).head?, x ≤ max y a + 1
  | [], _, _ => ⟨List.isChain_nil, by simp⟩
  | z :: zs, hv, hw => by
    have hz := hw z List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := vn_filter (a := a) (List.isChain_cons.mp hv).2
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hstep := (List.isChain_cons.mp hv).1
    by_cases h : z = a
    · rw [List.filter_cons, ite_eq_right (by simpa using h)]
      refine ⟨ih1, fun y hy x hx => ?_⟩
      have := ih2 z hstep x hx
      have := hy z rfl
      omega
    · rw [List.filter_cons, ite_eq_left (by simpa using h)]
      refine ⟨List.IsChain.cons ih1 fun x hx => ?_, fun y hy x hx => ?_⟩
      · have := ih2 z hstep x hx
        omega
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        have := hy z rfl
        omega

private theorem getLast?_filter_ne {a top : ℕ} {w : List ℕ} (hw : w.getLast? = some top)
    (htop : top ≠ a) : (w.filter (· ≠ a)).getLast? = some top := by
  rw [List.getLast?_filter]
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hw
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  simp [htop]

-- Deleting the copies of a smallest letter `a` below the last letter leaves a word of the other
-- letters; the copies stand in blocks immediately before the letters `a + 1`.
public theorem ncard_words_peel (a c top : ℕ) (F : Multiset ℕ) (htop : a + 1 ≤ top)
    (hF : ∀ x ∈ F, a + 1 ≤ x) :
    (words (Multiset.replicate c a + F) top).ncard =
      (words F top).ncard * (comps c (F.count (a + 1))).ncard := by
  rw [← Set.ncard_prod]
  have hgood : ∀ w ∈ words (Multiset.replicate c a + F) top, Good a w := by
    rintro w ⟨hcoe, hv, hlast⟩
    refine ⟨hv, fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : x ∈ (w : Multiset ℕ) := Multiset.mem_coe.mpr hx
      rw [hcoe, Multiset.mem_add] at hx'
      rcases hx' with hx' | hx'
      · rw [Multiset.eq_of_mem_replicate hx']
      · have := hF x hx'
        omega
    · rw [hlast, Option.mem_def, Option.some.injEq] at hx
      omega
  apply Set.ncard_congr (fun w _ => (w.filter (· ≠ a), runs a w))
  · rintro w hw
    obtain ⟨hcoe, hv, hlast⟩ := hw
    have hg := hgood w ⟨hcoe, hv, hlast⟩
    refine ⟨⟨?_, (vn_filter hv hg.2.1).1, getLast?_filter_ne hlast (by omega)⟩, ?_, ?_⟩
    · rw [← Multiset.filter_coe, hcoe, Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun x hx => by simp [Multiset.eq_of_mem_replicate hx]),
        Multiset.filter_eq_self.mpr (fun x hx => by have := hF x hx; simp; omega), zero_add]
    · rw [length_runs, ← Multiset.coe_count, hcoe, Multiset.count_add,
        Multiset.count_replicate, ite_eq_right (by omega), zero_add]
    · rw [sum_runs hg, ← Multiset.coe_count, hcoe, Multiset.count_add,
        Multiset.count_replicate_self, Multiset.count_eq_zero.mpr
          (fun hx => by have := hF a hx; omega), add_zero]
  · intro w₁ w₂ hw₁ hw₂ h
    simp only [Prod.mk.injEq] at h
    rw [← expand_filter_runs (hgood w₁ hw₁), ← expand_filter_runs (hgood w₂ hw₂), h.1, h.2]
  · rintro ⟨w, g⟩ ⟨⟨hcoe, hv, hlast⟩, hlen, hsum⟩
    have hw : ∀ x ∈ w, a + 1 ≤ x := fun x hx => hF x (by rw [← hcoe]; exact hx)
    have hlen' : g.length = w.count (a + 1) := by rw [hlen, ← Multiset.coe_count, hcoe]
    refine ⟨expand a w g, ⟨?_, (vn_expand g hv hw).1, by rw [getLast?_expand, hlast]⟩, ?_⟩
    · rw [coe_expand hlen', hcoe, hsum, add_comm]
    · simp only [Prod.mk.injEq]
      exact ⟨filter_expand g hw, runs_expand hw hlen'⟩

private theorem words_replicate {a c : ℕ} (hc : 0 < c) :
    words (Multiset.replicate c a) a = {List.replicate c a} := by
  ext w
  simp only [words, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcoe, -, -⟩
    rw [← Multiset.coe_replicate, Multiset.coe_eq_coe] at hcoe
    exact List.perm_replicate.mp hcoe
  · rintro rfl
    refine ⟨Multiset.coe_replicate _ _, ?_, by rw [List.getLast?_replicate, ite_eq_right hc.ne']⟩
    refine List.isChain_iff_getElem.mpr fun i hi => ?_
    simp

private theorem ncard_words (r : ℕ) : ∀ (a : ℕ) (c : ℕ → ℕ), (∀ m ∈ Icc a (a + r), 0 < c m) →
    (words (∑ m ∈ Icc a (a + r), Multiset.replicate (c m) m) (a + r)).ncard =
      ∏ m ∈ Ico a (a + r), (c m + c (m + 1) - 1).choose (c m) := by
  induction r with
  | zero =>
    intro a c hc
    simp only [Nat.add_zero, Icc_self, sum_singleton, Ico_self, prod_empty]
    rw [words_replicate (hc a (by simp)), Set.ncard_singleton]
  | succ r ih =>
    intro a c hc
    have hIcc : Icc a (a + (r + 1)) = insert a (Icc (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Icc]
      omega
    have hIco : Ico a (a + (r + 1)) = insert a (Ico (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Ico]
      omega
    rw [hIcc, sum_insert (by simp), hIco, prod_insert (by simp),
      show a + (r + 1) = a + 1 + r by omega]
    have hF : ∀ x ∈ ∑ m ∈ Icc (a + 1) (a + 1 + r), Multiset.replicate (c m) m, a + 1 ≤ x := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
      rw [Multiset.eq_of_mem_replicate hxm]
      exact (mem_Icc.mp hm).1
    have hcount : (∑ m ∈ Icc (a + 1) (a + 1 + r), Multiset.replicate (c m) m).count (a + 1) =
        c (a + 1) := by
      rw [Multiset.count_sum', sum_eq_single (a + 1)]
      · simp
      · intro m _ hm
        rw [Multiset.count_replicate, ite_eq_right hm]
      · intro h
        exact absurd (by simp : a + 1 ∈ Icc (a + 1) (a + 1 + r)) h
    rw [ncard_words_peel a (c a) _ _ (by omega) hF, ih (a + 1) c (fun m hm => hc m (by
      simp only [mem_Icc] at hm ⊢; omega)), hcount]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hc (a + 1) (by simp)).ne'
    rw [hk, ncard_comps k (c a), mul_comm, show c a + (k + 1) - 1 = c a + k by omega]

-- Unlike `words`, these arrangements have no prescribed last letter.
public def freeWords (F : Multiset ℕ) : Set (List ℕ) :=
  {w | (w : Multiset ℕ) = F ∧ Vn w}

-- A sentinel `a + 1` makes a trailing run of `a`s peel just like the other runs.
public theorem ncard_freeWords_eq_words (a : ℕ) (F : Multiset ℕ) (hF : ∀ x ∈ F, a ≤ x) :
    (freeWords F).ncard = (words (F + {a + 1}) (a + 1)).ncard := by
  apply Set.ncard_congr (fun w _ => w ++ [a + 1])
  · rintro w ⟨hcoe, hv⟩
    refine ⟨by rw [← Multiset.coe_add, hcoe, Multiset.coe_singleton], ?_, by simp⟩
    apply hv.append (by simp)
    intro x hx y hy
    have hxF : x ∈ F := hcoe ▸ Multiset.mem_coe.mpr (List.mem_of_mem_getLast? hx)
    have := hF x hxF
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    omega
  · intro u v _ _ h
    exact (List.append_left_inj _).mp h
  · rintro w ⟨hcoe, hv, hlast⟩
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [← Multiset.coe_add, Multiset.coe_singleton, add_left_inj] at hcoe
    exact ⟨u, ⟨hcoe, hv.left_of_append⟩, rfl⟩

-- The arrangements of `b m` copies of each `m` from `a` to `a + r` with steps up by at most one
-- number `∏ C(b m + b (m + 1), b m)`.
public theorem ncard_freeWords (r : ℕ) : ∀ (a : ℕ) (b : ℕ → ℕ),
    (freeWords (∑ m ∈ Icc a (a + r), Multiset.replicate (b m) m)).ncard =
      ∏ m ∈ Ico a (a + r), (b m + b (m + 1)).choose (b m) := by
  induction r with
  | zero =>
    intro a b
    simp only [Nat.add_zero, Icc_self, sum_singleton, Ico_self, prod_empty]
    have h : freeWords (Multiset.replicate (b a) a) = {List.replicate (b a) a} := by
      ext w
      simp only [freeWords, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hcoe, _⟩
        rw [← Multiset.coe_replicate, Multiset.coe_eq_coe] at hcoe
        exact List.perm_replicate.mp hcoe
      · rintro rfl
        refine ⟨Multiset.coe_replicate _ _, List.isChain_iff_getElem.mpr fun i hi => ?_⟩
        simp
    rw [h, Set.ncard_singleton]
  | succ r ih =>
    intro a b
    have hIcc : Icc a (a + (r + 1)) = insert a (Icc (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Icc]
      omega
    have hIco : Ico a (a + (r + 1)) = insert a (Ico (a + 1) (a + 1 + r)) := by
      ext m
      simp only [mem_insert, mem_Ico]
      omega
    let F := ∑ m ∈ Icc (a + 1) (a + 1 + r), Multiset.replicate (b m) m
    have hF : ∀ x ∈ F, a + 1 ≤ x := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hx
      rw [Multiset.eq_of_mem_replicate hxm]
      exact (mem_Icc.mp hm).1
    have hcount : F.count (a + 1) = b (a + 1) := by
      dsimp only [F]
      rw [Multiset.count_sum', sum_eq_single (a + 1)]
      · simp
      · intro m _ hm
        rw [Multiset.count_replicate, ite_eq_right hm]
      · intro h
        exact absurd (by simp : a + 1 ∈ Icc (a + 1) (a + 1 + r)) h
    have hall : ∀ x ∈ Multiset.replicate (b a) a + F, a ≤ x := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]
      · exact (hF x hx).trans' (Nat.le_succ a)
    have hsentinel : ∀ x ∈ F + {a + 1}, a + 1 ≤ x := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hF x hx
      · rw [Multiset.mem_singleton.mp hx]
    rw [hIcc, sum_insert (by simp), hIco, prod_insert (by simp)]
    change (freeWords (Multiset.replicate (b a) a + F)).ncard = _
    rw [ncard_freeWords_eq_words a _ hall, add_assoc, ncard_words_peel a (b a) _ _ le_rfl hsentinel,
      ← ncard_freeWords_eq_words a F (fun x hx => (hF x hx).trans' (Nat.le_succ a)),
      Multiset.count_add, hcount, Multiset.count_singleton_self, ncard_comps, mul_comm]
    rw [ih a.succ b]

/-! ### From partitions to words -/

open YoungDiagram

private theorem coe_rowLens {n : ℕ} (β : Nat.Partition n) :
    ((ofPartition β).rowLens : Multiset ℕ) = β.parts := by
  rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

private theorem rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 := by
  by_contra h
  exact absurd (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)))
    (not_lt.mpr hi)

-- The diagonal sequence counts the rows `i < k` whose last cell lies on a diagonal `≥ k`.
public theorem diagonalSequence_eq {n : ℕ} (β : Nat.Partition n) (k : ℕ) :
    diagonalSequence β.parts k =
      ((range k).filter fun i => k ≤ (ofPartition β).rowLen i + i).card := by
  have hrows : Icc 1 k = (range k).map (addRightEmbedding 1) := by
    ext i
    simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
    constructor
    · intro h
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hparts : β.parts = (Multiset.range ((ofPartition β).colLen 0)).map
      (ofPartition β).rowLen := by
    rw [← coe_rowLens, rowLens, ← Multiset.map_coe, Multiset.coe_range]
  rw [diagonalSequence, hrows, filter_map, card_map, hparts]
  congr 1
  apply filter_congr
  intro i hi
  have hik := mem_range.mp hi
  simp only [Function.comp_apply, addRightEmbedding_apply]
  rw [show k + 1 - (i + 1) = k - i by omega, Nat.add_one_le_iff,
    diagonalSequence_max_eq_min_and_multiset.lt_count_rows
      (fun _ _ h => (ofPartition β).rowLen_anti _ _ h)]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨?_, by omega⟩
    by_contra hc
    rw [rowLen_eq_zero (not_lt.mp hc)] at h
    omega

-- The diagonals on which the rows `0, …, L` end.
public def rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) : List ℕ :=
  (List.range (L + 1)).map fun i => (ofPartition β).rowLen i + i

-- The word of row ends has one letter for each of the rows `0, …, L`.
public theorem length_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) :
    (rowEnds β L).length = L + 1 := by
  simp [rowEnds]

-- Letter `i` of the word is the diagonal on which row `i` ends.
public theorem getElem_rowEnds {n : ℕ} (β : Nat.Partition n) (L i : ℕ)
    (hi : i < (rowEnds β L).length) :
    (rowEnds β L)[i] = (ofPartition β).rowLen i + i := by
  simp [rowEnds]

private theorem vn_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) : Vn (rowEnds β L) := by
  refine List.isChain_iff_getElem.mpr fun i hi => ?_
  rw [getElem_rowEnds, getElem_rowEnds]
  have := (ofPartition β).rowLen_anti i (i + 1) (by omega)
  omega

private theorem getLast?_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ) :
    (rowEnds β L).getLast? = some ((ofPartition β).rowLen L + L) := by
  simp [rowEnds, List.getLast?_map, List.getLast?_range]

-- If diagonal `L + 1` is empty, each row `i ≤ L` ends on a diagonal at most `L`.
public theorem add_le_of_diagonalSequence {n : ℕ} {β : Nat.Partition n} {L : ℕ}
    (h : diagonalSequence β.parts (L + 1) = 0) {i : ℕ} (hi : i ≤ L) :
    (ofPartition β).rowLen i + i ≤ L := by
  rw [diagonalSequence_eq, card_eq_zero, filter_eq_empty_iff] at h
  have := h (mem_range.mpr (by omega : i < L + 1))
  omega

-- If diagonal `L + 1` is empty, every row from row `L` on is empty.
public theorem rowLen_eq_zero_of_diagonalSequence {n : ℕ} {β : Nat.Partition n} {L : ℕ}
    (h : diagonalSequence β.parts (L + 1) = 0) {i : ℕ} (hi : L ≤ i) :
    (ofPartition β).rowLen i = 0 := by
  have h1 := add_le_of_diagonalSequence h le_rfl
  have h2 := (ofPartition β).rowLen_anti L i hi
  omega

-- Among the letters at least `k`, the rows `i < k` give `d_k`; each row `i ≥ k` is one more.
private theorem countP_rowEnds {n : ℕ} (β : Nat.Partition n) (L : ℕ)
    (hfit : ∀ i, L < i → (ofPartition β).rowLen i = 0) (k : ℕ) :
    (rowEnds β L : Multiset ℕ).countP (k ≤ ·) = diagonalSequence β.parts k + (L + 1 - k) := by
  rw [rowEnds, ← Multiset.map_coe, Multiset.coe_range, Multiset.countP_map,
    diagonalSequence_eq]
  change ((range (L + 1)).filter fun i => k ≤ (ofPartition β).rowLen i + i).card = _
  have hsplit : (range (L + 1)).filter (fun i => k ≤ (ofPartition β).rowLen i + i) =
      (range k).filter (fun i => k ≤ (ofPartition β).rowLen i + i) ∪ Ico k (L + 1) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hik : i < k
      · exact Or.inl ⟨hik, h2⟩
      · exact Or.inr ⟨by omega, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨?_, h2⟩
        by_contra hc
        have := hfit i (by omega)
        omega
      · exact ⟨h2, by omega⟩
  rw [hsplit, card_union_of_disjoint, Nat.card_Ico]
  rw [disjoint_left]
  intro i h1 h2
  simp only [mem_filter, mem_range, mem_Ico] at h1 h2
  omega

private theorem countP_le_eq (M : Multiset ℕ) (m : ℕ) :
    M.countP (m ≤ ·) = M.count m + M.countP (m + 1 ≤ ·) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.countP_cons, Multiset.count_cons, Multiset.countP_cons, ih]
    split_ifs <;> omega

private theorem eq_of_countP_le {M N : Multiset ℕ}
    (h : ∀ k, M.countP (k ≤ ·) = N.countP (k ≤ ·)) : M = N := by
  ext m
  have h1 := countP_le_eq M m
  have h2 := countP_le_eq N m
  have h3 := h m
  have h4 := h (m + 1)
  omega

private theorem sum_map_range (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem card_eq_sum_rowLen {μ : YoungDiagram} {N : ℕ}
    (h : ∀ i, N ≤ i → μ.rowLen i = 0) : μ.card = ∑ i ∈ range N, μ.rowLen i := by
  have hcol : μ.colLen 0 ≤ N := by
    by_contra hc
    have hmem : (N, 0) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    have := mem_iff_lt_rowLen.mp hmem
    rw [h N le_rfl] at this
    omega
  rw [← sum_rowLens_eq_card, rowLens, sum_map_range]
  apply sum_subset (range_subset_range.mpr hcol)
  intro i _ hi
  exact rowLen_eq_zero (not_lt.mp (by simpa using hi))

private theorem getElem_le_add {w : List ℕ} (hw : Vn w) {i : ℕ} :
    ∀ {j : ℕ} (hij : i ≤ j) (hj : j < w.length), w[j] ≤ w[i]'(by omega) + (j - i)
  | 0, hij, hj => by
    obtain rfl : i = 0 := by omega
    omega
  | j + 1, hij, hj => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · omega
    · have ih := getElem_le_add hw (i := i) (j := j) (by omega) (by omega)
      have hs := List.isChain_iff_getElem.mp hw j hj
      omega

private theorem rowLen_ofRowLens_getD {l : List ℕ} (hl : l.SortedGE) (i : ℕ) :
    (ofRowLens l hl).rowLen i = l.getD i 0 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact rowLen_ofRowLens ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    by_contra h
    have hmem := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
    rw [mem_ofRowLens] at hmem
    obtain ⟨h', _⟩ := hmem
    exact hi h'

-- The partitions in the class of `p` correspond to the words with the letters of
-- `rowEnds p L` that end at `L`.
public theorem rowEnds_bijOn {n : ℕ} (p : Nat.Partition n) (L : ℕ)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    Set.BijOn (fun β => rowEnds β L) (↑(diagonalClass p) : Set (Nat.Partition n))
      (words (rowEnds p L) L) := by
  have hfit : ∀ {β : Nat.Partition n}, β ∈ diagonalClass p →
      ∀ i, L ≤ i → (ofPartition β).rowLen i = 0 := by
    intro β hβ i hi
    rw [mem_diagonalClass_iff] at hβ
    exact rowLen_eq_zero_of_diagonalSequence (by rw [hβ]; exact hL') hi
  have hfitp : ∀ i, L ≤ i → (ofPartition p).rowLen i = 0 :=
    fun i hi => rowLen_eq_zero_of_diagonalSequence hL' hi
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    have hβ' := mem_diagonalClass_iff.mp hβ
    refine ⟨eq_of_countP_le fun k => ?_, vn_rowEnds β L, ?_⟩
    · rw [countP_rowEnds β L (fun i hi => hfit hβ i hi.le),
        countP_rowEnds p L (fun i hi => hfitp i hi.le), hβ']
    · rw [getLast?_rowEnds, hfit hβ L le_rfl, Nat.zero_add]
  · intro β hβ γ hγ h
    have hrow : ∀ i, (ofPartition β).rowLen i = (ofPartition γ).rowLen i := by
      intro i
      by_cases hi : i ≤ L
      · have h1 := getElem_rowEnds β L i (by rw [length_rowEnds]; omega)
        have h2 := getElem_rowEnds γ L i (by rw [length_rowEnds]; omega)
        simp only [h] at h1
        omega
      · rw [hfit hβ i (by omega), hfit hγ i (by omega)]
    have hμ : ofPartition β = ofPartition γ := by
      apply YoungDiagram.ext
      ext ⟨i, j⟩
      change (i, j) ∈ ofPartition β ↔ (i, j) ∈ ofPartition γ
      rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hrow]
    exact Nat.Partition.ext (by rw [← coe_rowLens, ← coe_rowLens γ, hμ])
  · rintro w ⟨hcoe, hv, hlast⟩
    have hlen : w.length = L + 1 := by
      rw [← Multiset.coe_card, hcoe, Multiset.coe_card, length_rowEnds]
    have hwL : w[L]'(by omega) = L := by
      rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    have hge : ∀ i (hi : i < w.length), i ≤ w[i] := by
      intro i hi
      have := getElem_le_add hv (i := i) (j := L) (by omega) (by omega)
      omega
    set f : ℕ → ℕ := fun i => w.getD i 0 - i with hf
    have hanti : Antitone f := by
      intro i j hij
      simp only [hf]
      by_cases hj : j < w.length
      · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
        have := getElem_le_add hv hij hj
        omega
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
        omega
    set l := (List.range (L + 1)).map f with hl
    have hsorted : l.SortedGE := by
      apply List.Pairwise.sortedGE
      rw [hl, List.pairwise_map]
      exact List.pairwise_lt_range.imp fun hij => hanti hij.le
    set μ := ofRowLens l hsorted
    have hrow : ∀ i, μ.rowLen i = if i < L + 1 then w.getD i 0 - i else 0 := by
      intro i
      rw [rowLen_ofRowLens_getD]
      split_ifs with hi
      · rw [List.getD_eq_getElem _ _ (by simpa [hl] using hi)]
        simp [hl, hf]
      · rw [List.getD_eq_default _ _ (by simp [hl]; omega)]
    have hcard : μ.card = n := by
      have hzero : ∀ i, L + 1 ≤ i → μ.rowLen i = 0 := fun i hi => by
        rw [hrow, ite_eq_right (by omega)]
      have hzerop : ∀ i, L + 1 ≤ i → (ofPartition p).rowLen i = 0 :=
        fun i hi => hfitp i (by omega)
      rw [card_eq_sum_rowLen hzero]
      have hn := card_eq_sum_rowLen hzerop
      rw [card_ofPartition] at hn
      have hsum : w.sum = (rowEnds p L).sum := by
        rw [← Multiset.sum_coe, hcoe, Multiset.sum_coe]
      have hw : w = (List.range (L + 1)).map fun i => w.getD i 0 := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem _ _ h1]
      rw [hw, rowEnds, sum_map_range, sum_map_range, sum_add_distrib] at hsum
      have h1 : ∑ i ∈ range (L + 1), μ.rowLen i + ∑ i ∈ range (L + 1), i =
          ∑ i ∈ range (L + 1), w.getD i 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [hrow, ite_eq_left hi', List.getD_eq_getElem _ _ (by omega)]
        have := hge i (by omega)
        omega
      omega
    set β := μ.toPartition hcard
    have hμβ : ofPartition β = μ := ofPartition_toPartition hcard
    have hends : rowEnds β L = w := by
      apply List.ext_getElem (by rw [length_rowEnds, hlen])
      intro i h1 h2
      rw [getElem_rowEnds, hμβ, hrow, ite_eq_left (by rw [length_rowEnds] at h1; exact h1),
        List.getD_eq_getElem _ _ h2]
      have := hge i h2
      omega
    refine ⟨β, mem_diagonalClass_iff.mpr (funext fun k => ?_), hends⟩
    have hfitβ : ∀ i, L < i → (ofPartition β).rowLen i = 0 := by
      intro i hi
      rw [hμβ, hrow, ite_eq_right (by omega)]
    have h1 := countP_rowEnds β L hfitβ k
    have h2 := countP_rowEnds p L (fun i hi => hfitp i hi.le) k
    rw [hends, hcoe] at h1
    omega

private theorem card_diagonalClass_eq_ncard_words {n : ℕ} (p : Nat.Partition n) (L : ℕ)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    (diagonalClass p).card = (words (rowEnds p L) L).ncard := by
  rw [← Set.ncard_coe_finset]
  exact (rowEnds_bijOn p L hL').ncard_eq

private theorem getLast?_cons_of_ne_nil {y : ℕ} {ys : List ℕ} (h : ys ≠ []) :
    (y :: ys).getLast? = ys.getLast? := by
  rw [List.getLast?_cons]
  cases hl : ys.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h
  | some t => rfl

-- A word whose steps go up by at most one and which ends at `top` takes every value between
-- any of its letters and `top`.
private theorem mem_of_le_of_le {m top : ℕ} : ∀ {w : List ℕ} {x : ℕ}, Vn w → x ∈ w →
    w.getLast? = some top → x ≤ m → m ≤ top → m ∈ w
  | [], _, _, hx, _, _, _ => absurd hx List.not_mem_nil
  | y :: ys, x, hv, hx, hlast, hxm, hmt => by
    rcases List.mem_cons.mp hx with rfl | hx
    · by_cases hm : m = x
      · exact hm ▸ List.mem_cons_self
      · have hne : ys ≠ [] := by
          rintro rfl
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          omega
        obtain ⟨z, zs, hzs⟩ := List.exists_cons_of_ne_nil hne
        have hz : z ≤ x + 1 := (List.isChain_cons.mp hv).1 z (by simp [hzs])
        apply List.mem_cons_of_mem
        apply mem_of_le_of_le (List.isChain_cons.mp hv).2 (x := z) (by simp [hzs])
          (by rw [← getLast?_cons_of_ne_nil hne]; exact hlast) (by omega) hmt
    · have hne : ys ≠ [] := List.ne_nil_of_mem hx
      exact List.mem_cons_of_mem _ (mem_of_le_of_le (List.isChain_cons.mp hv).2 hx
        (by rw [← getLast?_cons_of_ne_nil hne]; exact hlast) hxm hmt)

private theorem staircase_le_last {n : ℕ} {p : Nat.Partition n} {q L : ℕ}
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hL' : diagonalSequence p.parts (L + 1) = 0) : q ≤ L := by
  by_contra h
  have := hq (L + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  omega

-- Each letter on the decreasing side occurs once more than the drop of the diagonal sequence.
public theorem rowEnds_eq_sum_replicate {n : ℕ} (p : Nat.Partition n) (q L : ℕ)
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    (rowEnds p L : Multiset ℕ) = ∑ m ∈ Icc q L, Multiset.replicate
      (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1) m := by
  have hfitp : ∀ i, L ≤ i → (ofPartition p).rowLen i = 0 :=
    fun i hi => rowLen_eq_zero_of_diagonalSequence hL' hi
  have hqL := staircase_le_last hq hL'
  -- Every letter of the word of `p` lies between `q` and `L`.
  have hmem : ∀ x ∈ rowEnds p L, q ≤ x ∧ x ≤ L := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    refine ⟨?_, add_le_of_diagonalSequence hL' (by omega)⟩
    by_cases hiq : i < q
    · have hdq : diagonalSequence p.parts q = q := hq q (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [diagonalSequence_eq] at hdq
      exact filter_card_eq (hdq.trans (card_range q).symm) i (mem_range.mpr hiq)
    · omega
  -- Some letter is at most `q`.
  obtain ⟨i₀, hi₀, hv₀⟩ : ∃ i < q + 1, (ofPartition p).rowLen i + i ≤ q := by
    by_contra! h
    have hall : ∀ i ∈ range (q + 1), q + 1 ≤ (ofPartition p).rowLen i + i :=
      fun i hi => h i (mem_range.mp hi)
    exact hq' (by rw [diagonalSequence_eq, filter_true_of_mem hall, card_range])
  have hx₀ : (ofPartition p).rowLen i₀ + i₀ ∈ rowEnds p L :=
    List.mem_map.mpr ⟨i₀, List.mem_range.mpr (by omega), rfl⟩
  have hlastp : (rowEnds p L).getLast? = some L := by
    rw [getLast?_rowEnds, hfitp L le_rfl, Nat.zero_add]
  have hcount : ∀ m ≤ L, (rowEnds p L : Multiset ℕ).count m =
      diagonalSequence p.parts m + 1 - diagonalSequence p.parts (m + 1) := by
    intro m hm
    have h1 := countP_rowEnds p L (fun i hi => hfitp i hi.le) m
    have h2 := countP_rowEnds p L (fun i hi => hfitp i hi.le) (m + 1)
    have h3 := countP_le_eq (rowEnds p L : Multiset ℕ) m
    omega
  -- After the staircase the diagonal sequence does not increase.
  have hanti : ∀ m ∈ Icc q L, diagonalSequence p.parts (m + 1) ≤ diagonalSequence p.parts m := by
    intro m hm
    obtain ⟨hqm, hmL⟩ := mem_Icc.mp hm
    rcases eq_or_lt_of_le hmL with rfl | hmL'
    · rw [hL']
      exact (Nat.pos_of_ne_zero hL).le
    have hin := mem_of_le_of_le (vn_rowEnds p L) hx₀ hlastp (by omega) hmL'.le
    have h1 := hcount m hmL'.le
    have h2 : 0 < (rowEnds p L : Multiset ℕ).count m :=
      Multiset.count_pos.mpr (Multiset.mem_coe.mpr hin)
    omega
  ext m
  rw [Multiset.count_sum']
  by_cases hm : m ∈ Icc q L
  · rw [sum_eq_single m (fun j _ hj => by rw [Multiset.count_replicate, ite_eq_right hj])
      (fun h => absurd hm h), Multiset.count_replicate_self, hcount m (mem_Icc.mp hm).2]
    have := hanti m hm
    omega
  · rw [sum_eq_zero (fun j hj => by
      rw [Multiset.count_replicate, ite_eq_right (by rintro rfl; exact hm hj)])]
    rw [Multiset.count_eq_zero, Multiset.mem_coe]
    intro hin
    exact hm (mem_Icc.mpr (hmem m hin))

-- The first column has one cell for each part.
public theorem colLen_zero_eq_card_parts {n : ℕ} (β : Nat.Partition n) :
    (ofPartition β).colLen 0 = β.parts.card := by
  rw [← length_rowLens, ← coe_rowLens, Multiset.coe_card]

-- The first row is longest, with length zero for the empty diagram.
private theorem rowLen_zero_eq_sup_parts {n : ℕ} (p : Nat.Partition n) :
    (ofPartition p).rowLen 0 = p.parts.sup := by
  let μ := ofPartition p
  rw [← coe_rowLens p]
  change μ.rowLen 0 = (μ.rowLens : Multiset ℕ).sup
  apply le_antisymm
  · by_cases h : 0 < μ.rowLen 0
    · apply Multiset.le_sup
      have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr hcol, rfl⟩
    · exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)
  · apply Multiset.sup_le.mpr
    intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (show b ∈ μ.rowLens from hb)
    exact μ.rowLen_anti 0 i (Nat.zero_le i)

private theorem le_card_parts_of_staircase {n : ℕ} {β : Nat.Partition n} {q : ℕ}
    (hq : ∀ j ∈ Icc 1 q, diagonalSequence β.parts j = j) : q ≤ β.parts.card := by
  by_contra! h
  have hd := hq q (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [diagonalSequence_eq] at hd
  have hrow := filter_card_eq (hd.trans (card_range q).symm) β.parts.card (mem_range.mpr h)
  rw [rowLen_eq_zero (colLen_zero_eq_card_parts β).le, Nat.zero_add] at hrow
  omega

-- The zero rows contribute the fixed suffix `q, q + 1, …, L`.
public theorem drop_rowEnds_eq_range_iff {n : ℕ} (β : Nat.Partition n) {q L : ℕ} (hqL : q ≤ L) :
    (rowEnds β L).drop q = List.range' q (L + 1 - q) ↔ β.parts.card ≤ q := by
  constructor
  · intro h
    have hi : q < (rowEnds β L).length := by rw [length_rowEnds]; omega
    have hhead := congrArg List.head? h
    rw [List.drop_eq_getElem_cons hi, List.head?_cons, List.head?_range',
      ite_eq_right (by omega), Option.some.injEq, getElem_rowEnds] at hhead
    by_contra! hc
    have hpos := mem_iff_lt_rowLen.mp
      (mem_iff_lt_colLen.mpr (by simpa only [colLen_zero_eq_card_parts] using hc) :
        (q, 0) ∈ ofPartition β)
    omega
  · intro h
    apply List.ext_getElem (by rw [List.length_drop, length_rowEnds, List.length_range'])
    intro i _ _
    rw [List.getElem_drop, getElem_rowEnds, List.getElem_range'_1,
      rowLen_eq_zero (by rw [colLen_zero_eq_card_parts]; omega), Nat.zero_add]

-- Removing the fixed suffix subtracts one copy of each letter between `q` and `L`.
private theorem card_diagonalClass_filter_eq_ncard_freeWords {n : ℕ} (p : Nat.Partition n)
    (q L : ℕ) (hq : ∀ j ∈ Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    ((diagonalClass p).filter fun β => β.parts.card = q).card =
      (freeWords (∑ m ∈ Icc q L, Multiset.replicate
        (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1)) m)).ncard := by
  have hqL := staircase_le_last hq hL'
  let F := ∑ m ∈ Icc q L, Multiset.replicate
    (diagonalSequence p.parts m - diagonalSequence p.parts (m + 1)) m
  let t := List.range' q (L + 1 - q)
  have ht : (t : Multiset ℕ) = (Icc q L).val := by
    have heq : t.toFinset = Icc q L := by
      ext m
      simp only [t, List.mem_toFinset, List.mem_range', Nat.one_mul, mem_Icc]
      exact ⟨fun ⟨i, _, _⟩ => by omega, fun h => ⟨m - q, by omega, by omega⟩⟩
    rw [← heq, List.toFinset_val, List.dedup_eq_self.mpr (by simp [t, List.nodup_range'])]
  have hF : (rowEnds p L : Multiset ℕ) = F + t := by
    rw [rowEnds_eq_sum_replicate p q L hq hq' hL hL', ht, ← sum_multiset_singleton]
    simp only [F, Multiset.replicate_add, Multiset.replicate_one, sum_add_distrib]
  have hlenF : F.card = q := by
    have h := congrArg Multiset.card hF
    simp only [Multiset.coe_card, length_rowEnds, Multiset.card_add, t, List.length_range'] at h
    omega
  have hsplit (β : Nat.Partition n) (hβ : β.parts.card ≤ q) :
      (rowEnds β L).take q ++ t = rowEnds β L := by
    change (rowEnds β L).take q ++ List.range' q (L + 1 - q) = rowEnds β L
    rw [← (drop_rowEnds_eq_range_iff β hqL).mpr hβ, List.take_append_drop]
  have hb := rowEnds_bijOn p L hL'
  rw [← Set.ncard_coe_finset]
  change _ = (freeWords F).ncard
  apply Set.ncard_congr (fun β _ => (rowEnds β L).take q)
  · intro β hβ
    obtain ⟨hβ, hcard⟩ := mem_filter.mp hβ
    obtain ⟨hcoe, hv, _⟩ := hb.mapsTo hβ
    have he := congrArg (fun w : List ℕ => (w : Multiset ℕ)) (hsplit β hcard.le)
    rw [← Multiset.coe_add, hcoe, hF, add_left_inj] at he
    exact ⟨he, hv.take q⟩
  · intro β γ hβ hγ heq
    obtain ⟨hβ, hβq⟩ := mem_filter.mp hβ
    obtain ⟨hγ, hγq⟩ := mem_filter.mp hγ
    apply hb.injOn hβ hγ
    change rowEnds β L = rowEnds γ L
    rw [← hsplit β hβq.le, ← hsplit γ hγq.le, heq]
  · rintro u ⟨hu, hv⟩
    have hlen : u.length = q := by rw [← Multiset.coe_card, hu, hlenF]
    have htlast : t.getLast? = some L := by
      rw [List.getLast?_eq_getElem?, show t.length - 1 = L - q by simp [t]; omega,
        List.getElem?_eq_getElem (by simp [t]; omega)]
      simp only [t, List.getElem_range'_1]
      congr 1
      omega
    have htchain : Vn t := by
      apply List.isChain_iff_getElem.mpr
      intro i _
      simp only [t, List.getElem_range'_1]
      omega
    have hchain : Vn (u ++ t) := by
      apply hv.append htchain
      intro x hx y hy
      have hxF : x ∈ F := hu ▸ Multiset.mem_coe.mpr (List.mem_of_mem_getLast? hx)
      obtain ⟨m, hm, hxm⟩ := Multiset.mem_sum.mp hxF
      have hxm := Multiset.eq_of_mem_replicate hxm
      have hhead : t.head? = some q := by
        change (List.range' q (L + 1 - q)).head? = some q
        rw [List.head?_range', ite_eq_right (by omega)]
      rw [hhead] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      have := (mem_Icc.mp hm).1
      omega
    obtain ⟨β, hβ, hends⟩ := hb.surjOn (a := u ++ t)
      ⟨by rw [← Multiset.coe_add, hu, hF], hchain, by simp [List.getLast?_append, htlast]⟩
    change rowEnds β L = u ++ t at hends
    have hle : β.parts.card ≤ q := (drop_rowEnds_eq_range_iff β hqL).mp (by
      rw [hends, List.drop_left' hlen])
    have hge : q ≤ β.parts.card := le_card_parts_of_staircase (by
      rw [mem_diagonalClass_iff.mp hβ]
      exact hq)
    exact ⟨β, mem_filter.mpr ⟨hβ, le_antisymm hle hge⟩, by rw [hends, List.take_left' hlen]⟩

/-! ### The distinct-parts representative -/

-- A strict drop between successive positive row lengths is exactly a weak drop
-- between their end diagonals, since the row index increases by one.
private theorem sortedGE_take_rowEnds_iff {n : ℕ} (p : Nat.Partition n) {L : ℕ}
    (hL : p.parts.card ≤ L) :
    ((rowEnds p L).take p.parts.card).SortedGE ↔ p.parts.Nodup := by
  let rows := (ofPartition p).rowLens
  let ends := (rowEnds p L).take p.parts.card
  have hr : rows.length = p.parts.card := by rw [← Multiset.coe_card, coe_rowLens]
  have he : ends.length = p.parts.card := by
    rw [List.length_take, length_rowEnds, min_eq_left (by omega)]
  have hget (i : ℕ) (hi : i < p.parts.card) :
      ends[i]'(by omega) = rows[i]'(by omega) + i := by
    simp only [ends, List.getElem_take, getElem_rowEnds, rows, rowLens, List.getElem_map,
      List.getElem_range]
  have hs : rows.SortedGE := by
    dsimp only [rows]
    rw [rowLens_ofPartition_eq_sort_parts]
    exact (Multiset.pairwise_sort _ _).sortedGE
  have hn : rows.SortedGT ↔ p.parts.Nodup := by
    rw [List.sortedGT_iff_nodup_and_sortedGE, ← Multiset.coe_nodup, coe_rowLens, and_iff_left hs]
  change ends.SortedGE ↔ p.parts.Nodup
  simp only [← hn, List.sortedGE_iff_isChain, List.sortedGT_iff_isChain, List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have hle := h i (by omega)
    rw [hget i (by omega), hget (i + 1) (by omega)] at hle
    omega
  · intro h i hi
    have hlt := h i (by omega)
    rw [hget i (by omega), hget (i + 1) (by omega)]
    omega

-- The first zero row gives the least end diagonal of a distinct-parts partition.
private theorem isLeast_rowEnds_of_nodup {n : ℕ} (p : Nat.Partition n) {L : ℕ}
    (hL : p.parts.card ≤ L) (hp : p.parts.Nodup) :
    IsLeast {x | x ∈ rowEnds p L} p.parts.card := by
  let q := p.parts.card
  have hdrop := (drop_rowEnds_eq_range_iff p hL).mpr le_rfl
  have hsplit : (rowEnds p L).take q ++ List.range' q (L + 1 - q) = rowEnds p L := by
    rw [← hdrop, List.take_append_drop]
  have hs := (sortedGE_take_rowEnds_iff p hL).mpr hp
  have hlen : ((rowEnds p L).take q).length = q := by
    rw [List.length_take, length_rowEnds, min_eq_left (by omega)]
  have hmem (x : ℕ) : x ∈ List.range' q (L + 1 - q) ↔ q ≤ x ∧ x ≤ L := by
    simp only [List.mem_range'_1]
    omega
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, ← hsplit]
    exact List.mem_append_right _ ((hmem q).mpr ⟨le_rfl, hL⟩)
  · intro x hx
    rw [Set.mem_ofPred_eq, ← hsplit, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj : q - 1 < ((rowEnds p L).take q).length := by omega
      have hlast : q ≤ ((rowEnds p L).take q)[q - 1] := by
        rw [List.getElem_take, getElem_rowEnds]
        have hpos : 0 < (ofPartition p).rowLen (q - 1) := mem_iff_lt_rowLen.mp
          (mem_iff_lt_colLen.mpr (by rw [colLen_zero_eq_card_parts]; omega) :
            (q - 1, 0) ∈ ofPartition p)
        omega
      rcases eq_or_lt_of_le (show i ≤ q - 1 by omega) with rfl | hij
      · exact hlast
      · exact hlast.trans (List.pairwise_iff_getElem.mp hs.pairwise i (q - 1) hi hj hij)
    · exact ((hmem x).mp hx).1

-- Remove a copy of each letter from the minimum through L, then sort the remainder
-- in descending order and append those removed letters in ascending order.
private theorem existsUnique_distinct_in_diagonalClass {n : ℕ} (p : Nat.Partition n) :
    ∃! β, β ∈ diagonalClass p ∧ β.parts.Nodup := by
  let L := (ofPartition p).rowLen 0 + (ofPartition p).colLen 0
  have hL' : diagonalSequence p.parts (L + 1) = 0 := by
    rw [diagonalSequence_eq, card_eq_zero, filter_eq_empty_iff]
    intro i hi
    have hi' := mem_range.mp hi
    by_cases h : i < (ofPartition p).colLen 0
    · have := (ofPartition p).rowLen_anti 0 i (Nat.zero_le _)
      dsimp [L]
      omega
    · rw [rowLen_eq_zero (not_lt.mp h), Nat.zero_add]
      exact not_le_of_gt hi'
  have hb := rowEnds_bijOn p L hL'
  obtain ⟨_, hc, hl⟩ : rowEnds p L ∈ words (rowEnds p L) L := hb.mapsTo (mem_diagonalClass_self p)
  let F : Multiset ℕ := rowEnds p L
  let s := (rowEnds p L).toFinset
  have hs : s.Nonempty := ⟨L, List.mem_toFinset.mpr (List.mem_of_mem_getLast? hl)⟩
  let q := s.min' hs
  have hqmem : q ∈ rowEnds p L := List.mem_toFinset.mp (s.min'_mem hs)
  have hmin {x : ℕ} (hx : x ∈ F) : q ≤ x := s.min'_le _ (List.mem_toFinset.mpr hx)
  have hqL : q ≤ L := hmin (List.mem_of_mem_getLast? hl)
  let t := List.range' q (L + 1 - q)
  have hmem (x : ℕ) : x ∈ t ↔ q ≤ x ∧ x ≤ L := by
    simp only [t, List.mem_range'_1]
    omega
  have ht : (t : Multiset ℕ) ≤ F :=
    (Multiset.le_iff_subset (by simp [t, List.nodup_range'])).mpr fun x hx => by
      obtain ⟨hqx, hxL⟩ := (hmem x).mp hx
      exact mem_of_le_of_le hc hqmem hl hqx hxL
  let u := (F - (t : Multiset ℕ)).sort (· ≥ ·)
  have hu : (u : Multiset ℕ) + (t : Multiset ℕ) = F := by
    rw [Multiset.sort_eq, tsub_add_cancel_of_le ht]
  have hlen : u.length = q := by
    have h := congrArg Multiset.card hu
    simp only [Multiset.card_add, Multiset.coe_card, F, length_rowEnds, t, List.length_range'] at h
    omega
  have hus : u.SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  have htlast : t.getLast? = some L := by
    rw [List.getLast?_eq_getElem?, show t.length - 1 = L - q by simp [t]; omega,
      List.getElem?_eq_getElem (by simp [t]; omega)]
    simp only [t, List.getElem_range'_1]
    congr 1
    omega
  have htchain : Vn t := by
    refine List.isChain_iff_getElem.mpr fun i _ => ?_
    simp only [t, List.getElem_range'_1]
    omega
  have hchain : Vn (u ++ t) := by
    apply (hus.isChain.imp (fun _ _ h => by omega)).append htchain
    intro x hx y hy
    have hxF : x ∈ F := hu ▸ Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_coe.mpr (List.mem_of_mem_getLast? hx)))
    have hxy := hmin hxF
    have hhead : t.head? = some q := by rw [List.head?_range', ite_eq_right (by omega)]
    have hy' : y = q := Option.some.inj (hy.symm.trans hhead)
    omega
  obtain ⟨β, hβ, hends⟩ := hb.surjOn (a := u ++ t)
    ⟨by rw [← Multiset.coe_add]; exact hu, hchain, by simp [List.getLast?_append, htlast]⟩
  change rowEnds β L = u ++ t at hends
  have hβq : β.parts.card = q := by
    refine le_antisymm ((drop_rowEnds_eq_range_iff β hqL).mp (by
      rw [hends, List.drop_left' hlen])) ?_
    by_contra! h
    have hi : β.parts.card < (rowEnds β L).length := by rw [length_rowEnds]; omega
    have he : (rowEnds β L)[β.parts.card] = β.parts.card := by
      rw [getElem_rowEnds, rowLen_eq_zero (by rw [colLen_zero_eq_card_parts]), Nat.zero_add]
    have hmemβ : β.parts.card ∈ rowEnds β L := he ▸ List.getElem_mem hi
    have hF := (hb.mapsTo hβ).1
    have := hmin (hF ▸ Multiset.mem_coe.mpr hmemβ)
    omega
  have hnβ : β.parts.Nodup := (sortedGE_take_rowEnds_iff β (hβq.trans_le hqL)).mp (by
    rw [hβq, hends, List.take_left' hlen]
    exact hus)
  refine ⟨β, ⟨hβ, hnβ⟩, ?_⟩
  rintro γ ⟨hγ, hnγ⟩
  have hγzero : diagonalSequence γ.parts (L + 1) = 0 := by
    rw [mem_diagonalClass_iff.mp hγ, hL']
  have hγL : γ.parts.card ≤ L := by
    by_contra! h
    have hpos : 0 < (ofPartition γ).rowLen L := mem_iff_lt_rowLen.mp
      (mem_iff_lt_colLen.mpr (by rw [colLen_zero_eq_card_parts]; exact h) :
        (L, 0) ∈ ofPartition γ)
    exact hpos.ne' (rowLen_eq_zero_of_diagonalSequence hγzero le_rfl)
  have hγF : (rowEnds γ L : Multiset ℕ) = F := (hb.mapsTo hγ).1
  have hγq : γ.parts.card = q := by
    apply IsLeast.unique (isLeast_rowEnds_of_nodup γ hγL hnγ)
    have hmemγ (x : ℕ) : x ∈ rowEnds γ L ↔ x ∈ F := by rw [← Multiset.mem_coe, hγF]
    exact ⟨(hmemγ q).mpr hqmem, fun x hx => hmin ((hmemγ x).mp hx)⟩
  have hdrop := (drop_rowEnds_eq_range_iff γ hqL).mpr hγq.le
  have hsplit : (rowEnds γ L).take q ++ t = rowEnds γ L := by
    rw [show t = (rowEnds γ L).drop q from hdrop.symm, List.take_append_drop]
  have hprefix : ((rowEnds γ L).take q : Multiset ℕ) = (u : Multiset ℕ) := by
    apply add_right_cancel (b := (t : Multiset ℕ))
    rw [Multiset.coe_add, hsplit, hγF, hu]
  have hsort := (sortedGE_take_rowEnds_iff γ hγL).mpr hnγ
  rw [hγq] at hsort
  have he : (rowEnds γ L).take q = u :=
    (Multiset.coe_eq_coe.mp hprefix).eq_of_sortedGE hsort hus
  apply hb.injOn hγ hβ
  change rowEnds γ L = rowEnds β L
  rw [← hsplit, he, hends]

end card_diagonalClass_eq_prod_choose

open card_diagonalClass_eq_prod_choose in
/-- **Counting vn-arrangements of a multiset.** Let $t$ be a natural number, let $b_0, b_1, \dots$
be natural numbers, and let $M$ be the multiset of integers containing $b_i$ copies of $i$ for
each $0 \le i \le t$, so that $M$ has $m = b_0 + \dots + b_t$ elements. Then the number of
vn-arrangements of $M$, that is, orderings $(v_1, \dots, v_m)$ of $M$ with $v_{j+1} - v_j \le 1$
for all $j$, is $\prod_{i=0}^{t-1} \binom{b_i + b_{i+1}}{b_i}$.

Zero multiplicities are allowed. When $t = 0$, the multiset has only copies of zero and
has one arrangement, even when it is empty; the product is then empty and equals $1$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 6. -/
public theorem vnArrangementCount_one_eq_prod (t : ℕ) (b : ℕ → ℕ) :
    vnArrangementCount 1 (∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (i : ℤ)) =
      ∏ i ∈ Finset.range t, (b i + b (i + 1)).choose (b i) := by
  have hcount := ncard_freeWords t 0 b
  rw [zero_add, ← Nat.range_succ_eq_Icc_zero, Nat.Ico_zero_eq_range] at hcount
  rw [vnArrangementCount, ← hcount]
  symm
  let M : Multiset ℕ := ∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) i
  let N : Multiset ℤ := ∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) (i : ℤ)
  change (freeWords M).ncard =
    Set.ncard {w : List ℤ | (w : Multiset ℤ) = N ∧ w.IsChain fun x y => y - x ≤ (1 : ℤ)}
  have hmap : M.map (fun x : ℕ => (x : ℤ)) = N := by
    change Multiset.mapAddMonoidHom (fun x : ℕ => (x : ℤ))
      (∑ i ∈ Finset.range (t + 1), Multiset.replicate (b i) i) = N
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => Multiset.map_replicate _ (b i) i
  have hinj : Function.Injective (fun x : ℕ => (x : ℤ)) := fun _ _ h => Int.ofNat.inj h
  have hchain (w : List ℕ) :
      (w.map fun x : ℕ => (x : ℤ)).IsChain (fun x y => y - x ≤ (1 : ℤ)) ↔ Vn w := by
    rw [List.isChain_map]
    exact List.IsChain.iff fun x y => by omega
  apply Set.ncard_congr (fun w _ => w.map fun x : ℕ => (x : ℤ))
  · rintro w ⟨hw, hc⟩
    refine ⟨?_, (hchain w).mpr hc⟩
    rw [← Multiset.map_coe, hw, hmap]
  · intro u v _ _ h
    exact (List.map_injective_iff.mpr hinj) h
  · rintro w ⟨hw, hc⟩
    -- Every letter comes from a replicate of an index, so `Int.toNat` loses no information.
    have hnonneg (x : ℤ) (hx : x ∈ w) : 0 ≤ x := by
      have hxN : x ∈ N := hw ▸ Multiset.mem_coe.mpr hx
      obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hxN
      rw [Multiset.eq_of_mem_replicate hi]
      exact Int.natCast_nonneg i
    have hcast : (w.map Int.toNat).map (fun x : ℕ => (x : ℤ)) = w := by
      rw [List.map_map]
      calc
        _ = w.map id := List.map_congr_left fun x hx => Int.toNat_of_nonneg (hnonneg x hx)
        _ = w := List.map_id w
    refine ⟨w.map Int.toNat, ⟨?_, ?_⟩, hcast⟩
    · apply Multiset.map_injective hinj
      rw [Multiset.map_coe, hcast, hw, hmap]
    · apply (hchain _).mp
      rwa [hcast]

open Finset YoungDiagram diagonalSequence_max_eq_min_and_multiset
  card_diagonalClass_eq_prod_choose in
/-- **The largest part of a partition with given diagonal sequence.** Let $\alpha$ be a partition
of $n$, let $q$ and $s_1, s_2, \dots$ be natural numbers, and suppose the diagonal sequence of
$\alpha$ is $(1, 2, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)})$ followed by zeros,
where $v^{(m)}$ denotes $m$ copies of $v$. Then the largest part of $\alpha$ (taken to be $0$ if
$\alpha$ has no parts) lies in the set
$A_1 = \{q + \sum_{i=j}^{q} s_i : 1 \le j \le q + 1\}$, that is,
$A_1 = \{q, q + s_q, q + s_q + s_{q-1}, \dots, q + s_q + \dots + s_1\}$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 3. -/
public theorem sup_parts_mem_diagonalFirstPartSet {n : ℕ} (p : Nat.Partition n) (q : ℕ)
    (s : ℕ → ℕ) (hd : diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s)) :
    p.parts.sup ∈ (Finset.Icc 1 (q + 1)).image fun j => q + ∑ i ∈ Finset.Icc j q, s i := by
  let μ := YoungDiagram.ofPartition p
  let a := p.parts.sup
  let L := q + ∑ i ∈ Icc 1 q, s i
  have htop : μ.rowLen 0 = a := rowLen_zero_eq_sup_parts p
  have hfull (j : ℕ) (hj : j ∈ Icc 1 q) : diagonalSequence p.parts j = j := by
    obtain ⟨hjpos, hjq⟩ := mem_Icc.mp hj
    have h := (le_normalForm q s j j hjpos).mpr ⟨le_rfl, hjq, hjq.trans (Nat.le_add_right ..)⟩
    rw [← hd] at h
    rw [diagonalSequence_eq]
    exact le_antisymm ((card_filter_le _ _).trans_eq (card_range j))
      (h.trans_eq (diagonalSequence_eq p j))
  have hzero : diagonalSequence p.parts (L + 1) = 0 := by
    rw [hd]
    by_contra! h
    exact (Nat.not_succ_le_self L) ((le_normalForm q s 1 (L + 1) (by decide)).mp
      (Nat.pos_of_ne_zero h)).2.2
  have haL : a ≤ L := by
    have h := add_le_of_diagonalSequence hzero (Nat.zero_le L)
    simpa only [Nat.add_zero, ← htop] using h
  have hqa : q ≤ a := by
    cases q with
    | zero => exact Nat.zero_le _
    | succ q =>
      have h := hfull (q + 1) (mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩)
      rw [diagonalSequence_eq] at h
      simpa only [μ, htop, Nat.add_zero] using
        filter_card_eq (h.trans (card_range _).symm) 0 (mem_range.mpr (Nat.succ_pos q))
  change a ∈ (Icc 1 (q + 1)).image _
  by_cases haq : a = q
  · exact mem_image.mpr ⟨q + 1, mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩, by simp [haq]⟩
  have hqpos : 0 < q := by
    by_contra! h
    have hq : q = 0 := by omega
    have hL : L = 0 := by simp [L, hq]
    omega
  have hnotfull : diagonalSequence p.parts (q + 1) ≠ q + 1 := by
    rw [hd]
    intro he
    have h := (le_normalForm q s (q + 1) (q + 1) (Nat.succ_pos q)).mp he.ge
    omega
  have hLpos : 0 < diagonalSequence p.parts L := by
    rw [hd]
    exact (le_normalForm q s 1 L (by decide)).mpr ⟨by omega, hqpos, le_rfl⟩
  have hcount (m : ℕ) (hm : m ∈ Icc q L) : (rowEnds p L : Multiset ℕ).count m =
      diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1 := by
    rw [rowEnds_eq_sum_replicate p q L hfull hnotfull hLpos.ne' hzero, Multiset.count_sum',
      sum_eq_single m (fun j _ hj => by rw [Multiset.count_replicate, ite_eq_right hj])
        (fun h => absurd hm h), Multiset.count_replicate_self]
  have hqmem : q ∈ rowEnds p L := by
    rw [← Multiset.mem_coe, ← Multiset.count_pos, hcount q (mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    exact Nat.succ_pos _
  let tail := (rowEnds p L).drop 1
  have hsplit : rowEnds p L = a :: tail := by
    have hi : 0 < (rowEnds p L).length := by rw [length_rowEnds]; exact Nat.succ_pos _
    simpa only [List.drop_zero, getElem_rowEnds, ← htop, Nat.add_zero, μ, tail] using
      List.drop_eq_getElem_cons hi
  have hqtail : q ∈ tail := by
    rw [hsplit, List.mem_cons] at hqmem
    exact hqmem.resolve_left (Ne.symm haq)
  have hchain : (a :: tail).IsChain (fun x y => y ≤ x + 1) := hsplit ▸ vn_rowEnds p L
  have hlast : tail.getLast? = some L := by
    rw [← getLast?_cons_of_ne_nil (y := a) (List.ne_nil_of_mem hqtail), ← hsplit,
      getLast?_rowEnds, rowLen_eq_zero_of_diagonalSequence hzero le_rfl, Nat.zero_add]
  -- After the first endpoint the word reaches q, then crosses a again on the way to L.
  have hatail : a ∈ tail := mem_of_le_of_le (List.isChain_cons.mp hchain).2 hqtail hlast hqa haL
  have htwice : 2 ≤ (rowEnds p L : Multiset ℕ).count a := by
    rw [hsplit]
    change 2 ≤ (a ::ₘ (tail : Multiset ℕ)).count a
    rw [Multiset.count_cons_self]
    exact Nat.succ_le_succ (Multiset.count_pos.mpr (Multiset.mem_coe.mpr hatail))
  rw [hcount a (mem_Icc.mpr ⟨hqa, haL⟩)] at htwice
  let h := diagonalSequence p.parts a
  have hdrop : diagonalSequence p.parts (a + 1) < h := by dsimp [h]; omega
  have hb := (le_normalForm q s h a (Nat.zero_lt_of_lt hdrop)).mp (by rw [← hd])
  have hbound : a = q + ∑ j ∈ Icc h q, s j := by
    apply le_antisymm hb.2.2
    by_contra! hlt
    apply (not_le_of_gt hdrop)
    rw [hd]
    exact (le_normalForm q s h (a + 1) (Nat.zero_lt_of_lt hdrop)).mpr
      ⟨by omega, hb.2.1, by omega⟩
  exact mem_image.mpr ⟨h, mem_Icc.mpr ⟨Nat.zero_lt_of_lt hdrop, hb.2.1.trans (Nat.le_succ q)⟩,
    hbound.symm⟩

open card_diagonalClass_eq_prod_choose in
/-- **Counting diagonal sequences.** For every natural number $n$, including $n = 0$, the number
of distinct diagonal sequences of partitions of $n$ equals the number of partitions of $n$ into
distinct parts, and the number of partitions of $n$ into distinct parts equals the number of
partitions of $n$ into odd parts.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 2. -/
public theorem ncard_diagonalSequences_eq_card_distincts (n : ℕ) :
    (Set.range fun p : Nat.Partition n => diagonalSequence p.parts).ncard =
        (Nat.Partition.distincts n).card ∧
      (Nat.Partition.distincts n).card = (Nat.Partition.odds n).card := by
  refine ⟨?_, (Nat.Partition.card_odds_eq_card_distincts n).symm⟩
  classical
  have hdist {p : Nat.Partition n} : p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
    simp [Nat.Partition.distincts]
  symm
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun p _ => diagonalSequence p.parts)
  · exact fun p _ => Set.mem_range_self p
  · intro p β hp hβ he
    obtain ⟨γ, _, hu⟩ := existsUnique_distinct_in_diagonalClass p
    exact (hu p ⟨mem_diagonalClass_self p, hdist.mp hp⟩).trans
      (hu β ⟨mem_diagonalClass_iff.mpr he.symm, hdist.mp hβ⟩).symm
  · rintro d ⟨p, rfl⟩
    obtain ⟨β, ⟨hβ, hnβ⟩, _⟩ := existsUnique_distinct_in_diagonalClass p
    exact ⟨β, hdist.mpr hnβ, mem_diagonalClass_iff.mp hβ⟩

open card_diagonalClass_eq_prod_choose Finset in
/-- **Number of partitions with a given diagonal sequence.** Let $\alpha$ be a partition of $n$
with diagonal sequence $\delta(\alpha) = (d_j)_{j \ge 1}$, set $d_0 = 0$, and let $q, L \ge 0$ be
integers with $d_j = j$ for all $1 \le j \le q$, $d_{q+1} \ne q + 1$, $d_L \ne 0$ and
$d_{L+1} = 0$. Put $b_i = \max(d_i - d_{i+1}, 0)$. Then the number of partitions of $n$ whose
diagonal sequence equals $\delta(\alpha)$ is
$$\prod_{i=q}^{L-1} \binom{b_i + b_{i+1} + 1}{b_i + 1}.$$

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Theorem 1. -/
public theorem card_diagonalClass_eq_prod_choose {n : ℕ} (p : Nat.Partition n) (q L : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    (diagonalClass p).card =
      ∏ i ∈ Finset.Ico q L,
        ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
            (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2)) + 1).choose
          (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1) := by
  have hqL := staircase_le_last hq hL'
  have hF := rowEnds_eq_sum_replicate p q L hq hq' hL hL'
  have hwords := ncard_words (L - q) q
    (fun m => diagonalSequence p.parts m - diagonalSequence p.parts (m + 1) + 1)
    (fun m _ => Nat.succ_pos _)
  rw [show q + (L - q) = L by omega] at hwords
  rw [card_diagonalClass_eq_ncard_words p L hL', hF, hwords]
  apply prod_congr rfl
  intro i _
  rw [show i + 1 + 1 = i + 2 from rfl]
  congr 1
  omega

open card_diagonalClass_eq_prod_choose Finset in
/-- **Partitions in a diagonal class with as many parts as the initial staircase.** Let $\alpha$
be a partition of $n$ with diagonal sequence $\delta(\alpha) = (d_j)_{j \ge 1}$, set $d_0 = 0$,
and let $q, L \ge 0$ be integers with $d_j = j$ for all $1 \le j \le q$, $d_{q+1} \ne q + 1$,
$d_L \ne 0$ and $d_{L+1} = 0$. Put $b_i = \max(d_i - d_{i+1}, 0)$. Then the number of partitions
of $n$ with exactly $q$ parts whose diagonal sequence equals $\delta(\alpha)$ is
$$\prod_{i=q}^{L-1} \binom{b_i + b_{i+1}}{b_i}.$$

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 8. -/
public theorem card_diagonalClass_filter_card_parts_eq_q {n : ℕ} (p : Nat.Partition n)
    (q L : ℕ) (hq : ∀ j ∈ Finset.Icc 1 q, diagonalSequence p.parts j = j)
    (hq' : diagonalSequence p.parts (q + 1) ≠ q + 1) (hL : diagonalSequence p.parts L ≠ 0)
    (hL' : diagonalSequence p.parts (L + 1) = 0) :
    ((diagonalClass p).filter fun β => β.parts.card = q).card =
      ∏ i ∈ Finset.Ico q L,
        ((diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) +
            (diagonalSequence p.parts (i + 1) - diagonalSequence p.parts (i + 2))).choose
          (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1)) := by
  rw [card_diagonalClass_filter_eq_ncard_freeWords p q L hq hq' hL hL']
  have h := ncard_freeWords (L - q) q
    (fun i => diagonalSequence p.parts i - diagonalSequence p.parts (i + 1))
  rw [Nat.add_sub_of_le (staircase_le_last hq hL')] at h
  exact h

open diagonalSequence_max_eq_min_and_multiset Finset in
/-- **Diagonal classes whose multiplicities are at least two.** Let $q \ge 1$, let
$s = (s_1, s_2, \dots)$ be a sequence of natural numbers, and let $\alpha$ be a partition of $n$
whose diagonal sequence $\delta(\alpha) = (d_i)_{i \ge 1}$ is
$(1, 2, \dots, q, q^{(s_q)}, (q-1)^{(s_{q-1})}, \dots, 1^{(s_1)})$ followed by zeros, where
$v^{(r)}$ means $r$ copies of $v$. Put $L = q + s_1 + \dots + s_q$. If $s_i \ge 2$ for all
$1 \le i < q$, then exactly one partition of $n$ with diagonal sequence $\delta(\alpha)$ has
exactly $q$ parts; if moreover $s_q \ge 1$, then the number of partitions of $n$ with diagonal
sequence $\delta(\alpha)$ is $\prod_{i=q}^{L} (\max(d_i - d_{i+1}, 0) + 1)$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 6 (1), (2). -/
public theorem card_diagonalClass_of_two_le_s {n : ℕ} (p : Nat.Partition n) (q : ℕ)
    (hq : 1 ≤ q) (s : ℕ → ℕ)
    (hd : diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s))
    (hs : ∀ i ∈ Finset.Ico 1 q, 2 ≤ s i) :
    ((diagonalClass p).filter fun β => β.parts.card = q).card = 1 ∧
      (1 ≤ s q → (diagonalClass p).card =
        ∏ i ∈ Finset.Icc q (q + ∑ j ∈ Finset.Icc 1 q, s j),
          (diagonalSequence p.parts i - diagonalSequence p.parts (i + 1) + 1)) := by
  let d := diagonalSequence p.parts
  let L := q + ∑ j ∈ Icc 1 q, s j
  let b (i : ℕ) := d i - d (i + 1)
  have hqL : q ≤ L := Nat.le_add_right _ _
  have threshold (h k : ℕ) (hh : 0 < h) :
      h ≤ d k ↔ h ≤ k ∧ h ≤ q ∧ k ≤ q + ∑ j ∈ Icc h q, s j := by
    simpa only [d, hd] using le_normalForm q s h k hh
  have hstair (j : ℕ) (hj : j ∈ Icc 1 q) : d j = j := by
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have hlo := (threshold j j hj₁).mpr ⟨le_rfl, hj₂, hj₂.trans (Nat.le_add_right _ _)⟩
    have hhi (h : j < d j) := ((threshold (j + 1) j (Nat.succ_pos _)).mp h).1
    omega
  have hnext : d (q + 1) ≠ q + 1 := by
    intro heq
    have := ((threshold (q + 1) (q + 1) (Nat.succ_pos _)).mp heq.ge).2.1
    omega
  have hlast : d L ≠ 0 :=
    Nat.ne_of_gt ((threshold 1 L Nat.one_pos).mpr ⟨hq.trans hqL, hq, le_rfl⟩)
  have hend : d (L + 1) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact (Nat.not_succ_le_self L) ((threshold 1 (L + 1) Nat.one_pos).mp h).2.2
  -- Crossing both heights `h + 1` and `h` in two steps would skip the block at `h`.
  have hgap (i : ℕ) : b i = 0 ∨ b (i + 1) = 0 := by
    by_contra! hb
    let h := d (i + 2) + 1
    have hle : h + 1 ≤ d i := by
      simp only [b, show i + 1 + 1 = i + 2 from rfl] at hb
      dsimp only [h]
      omega
    obtain ⟨hhi, hhq, hi⟩ := (threshold (h + 1) i (Nat.succ_pos _)).mp hle
    have hh : 1 ≤ h := Nat.succ_pos _
    have hsh := hs h (mem_Ico.mpr ⟨hh, Nat.lt_of_succ_le hhq⟩)
    have hsum : ∑ j ∈ Icc h q, s j = s h + ∑ j ∈ Icc (h + 1) q, s j := by
      simpa only [Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc] using
        sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le (Nat.le_of_succ_le hhq)) s
    have : h ≤ d (i + 2) := (threshold h (i + 2) hh).mpr
      ⟨by omega, by omega, by rw [hsum]; omega⟩
    exact (Nat.not_succ_le_self _) this
  constructor
  · rw [card_diagonalClass_filter_card_parts_eq_q p q L hstair hnext hlast hend]
    apply prod_eq_one
    intro i _
    change (b i + b (i + 1)).choose (b i) = 1
    rcases hgap i with hi | hi <;> simp [hi]
  · intro hsq
    have hfirst : b q = 0 := by
      have htop := hstair q (mem_Icc.mpr ⟨hq, le_rfl⟩)
      have hrep := (threshold q (q + 1) hq).mpr ⟨Nat.le_succ q, le_rfl, by simpa using hsq⟩
      exact Nat.sub_eq_zero_of_le (htop.trans_le hrep)
    rw [card_diagonalClass_eq_prod_choose p q L hstair hnext hlast hend]
    change (∏ i ∈ Ico q L, (b i + b (i + 1) + 1).choose (b i + 1)) =
      ∏ i ∈ Icc q L, (b i + 1)
    calc
      _ = ∏ i ∈ Ico q L, (b (i + 1) + 1) := by
        apply prod_congr rfl
        intro i _
        rcases hgap i with hi | hi <;> simp [hi]
      _ = ∏ i ∈ Icc (q + 1) L, (b i + 1) := by
        rw [prod_Ico_add' (fun i => b i + 1), Ico_add_one_right_eq_Icc]
      _ = _ := by
        simpa only [Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc, hfirst, zero_add, one_mul] using
          (prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_le hqL) (fun i => b i + 1)).symm

namespace card_diagonalClassOf_min_two

open Finset diagonalSequence_max_eq_min_and_multiset

-- Start at the last staircase entry. The default 0 accounts for the final drop to zero.
private def tailWeight (l : List ℕ) : ℕ :=
  ∏ i ∈ range (l.length - 1),
    let a := l.getD i 0 - l.getD (i + 1) 0
    let b := l.getD (i + 1) 0 - l.getD (i + 2) 0
    (a + b + 1).choose (a + 1)

private theorem tailWeight_cons_cons (a b : ℕ) (l : List ℕ) :
    tailWeight (a :: b :: l) =
      ((a - b) + (b - l.getD 0 0) + 1).choose (a - b + 1) * tailWeight (b :: l) := by
  unfold tailWeight
  rw [show (a :: b :: l).length - 1 = ((b :: l).length - 1) + 1 by simp,
    prod_range_succ', mul_comm]
  rfl

-- Removing one of three equal entries deletes the factor for two consecutive zero drops.
private theorem tailWeight_triple (pre suf : List ℕ) (x : ℕ) :
    tailWeight (pre ++ x :: x :: x :: suf) = tailWeight (pre ++ x :: x :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, tailWeight_cons_cons, List.getD_cons_zero, Nat.sub_self,
      Nat.zero_add, Nat.choose_self, one_mul]
  | cons a pre ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append] at ih ⊢
      rw [tailWeight_cons_cons a, tailWeight_cons_cons a, ih]
      simp only [List.getD_cons_zero]
    | cons b pre =>
      simp only [List.cons_append] at ih ⊢
      rw [tailWeight_cons_cons a, tailWeight_cons_cons a, ih]
      cases pre <;> rfl

private theorem tailWeight_replicate_min_two (pre suf : List ℕ) (x k : ℕ) :
    tailWeight (pre ++ List.replicate k x ++ suf) =
      tailWeight (pre ++ List.replicate (min k 2) x ++ suf) := by
  by_cases hk : k ≤ 2
  · rw [min_eq_left hk]
  have hk' : 2 ≤ k := by omega
  rw [min_eq_right hk']
  clear hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  clear hk'
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, show 2 + (m + 1) = m + 3 by omega, show 2 + m = m + 2 by omega]
    simpa only [List.replicate_succ, List.cons_append, List.append_assoc] using
      tailWeight_triple pre (List.replicate m x ++ suf) x

private theorem tailWeight_blocks_min_two (q : ℕ) (s : ℕ → ℕ) (pre : List ℕ) :
    tailWeight (pre ++ blocks q s) = tailWeight (pre ++ blocks q (fun j => min (s j) 2)) := by
  induction q generalizing pre with
  | zero => rfl
  | succ q ih =>
    simp only [blocks_succ, ← List.append_assoc]
    rw [tailWeight_replicate_min_two, ih]

private theorem sum_blocks (q : ℕ) (s : ℕ → ℕ) :
    (blocks q s).sum = ∑ j ∈ Icc 1 q, j * s j := by
  induction q with
  | zero => simp [blocks]
  | succ q ih =>
    rw [blocks_succ, List.sum_append, List.sum_const_nat, ih,
      sum_Icc_succ_top (by omega : 1 ≤ q + 1), Nat.mul_comm (s (q + 1)), Nat.add_comm]

private theorem card_eq_tailWeight (q : ℕ) (s : ℕ → ℕ) :
    (diagonalClassOf ((q + 1) * (q + 2) / 2 + ∑ j ∈ Icc 1 (q + 1), j * s j)
      (diagonalOfList (diagonalNormalForm (q + 1) s))).card =
        tailWeight ((q + 1) :: blocks (q + 1) s) := by
  have hpos (x : ℕ) (hx : x ∈ diagonalMinPartition (q + 1) s) : 0 < x := by
    unfold diagonalMinPartition at hx
    obtain ⟨j, _, hxj⟩ := List.mem_flatMap.mp hx
    rw [(List.mem_replicate.mp hxj).2]
    exact Nat.succ_pos _
  have hsum : (diagonalMinPartition (q + 1) s).sum =
      (q + 1) * (q + 2) / 2 + ∑ j ∈ Icc 1 (q + 1), j * s j := by
    change (blocks (q + 1) (fun j => s j + 1)).sum = _
    rw [sum_blocks]
    conv_lhs => simp only [Nat.mul_add, Nat.mul_one, sum_add_distrib]
    have htri : ∑ j ∈ Icc 1 (q + 1), j = (q + 1) * (q + 2) / 2 := by
      simpa [sum_range_id, Ico_add_one_right_eq_Icc, Nat.mul_comm] using
        (sum_range_eq_add_Ico id (Nat.zero_lt_succ (q + 1))).symm
    rw [htri, Nat.add_comm]
  let p : Nat.Partition ((q + 1) * (q + 2) / 2 + ∑ j ∈ Icc 1 (q + 1), j * s j) :=
    { parts := ↑(diagonalMinPartition (q + 1) s)
      parts_pos := fun hx => hpos _ (Multiset.mem_coe.mp hx)
      parts_sum := by simpa using hsum }
  obtain ⟨_, hd, hparts⟩ := diagonalSequence_max_eq_min_and_multiset (q + 1) s
  change diagonalSequence p.parts = _ at hd
  have hclass : diagonalClassOf _ (diagonalOfList (diagonalNormalForm (q + 1) s)) =
      diagonalClass p := by
    rw [← hd]
    rfl
  have hsplit : diagonalNormalForm (q + 1) s =
      List.range' 1 q ++ ((q + 1) :: blocks (q + 1) s) := by
    change List.range' 1 (q + 1) ++ blocks (q + 1) s = _
    rw [List.range'_concat]
    simp [List.append_assoc, Nat.add_comm]
  let L := (diagonalNormalForm (q + 1) s).length
  have hlen : L - (q + 1) = ((q + 1) :: blocks (q + 1) s).length - 1 := by
    simp only [L, hsplit, List.length_append, List.length_range', List.length_cons]
    omega
  have hget (i : ℕ) : diagonalOfList (diagonalNormalForm (q + 1) s) (q + 1 + i) =
      ((q + 1) :: blocks (q + 1) s).getD i 0 := by
    rw [diagonalOfList, hsplit]
    change ((0 :: List.range' 1 q) ++ _).getD _ _ = _
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  have hstair (j : ℕ) (hj : j ∈ Icc 1 (q + 1)) : diagonalSequence p.parts j = j := by
    rw [hd]
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have hlo := (le_normalForm (q + 1) s j j hj₁).mpr ⟨le_rfl, hj₂, by omega⟩
    by_contra hne
    have hhi : j + 1 ≤ diagonalOfList (diagonalNormalForm (q + 1) s) j := by omega
    have := (le_normalForm (q + 1) s (j + 1) j (by omega)).mp hhi
    omega
  have hnext : diagonalSequence p.parts (q + 1 + 1) ≠ q + 1 + 1 := by
    rw [hd]
    intro heq
    have hle : q + 1 + 1 ≤ diagonalOfList (diagonalNormalForm (q + 1) s) (q + 1 + 1) :=
      heq.ge
    have := (le_normalForm (q + 1) s _ _ (by omega)).mp hle
    omega
  have hlast : diagonalSequence p.parts L ≠ 0 := by
    rw [hd, diagonalOfList]
    have hL : 0 < L := by simp [L, hsplit]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    have hm' : m < (diagonalNormalForm (q + 1) s).length := by omega
    rw [hm, List.getD_cons_succ, List.getD_eq_getElem _ _ hm']
    have hmem := List.getElem_mem hm'
    rw [← Multiset.mem_coe, hparts] at hmem
    exact (hpos _ (Multiset.mem_coe.mp hmem)).ne'
  have hend : diagonalSequence p.parts (L + 1) = 0 := by
    rw [hd, diagonalOfList, List.getD_cons_succ]
    exact List.getD_eq_default _ _ le_rfl
  rw [hclass, card_diagonalClass_eq_prod_choose p (q + 1) L hstair hnext hlast hend, hd,
    prod_Ico_eq_prod_range, hlen, tailWeight]
  apply prod_congr rfl
  intro i _
  rw [Nat.add_assoc (q + 1) i 1, Nat.add_assoc (q + 1) i 2]
  simp only [hget]

end card_diagonalClassOf_min_two

open card_diagonalClassOf_min_two diagonalSequence_max_eq_min_and_multiset in
/-- **Capping the multiplicities of a diagonal sequence at two.** For $m \ge 0$ and a sequence
$s = (s_1, s_2, \dots)$ of natural numbers, let $d(m, s)$ be the sequence
$(1, 2, \dots, m, m^{(s_m)}, (m-1)^{(s_{m-1})}, \dots, 1^{(s_1)})$ followed by zeros, where
$v^{(r)}$ means $r$ copies of $v$, and let $n(m, s) = m(m+1)/2 + \sum_{j=1}^{m} j s_j$. Let
$q \ge 1$ and $\sigma_j = \min(s_j, 2)$ for all $j$. Then the number of partitions of $n(q, s)$
with diagonal sequence $d(q, s)$ equals the number of partitions of $n(q, \sigma)$ with diagonal
sequence $d(q, \sigma)$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 6 (5). -/
public theorem card_diagonalClassOf_min_two (q : ℕ) (hq : 1 ≤ q) (s : ℕ → ℕ) :
    (diagonalClassOf (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * s j)
        (diagonalOfList (diagonalNormalForm q s))).card =
      (diagonalClassOf (q * (q + 1) / 2 + ∑ j ∈ Finset.Icc 1 q, j * min (s j) 2)
        (diagonalOfList (diagonalNormalForm q fun j => min (s j) 2))).card := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [card_eq_tailWeight, card_eq_tailWeight]
  exact tailWeight_blocks_min_two (q + 1) s [q + 1]

/-! ## Conjugation and majorization -/

open Finset YoungDiagram
open diagonalSequence_max_eq_min_and_multiset card_diagonalClass_eq_prod_choose

-- The sorted rows are an initial segment of the zero-padded row-length sequence.
private theorem lt_countP_iff_mem_ofRowLens {l : List ℕ} (hl : l.SortedGE) (i j : ℕ) :
    i < (l : Multiset ℕ).countP (j + 1 ≤ ·) ↔ (i, j) ∈ ofRowLens l hl := by
  have hrows : (l : Multiset ℕ) = (Multiset.range l.length).map (fun r => l.getD r 0) := by
    rw [← Multiset.coe_range, Multiset.map_coe]
    congr 1
    apply List.ext_getElem
    · simp
    · intro r hr _
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hr]
  have ha : Antitone (fun r => l.getD r 0) := by
    intro a b hab
    simpa only [rowLen_ofRowLens_getD hl] using (ofRowLens l hl).rowLen_anti a b hab
  rw [hrows, lt_count_rows ha, mem_ofRowLens]
  constructor
  · rintro ⟨hi, h⟩
    rw [List.getD_eq_getElem _ _ hi, Nat.succ_le_iff] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    exact ⟨hi, by rwa [List.getD_eq_getElem _ _ hi, Nat.succ_le_iff]⟩

/-- **Sorted conjugate parts are transpose row lengths.** For a partition of `n`, the parts of
its multiset conjugate, in decreasing order, are the row lengths of its transposed Young
diagram. -/
public theorem sort_conjugateParts_eq_rowLens_transpose {n : ℕ} (p : Nat.Partition n) :
    (conjugateParts p.parts).sort (· ≥ ·) = (ofPartition p).transpose.rowLens := by
  let l := (conjugateParts p.parts).sort (· ≥ ·)
  have hl : l.SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  have hpos : ∀ x ∈ l, 0 < x := by
    intro x hx
    have hx' : x ∈ conjugateParts p.parts := by simpa only [l, Multiset.mem_sort] using hx
    rw [conjugateParts, Multiset.mem_map] at hx'
    obtain ⟨j, hj, rfl⟩ := hx'
    rw [Multiset.mem_range] at hj
    rw [Multiset.countP_pos]
    by_contra h
    exact (not_le_of_gt hj) (Multiset.sup_le.mpr fun y hy => le_of_not_gt fun hlt => h ⟨y, hy, hlt⟩)
  have hshape : ofRowLens l hl = (ofPartition p).transpose := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_transpose, Prod.swap_prod_mk]
    rw [← lt_countP_iff_mem_ofRowLens hl, show (l : Multiset ℕ) = conjugateParts p.parts from
      Multiset.sort_eq _ _, conjugate_cell]
    have h := lt_countP_iff_mem_ofRowLens (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE j i
    rw [Multiset.sort_eq] at h
    simpa only [Nat.succ_le_iff, ofPartition] using h
  rw [← hshape, rowLens_ofRowLens_eq_self hpos]

-- A diagram is the disjoint union of its diagonals, so their lengths determine its size.
private theorem size_eq_of_diagonalSequence_eq {n m : ℕ} (p : Nat.Partition n)
    (r : Nat.Partition m) (h : diagonalSequence p.parts = diagonalSequence r.parts) : n = m := by
  let index (c : ℕ × ℕ) := c.1 + c.2
  let D := (ofPartition p).cells.image index ∪ (ofPartition r).cells.image index
  have hsize {a : ℕ} (u : Nat.Partition a)
      (hu : ((ofPartition u).cells : Set (ℕ × ℕ)).MapsTo index D) :
      a = ∑ k ∈ D, diagonalSequence u.parts (k + 1) := by
    calc
      a = (ofPartition u).cells.card := (card_ofPartition u).symm
      _ = _ := by
        rw [card_eq_sum_card_fiberwise hu]
        refine sum_congr rfl fun k _ => ?_
        rw [diagonalSequence_succ_eq_card]
        congr 1
        ext c
        simp only [mem_filter, YoungDiagram.mem_cells, mem_antidiagonal, index, and_comm]
  rw [hsize p (fun _ hc => mem_union_left _ (mem_image_of_mem _ hc)),
    hsize r (fun _ hc => mem_union_right _ (mem_image_of_mem _ hc)), h]

-- The descending blocks have decreasing heights, even when some blocks are empty.
private theorem sortedGE_blocks (q : ℕ) (s : ℕ → ℕ) : (blocks q s).SortedGE := by
  apply List.sortedGE_iff_pairwise.mpr
  induction q with
  | zero => simp [blocks]
  | succ q ih =>
    rw [blocks_succ, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih, ?_⟩
    intro x hx y hy
    rw [List.eq_of_mem_replicate hx]
    rw [blocks, List.mem_flatMap] at hy
    obtain ⟨j, hj, hy⟩ := hy
    rw [List.eq_of_mem_replicate hy]
    have := List.mem_range.mp (List.mem_reverse.mp hj)
    omega

-- The list of sorted parts, padded with zeros, gives the length of every row.
private theorem rowLen_eq_getD_sort_parts {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    (ofPartition p).rowLen i = (p.parts.sort (· ≥ ·)).getD i 0 :=
  rowLen_ofRowLens_getD _ i

private theorem ofPartition_conjugate_eq_transpose {n : ℕ} (r : Nat.Partition n) :
    ofPartition r.conjugate = (ofPartition r).transpose :=
  ofPartition_toPartition _

private theorem parts_conjugate_eq_conjugateParts {n : ℕ} (r : Nat.Partition n) :
    r.conjugate.parts = conjugateParts r.parts := by
  rw [← coe_rowLens r.conjugate, ofPartition_conjugate_eq_transpose,
    ← sort_conjugateParts_eq_rowLens_transpose, Multiset.sort_eq]

private theorem diagonalSequence_parts_conjugate {n : ℕ} (r : Nat.Partition n) :
    diagonalSequence r.conjugate.parts = diagonalSequence r.parts := by
  rw [parts_conjugate_eq_conjugateParts, ← diagonal_conjugate]

-- Realize the maximal list at the size of any partition in its diagonal class.
private theorem exists_diagonalMaxRepresentative {n : ℕ} (p : Nat.Partition n)
    (q : ℕ) (s : ℕ → ℕ)
    (hd : diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s)) :
    ∃ γ : Nat.Partition n, γ.parts = ↑(diagonalMaxPartition q s) ∧
      γ.parts.sort (· ≥ ·) = diagonalMaxPartition q s ∧
      diagonalSequence γ.parts = diagonalOfList (diagonalNormalForm q s) := by
  let rows := diagonalMaxPartition q s
  have hpos : ∀ x ∈ rows, 0 < x := diagonalMaxPartition_pos q s
  have hsorted : rows.SortedGT := diagonalMaxPartition_sortedGT q s
  let β := Nat.Partition.ofMultiset (rows : Multiset ℕ)
  have hβ : β.parts = (rows : Multiset ℕ) := by
    rw [Nat.Partition.ofMultiset_parts]
    exact Multiset.filter_eq_self.mpr fun x hx => (hpos x hx).ne'
  have hdβ : diagonalSequence β.parts = diagonalOfList (diagonalNormalForm q s) := by
    rw [hβ]
    exact diagonal_max q s
  have hsize := size_eq_of_diagonalSequence_eq p β (hd.trans hdβ.symm)
  let γ : Nat.Partition n := ⟨β.parts, β.parts_pos, β.parts_sum.trans hsize.symm⟩
  refine ⟨γ, hβ, ?_, hdβ⟩
  change β.parts.sort (· ≥ ·) = rows
  rw [hβ]
  exact List.mergeSort_eq_self _ (hsorted.pairwise.imp fun h => h.le)

private theorem sort_parts_conjugate_of_diagonalMax {n : ℕ} (r : Nat.Partition n)
    (q : ℕ) (s : ℕ → ℕ) (h : r.parts = ↑(diagonalMaxPartition q s)) :
    r.conjugate.parts.sort (· ≥ ·) = diagonalMinPartition q s := by
  rw [parts_conjugate_eq_conjugateParts, h, conjugateParts_diagonalMaxPartition]
  exact List.mergeSort_eq_self _ (sortedGE_blocks q (fun k => s k + 1)).pairwise

/-- **Repeated parts and large gaps in a diagonal class.** Let $q \ge 0$ and
$s_1, \dots, s_q \ge 0$ be natural numbers, write $v^{(m)}$ for $m$ copies of $v$, and let
$\bar\alpha$ and $\underline\alpha$ be the partitions with parts
$\bar\alpha_i = q - i + 1 + s_i + s_{i+1} + \dots + s_q$ for $1 \le i \le q$ and
$\underline\alpha = (q^{(s_q + 1)}, (q-1)^{(s_{q-1} + 1)}, \dots, 1^{(s_1 + 1)})$. Let $\alpha$
be a partition of $n$ with parts $\alpha_1 \ge \dots \ge \alpha_t$, set $\alpha_{t+1} = 0$, and
suppose that the diagonal sequence of $\alpha$, indexed from $0$, is
$(0, 1, 2, \dots, q, q^{(s_q)}, \dots, 1^{(s_1)}, 0, 0, \dots)$. If $\alpha \ne \bar\alpha$, then
$\alpha_i = \alpha_{i+1}$ for some $i$ with $1 \le i < t$. If $\alpha \ne \underline\alpha$, then
$\alpha_i - \alpha_{i+1} \ge 2$ for some $i$ with $1 \le i \le t$.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Corollary 4. -/
public theorem exists_eq_succ_of_ne_diagonalMaxPartition {n : ℕ} (p : Nat.Partition n)
    (q : ℕ) (s : ℕ → ℕ)
    (hd : diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s)) :
    (p.parts.sort (· ≥ ·) ≠ diagonalMaxPartition q s →
      ∃ i, i + 1 < p.parts.card ∧
        (p.parts.sort (· ≥ ·)).getD i 0 = (p.parts.sort (· ≥ ·)).getD (i + 1) 0) ∧
    (p.parts.sort (· ≥ ·) ≠ diagonalMinPartition q s →
      ∃ i, i < p.parts.card ∧
        (p.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1 < (p.parts.sort (· ≥ ·)).getD i 0) := by
  let rows := diagonalMaxPartition q s
  have hsorted : rows.SortedGT := diagonalMaxPartition_sortedGT q s
  obtain ⟨γ, hγ, hγsort, hdγ⟩ := exists_diagonalMaxRepresentative p q s hd
  have hmax {r : Nat.Partition n}
      (hr : diagonalSequence r.parts = diagonalOfList (diagonalNormalForm q s))
      (hn : r.parts.Nodup) : r.parts.sort (· ≥ ·) = rows := by
    have hmem : γ ∈ diagonalClass r := mem_diagonalClass_iff.mpr (hdγ.trans hr.symm)
    have hnγ : γ.parts.Nodup := by
      rw [hγ, Multiset.coe_nodup]
      exact (List.sortedGT_iff_nodup_and_sortedGE.mp hsorted).1
    obtain ⟨u, _, hu⟩ := existsUnique_distinct_in_diagonalClass r
    have he : r = γ := (hu r ⟨mem_diagonalClass_self r, hn⟩).trans (hu γ ⟨hmem, hnγ⟩).symm
    rw [he]
    exact hγsort
  have hrepeat {r : Nat.Partition n}
      (hr : diagonalSequence r.parts = diagonalOfList (diagonalNormalForm q s))
      (hne : r.parts.sort (· ≥ ·) ≠ rows) : ∃ i, i + 1 < r.parts.card ∧
        (r.parts.sort (· ≥ ·)).getD i 0 = (r.parts.sort (· ≥ ·)).getD (i + 1) 0 := by
    by_contra! h
    apply hne (hmax hr ?_)
    have hs := (Multiset.pairwise_sort r.parts (· ≥ ·)).sortedGE
    have hgt : (r.parts.sort (· ≥ ·)).SortedGT := by
      refine List.sortedGT_iff_isChain.mpr (List.isChain_iff_getElem.mpr fun i hi => ?_)
      have hi' : i + 1 < r.parts.card := by simpa using hi
      have hle := List.isChain_iff_getElem.mp hs.isChain i hi
      have hne' := h i hi'
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi] at hne'
      exact lt_of_le_of_ne hle hne'.symm
    have hn : (↑(r.parts.sort (· ≥ ·)) : Multiset ℕ).Nodup :=
      Multiset.coe_nodup.mpr (List.sortedGT_iff_nodup_and_sortedGE.mp hgt).1
    rwa [Multiset.sort_eq] at hn
  refine ⟨hrepeat hd, ?_⟩
  intro hne
  have hne' : p.conjugate.parts.sort (· ≥ ·) ≠ rows := by
    intro he
    apply hne
    have hp' : p.conjugate.parts = (rows : Multiset ℕ) := by
      rw [← Multiset.sort_eq p.conjugate.parts (· ≥ ·), he]
    rw [← Nat.Partition.conjugate_conjugate p]
    exact sort_parts_conjugate_of_diagonalMax p.conjugate q s hp'
  obtain ⟨j, hj, he⟩ := hrepeat ((diagonalSequence_parts_conjugate p).trans hd) hne'
  rw [← rowLen_eq_getD_sort_parts, ← rowLen_eq_getD_sort_parts,
    ofPartition_conjugate_eq_transpose p, rowLen_transpose, rowLen_transpose] at he
  let μ := ofPartition p
  have hjpos : 0 < μ.colLen (j + 1) := by
    have hcell : (j + 1, 0) ∈ μ.transpose := mem_iff_lt_colLen.mpr (by
      rw [← ofPartition_conjugate_eq_transpose p, colLen_zero_eq_card_parts]
      exact hj)
    simpa only [rowLen_transpose] using mem_iff_lt_rowLen.mp hcell
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
  have hright : (i, j + 1) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
  have hbelow : (i + 1, j) ∉ μ := by
    rw [mem_iff_lt_colLen]
    change μ.colLen j = μ.colLen (j + 1) at he
    omega
  have hle := mem_iff_lt_rowLen.mp hright
  have hge := Nat.le_of_not_gt (fun h => hbelow (mem_iff_lt_rowLen.mpr h))
  have hmem : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) hright
  refine ⟨i, ?_, ?_⟩
  · simpa only [μ, colLen_zero_eq_card_parts] using mem_iff_lt_colLen.mp hmem
  · rw [← rowLen_eq_getD_sort_parts, ← rowLen_eq_getD_sort_parts]
    change j + 1 < μ.rowLen i at hle
    change μ.rowLen (i + 1) ≤ j at hge
    exact (Nat.add_le_add_right hge 1).trans_lt hle

/-- **Majorization of equal-total lists by all prefixes.** If two lists of natural numbers have
the same sum, majorization is equivalent to comparison of all prefix sums: a prefix that
extends beyond the end of either list takes that entire list. -/
public theorem partitionMajorizes_iff_sum_take_le {a b : List ℕ} (hsum : a.sum = b.sum) :
    PartitionMajorizes a b ↔ ∀ k, (b.take k).sum ≤ (a.take k).sum := by
  change (∀ k ≤ min a.length b.length, _) ↔ _
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  have hmono (l : List ℕ) : Monotone fun j => (l.take j).sum := by
    intro i j hij
    change (l.take i).sum ≤ (l.take j).sum
    have hp := List.take_append_drop i (l.take j)
    rw [List.take_take, min_eq_left hij] at hp
    rw [← hp, List.sum_append]
    omega
  by_cases ha : a.length ≤ k
  · rw [List.take_of_length_le ha, hsum]
    have hb := congrArg List.sum (List.take_append_drop k b)
    rw [List.sum_append] at hb
    omega
  · by_cases hb : b.length ≤ k
    · rw [List.take_of_length_le hb]
      have hh := h b.length (le_min (by omega) le_rfl)
      rw [List.take_length] at hh
      exact hh.trans (hmono a hb)
    · exact h _ (le_min (by omega) (by omega))

private theorem card_filter_lt_row (μ : YoungDiagram) (r : ℕ) :
    (μ.cells.filter fun c => c.1 < r).card = (μ.rowLens.take r).sum := by
  let l := μ.rowLens.take r
  have hs : l.SortedGE := μ.rowLens_sorted.pairwise.take.sortedGE
  have hp : ∀ x ∈ l, 0 < x := fun x hx => μ.pos_of_mem_rowLens x (List.mem_of_mem_take hx)
  let ν := ofRowLens l hs
  have h : (μ.cells.filter fun c => c.1 < r) = ν.cells := by
    ext ⟨i, j⟩
    simp only [mem_filter, YoungDiagram.mem_cells]
    change ((i, j) ∈ μ ∧ i < r) ↔ (i, j) ∈ ofRowLens l hs
    rw [mem_iff_lt_rowLen (μ := μ), mem_ofRowLens]
    simp only [l, List.length_take, List.getElem_take, get_rowLens, lt_min_iff]
    constructor
    · rintro ⟨hj, hi⟩
      have hlen : i < μ.rowLens.length := length_rowLens.symm ▸
        mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) (mem_iff_lt_rowLen.mpr hj))
      exact ⟨by omega, hj⟩
    · rintro ⟨hi, hj⟩
      exact ⟨hj, by omega⟩
  rw [h]
  change ν.card = l.sum
  rw [← sum_rowLens_eq_card, rowLens_ofRowLens_eq_self hp]

private theorem card_filter_lt_col (μ : YoungDiagram) (k : ℕ) :
    (μ.cells.filter fun c => c.2 < k).card = (μ.transpose.rowLens.take k).sum := by
  rw [← card_filter_lt_row]
  simp only [YoungDiagram.transpose, Equiv.finsetCongr_apply, filter_map, card_map]
  rfl

-- Both prefixes together count the union once and the shared rectangle twice. If the
-- corner is chosen at the height of column k, the union and the rectangle are both full.
private theorem ferrers_prefix_bound (μ : YoungDiagram) (r k : ℕ) :
    (μ.rowLens.take r).sum + (μ.transpose.rowLens.take k).sum ≤ μ.card + r * k ∧
      (r = μ.colLen k →
        (μ.rowLens.take r).sum + (μ.transpose.rowLens.take k).sum = μ.card + r * k) := by
  rw [← card_filter_lt_row, ← card_filter_lt_col]
  let rows := μ.cells.filter fun c => c.1 < r
  let cols := μ.cells.filter fun c => c.2 < k
  let rect := range r ×ˢ range k
  have hcard : rect.card = r * k := by simp [rect]
  have hunion : rows ∪ cols ⊆ μ.cells := union_subset (filter_subset _ _) (filter_subset _ _)
  have hinter : rows ∩ cols ⊆ rect := by
    intro c hc
    simp only [rows, cols, rect, mem_inter, mem_filter, mem_product, mem_range] at hc ⊢
    exact ⟨hc.1.2, hc.2.2⟩
  have hadd := card_union_add_card_inter rows cols
  change rows.card + cols.card ≤ μ.cells.card + r * k ∧ _
  refine ⟨by have := card_le_card hunion; have := card_le_card hinter; omega, ?_⟩
  intro hr
  have hu : rows ∪ cols = μ.cells := by
    refine subset_antisymm hunion fun c hc => ?_
    by_cases hk : c.2 < k
    · exact mem_union_right _ (mem_filter.mpr ⟨hc, hk⟩)
    · have hi := mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (le_of_not_gt hk) hc)
      exact mem_union_left _ (mem_filter.mpr ⟨hc, hr ▸ hi⟩)
  have hi : rows ∩ cols = rect := by
    refine subset_antisymm hinter fun c hc => ?_
    obtain ⟨hi, hk⟩ := mem_product.mp hc
    have hci : c.1 < μ.colLen k := hr ▸ mem_range.mp hi
    have hcell := μ.up_left_mem le_rfl (mem_range.mp hk).le (mem_iff_lt_colLen.mpr hci)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hcell, mem_range.mp hi⟩,
      mem_filter.mpr ⟨hcell, mem_range.mp hk⟩⟩
  rw [hu, hi, hcard] at hadd
  exact hadd.symm

private theorem transpose_prefix_le (μ ν : YoungDiagram) (hcard : μ.card = ν.card)
    (h : ∀ r, (ν.rowLens.take r).sum ≤ (μ.rowLens.take r).sum) (k : ℕ) :
    (μ.transpose.rowLens.take k).sum ≤ (ν.transpose.rowLens.take k).sum := by
  let r := ν.colLen k
  have hμ := (ferrers_prefix_bound μ r k).1
  have hν := (ferrers_prefix_bound ν r k).2 rfl
  have hr := h r
  omega

/-- **Conjugation reverses majorization.** For partitions $\alpha$ and $\beta$ of $n$, with parts
listed in decreasing order, $\alpha$ majorizes $\beta$ if and only if the conjugate partition
$\beta^*$ majorizes the conjugate partition $\alpha^*$, again with parts listed in decreasing
order.

This is Theorem 7.B.5 of Marshall, Olkin and Arnold, as quoted in the source.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, proof of Proposition 5 (citing [4], Theorem 7.B.5). -/
public theorem partitionMajorizes_iff_conjugate {n : ℕ} (α β : Nat.Partition n) :
    PartitionMajorizes (α.parts.sort (· ≥ ·)) (β.parts.sort (· ≥ ·)) ↔
      PartitionMajorizes ((conjugateParts β.parts).sort (· ≥ ·))
        ((conjugateParts α.parts).sort (· ≥ ·)) := by
  rw [sort_conjugateParts_eq_rowLens_transpose α, sort_conjugateParts_eq_rowLens_transpose β]
  suffices h : PartitionMajorizes (ofPartition α).rowLens (ofPartition β).rowLens ↔
      PartitionMajorizes (ofPartition β).transpose.rowLens (ofPartition α).transpose.rowLens by
    simpa only [rowLens_ofPartition_eq_sort_parts] using h
  have hc : (ofPartition α).card = (ofPartition β).card := by simp
  have hct : (ofPartition β).transpose.card = (ofPartition α).transpose.card := by
    simpa only [card_transpose] using hc.symm
  rw [partitionMajorizes_iff_sum_take_le (by simpa only [sum_rowLens_eq_card] using hc),
    partitionMajorizes_iff_sum_take_le (by simpa only [sum_rowLens_eq_card] using hct)]
  refine ⟨transpose_prefix_le _ _ hc, fun h => ?_⟩
  simpa only [transpose_transpose] using
    transpose_prefix_le (ofPartition β).transpose (ofPartition α).transpose hct h

private theorem card_cut_le_of_initial {A B : Finset ℕ} (hc : A.card = B.card)
    (hb : ∀ {i j : ℕ}, i ≤ j → j ∈ B → i ∈ B) (k : ℕ) :
    (A.filter (· < k)).card ≤ (B.filter (· < k)).card := by
  classical
  by_cases h : ∀ j ∈ B, j < k
  · have e : B.filter (· < k) = B := by
      ext j
      simp only [mem_filter]
      exact ⟨And.left, fun hj => ⟨hj, h j hj⟩⟩
    rw [e, ← hc]
    exact card_le_card (filter_subset _ _)
  · obtain ⟨j, hj, hjk⟩ : ∃ j ∈ B, k ≤ j := by
      by_contra! hn
      exact h hn
    have e : B.filter (· < k) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      exact ⟨And.right, fun hi => ⟨hb (by omega : i ≤ j) hj, hi⟩⟩
    rw [e]
    exact card_le_card fun i hi => mem_range.mpr (mem_filter.mp hi).2

private def diagRows (l : List ℕ) (d : ℕ) : Finset ℕ :=
  (range (d + 1)).filter fun i => d < l.getD i 0 + i

private theorem sum_take_getD (a : List ℕ) (k : ℕ) :
    (a.take k).sum = ∑ i ∈ range k, a.getD i 0 := by
  induction a generalizing k with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ']
      simp [ih, List.getD, add_comm]

private theorem sum_cut_diagRows (a : List ℕ) (k T : ℕ)
    (bound : ∀ i ∈ range k, a.getD i 0 + i ≤ T) :
    ∑ d ∈ range T, ((diagRows a d).filter (· < k)).card = (a.take k).sum := by
  classical
  have per (d : ℕ) : ((diagRows a d).filter (· < k)).card =
      ∑ i ∈ range k, (if i ≤ d ∧ d < a.getD i 0 + i then 1 else 0) := by
    have e : (diagRows a d).filter (· < k) =
        (range k).filter (fun i => i ≤ d ∧ d < a.getD i 0 + i) := by
      ext i
      simp only [diagRows, mem_filter, mem_range]
      omega
    rw [e, ← Finset.sum_filter]
    simp
  simp_rw [per]
  rw [Finset.sum_comm, sum_take_getD]
  apply sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have e : (range T).filter (fun d => i ≤ d ∧ d < a.getD i 0 + i) =
      Ico i (a.getD i 0 + i) := by
    ext d
    simp only [mem_filter, mem_range, mem_Ico]
    have := bound i hi
    omega
  rw [e]
  simp

private theorem ends_antitone_pos (a : List ℕ) : a.Pairwise (· > ·) →
    ∀ i j : ℕ, i ≤ j → 0 < a.getD j 0 → a.getD j 0 + j ≤ a.getD i 0 + i := by
  induction a with
  | nil => simp [List.getD]
  | cons x xs ih =>
    intro hs i j hij hp
    obtain ⟨hx, hs'⟩ := List.pairwise_cons.mp hs
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j =>
      have hp' : 0 < xs.getD j 0 := by simpa [List.getD] using hp
      cases i with
      | zero =>
        have h := ih hs' 0 j (Nat.zero_le _) hp'
        have h0 : xs.getD 0 0 < x := by
          cases xs with
          | nil => simp [List.getD] at hp'
          | cons y ys => simpa [List.getD] using hx y (by simp)
        simp [List.getD] at h h0 ⊢
        omega
      | succ i =>
        have h := ih hs' i j (by omega) hp'
        simpa [List.getD, Nat.add_assoc] using Nat.succ_le_succ h

private theorem diagRows_initial {a : List ℕ} (ha : a.SortedGT) (d : ℕ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ∈ diagRows a d) : i ∈ diagRows a d := by
  simp only [diagRows, mem_filter, mem_range] at hj ⊢
  have := ends_antitone_pos a ha.pairwise i j hij (by omega)
  omega

private theorem diagRows_card {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    (diagRows (p.parts.sort (· ≥ ·)) d).card = diagonalSequence p.parts (d + 1) := by
  rw [diagonalSequence_eq]
  simp only [diagRows, rowLen_eq_getD_sort_parts, Nat.succ_le_iff]

private theorem majorizes_of_diagRows {a b : List ℕ} (ha : a.SortedGT)
    (h : ∀ d, (diagRows b d).card = (diagRows a d).card) : PartitionMajorizes a b := by
  intro k _
  let f (i : ℕ) := max (a.getD i 0 + i) (b.getD i 0 + i)
  let T := (range k).sup f
  have hab (i : ℕ) (hi : i ∈ range k) : f i ≤ T := Finset.le_sup hi
  have hA (i : ℕ) (hi : i ∈ range k) : a.getD i 0 + i ≤ T :=
    (le_max_left _ _).trans (hab i hi)
  have hB (i : ℕ) (hi : i ∈ range k) : b.getD i 0 + i ≤ T :=
    (le_max_right _ _).trans (hab i hi)
  calc
    _ = ∑ d ∈ range T, ((diagRows b d).filter (· < k)).card := (sum_cut_diagRows b k T hB).symm
    _ ≤ ∑ d ∈ range T, ((diagRows a d).filter (· < k)).card :=
      sum_le_sum fun d _ => card_cut_le_of_initial (h d) (diagRows_initial ha d) k
    _ = _ := sum_cut_diagRows a k T hA

/-- **The diagonal class lies between the maximal and minimal partitions in majorization.** Let
$p$ be a partition of $n$, let $q$ be a natural number and $s = (s_k)$ a sequence of natural
numbers, and suppose that the diagonal sequence of $p$ is $(1, 2, \dots, q, q^{(s_q)},
(q-1)^{(s_{q-1})}, \dots, 1^{(s_1)})$ followed by zeros, where $v^{(m)}$ denotes $m$ copies of
$v$. Let $\alpha$ be the parts of $p$ in decreasing order, let
$\bar\alpha = (\bar\alpha_1, \dots, \bar\alpha_q)$ with
$\bar\alpha_i = q - i + 1 + \sum_{k=i}^{q} s_k$, and let
$\underline\alpha = (q^{(s_q + 1)}, (q-1)^{(s_{q-1} + 1)}, \dots, 1^{(s_1 + 1)})$. Then
$\bar\alpha \succ \alpha$ and $\alpha \succ \underline\alpha$, where for lists $a$ and $b$,
$a \succ b$ means $b_1 + \dots + b_k \le a_1 + \dots + a_k$ for every $k$ up to the length of
the shorter list.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 5. -/
public theorem diagonalMaxPartition_majorizes_majorizes_min {n : ℕ}
    (p : Nat.Partition n) (q : ℕ) (s : ℕ → ℕ)
    (hd : diagonalSequence p.parts = diagonalOfList (diagonalNormalForm q s)) :
    PartitionMajorizes (diagonalMaxPartition q s) (p.parts.sort (· ≥ ·)) ∧
      PartitionMajorizes (p.parts.sort (· ≥ ·)) (diagonalMinPartition q s) := by
  let rows := diagonalMaxPartition q s
  have hsorted : rows.SortedGT := diagonalMaxPartition_sortedGT q s
  obtain ⟨γ, hγ, hγsort, hdγ⟩ := exists_diagonalMaxRepresentative p q s hd
  have hmax (r : Nat.Partition n)
      (hr : diagonalSequence r.parts = diagonalOfList (diagonalNormalForm q s)) :
      PartitionMajorizes rows (r.parts.sort (· ≥ ·)) := by
    apply majorizes_of_diagRows hsorted
    intro d
    calc
      _ = diagonalSequence r.parts (d + 1) := diagRows_card r d
      _ = diagonalSequence γ.parts (d + 1) := congrFun (hr.trans hdγ.symm) _
      _ = _ := by simpa only [hγsort] using (diagRows_card γ d).symm
  have hmin := sort_parts_conjugate_of_diagonalMax γ q s hγ
  refine ⟨hmax p hd, ?_⟩
  rw [← hmin, partitionMajorizes_iff_conjugate]
  rw [← parts_conjugate_eq_conjugateParts γ.conjugate, Nat.Partition.conjugate_conjugate,
    hγsort, ← parts_conjugate_eq_conjugateParts p]
  exact hmax p.conjugate ((diagonalSequence_parts_conjugate p).trans hd)

end MetaMathlibExt

namespace MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences

open Finset YoungDiagram MetaMathlibExt

-- In each row the odd weights indexed by the columns sum to the square of the row length.
private theorem sum_rowLens_sq (μ : YoungDiagram) :
    (μ.rowLens.map (· ^ 2)).sum = ∑ c ∈ μ.cells, (2 * c.2 + 1) := by
  have hrow : ∀ c ∈ μ.cells, c.1 ∈ range (μ.colLen 0) := by
    intro c hc
    rw [mem_range, ← mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le _) hc
  rw [← sum_fiberwise_of_maps_to hrow (fun c => 2 * c.2 + 1)]
  rw [rowLens, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, ← Multiset.range,
    ← Finset.range_val, ← Finset.sum_eq_multiset_sum]
  apply sum_congr rfl
  intro i hi
  change μ.rowLen i ^ 2 = ∑ c ∈ μ.row i, (2 * c.2 + 1)
  rw [row_eq_prod, sum_product, sum_singleton, sum_add_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, mul_one, mul_comm 2]
  change μ.rowLen i ^ 2 = (∑ j ∈ range (μ.rowLen i), j) * 2 + μ.rowLen i
  rw [Finset.sum_range_id_mul_two]
  cases μ.rowLen i with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

private theorem sum_sq_eq_diagonal_weight {n : ℕ} (p : Nat.Partition n) :
    (p.parts.map (· ^ 2)).sum + ((conjugateParts p.parts).map (· ^ 2)).sum =
      2 * ∑ k ∈ Icc 1 (2 * n), k * diagonalSequence p.parts k := by
  let μ := ofPartition p
  have hrows : (μ.rowLens : Multiset ℕ) = p.parts := by
    rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hcols : (μ.transpose.rowLens : Multiset ℕ) = conjugateParts p.parts := by
    rw [← sort_conjugateParts_eq_rowLens_transpose p, Multiset.sort_eq]
  conv_lhs => rw [← hcols, ← hrows]
  rw [Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe,
    sum_rowLens_sq, sum_rowLens_sq]
  have htranspose : ∑ c ∈ μ.transpose.cells, (2 * c.2 + 1) =
      ∑ c ∈ μ.cells, (2 * c.1 + 1) := by
    simp only [YoungDiagram.transpose, Equiv.finsetCongr_apply, sum_map]
    rfl
  rw [htranspose, ← sum_add_distrib]
  have hweight (c : ℕ × ℕ) : (2 * c.2 + 1) + (2 * c.1 + 1) = 2 * (c.1 + c.2 + 1) := by ring
  simp_rw [hweight]
  conv_rhs => rw [mul_sum]
  have hmaps : ∀ c ∈ μ.cells, c.1 + c.2 + 1 ∈ Icc 1 (2 * n) := by
    rintro ⟨i, j⟩ hc
    have hi := mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) hc)
    have hj := mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl hc)
    have hcol : μ.colLen 0 ≤ n := by
      rw [colLen_eq_card, ← card_ofPartition p]
      exact card_le_card (filter_subset _ _)
    have hrow : μ.rowLen 0 ≤ n := by
      rw [rowLen_eq_card, ← card_ofPartition p]
      exact card_le_card (filter_subset _ _)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← sum_fiberwise_of_maps_to' hmaps (fun k => 2 * k)]
  apply sum_congr rfl
  intro k hk
  have hkpos := (mem_Icc.mp hk).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfilter : (μ.cells.filter fun c => c.1 + c.2 + 1 = j + 1) =
      (antidiagonal j).filter (fun c => c ∈ μ) := by
    ext c
    simp only [mem_filter, YoungDiagram.mem_cells, mem_antidiagonal, Nat.add_right_cancel_iff,
      and_comm]
  rw [hfilter, sum_const, ← diagonalSequence_succ_eq_card p j, nsmul_eq_mul]
  change diagonalSequence p.parts (j + 1) * (2 * (j + 1)) =
    2 * ((j + 1) * diagonalSequence p.parts (j + 1))
  ac_rfl

/-- **Sums of squared parts and the diagonal sequence.** Let $\alpha$ be a partition of $n$ with
diagonal sequence $(d_k)_{k \ge 1}$ and conjugate partition $\alpha^*$, and write $s(\gamma)$ for
the sum of the squares of the parts of a partition $\gamma$. Then
$s(\alpha) + s(\alpha^*) = 2 \sum_{k=1}^{2n} k \, d_k$. Consequently every partition $\beta$ of
$n$ with the same diagonal sequence as $\alpha$ satisfies
$s(\beta) + s(\beta^*) = s(\alpha) + s(\alpha^*)$.

The paper sums only up to the last diagonal $t + \alpha_1 - 1$, where $t$ is the number of parts
and $\alpha_1$ the largest part; summing to $2n$ adds only zero terms.

Source: Michael Neubauer and Harmony Vargas, *Diagonal Sequences of Integer Partitions*,
INTEGERS 25 (2025), Article A60, Proposition 4. -/
public theorem sum_sq_add_sum_sq_conjugate_eq {n : ℕ} (p : Nat.Partition n) :
    (p.parts.map (· ^ 2)).sum + ((conjugateParts p.parts).map (· ^ 2)).sum =
        2 * ∑ k ∈ Finset.Icc 1 (2 * n), k * diagonalSequence p.parts k ∧
      ∀ β : Nat.Partition n, diagonalSequence β.parts = diagonalSequence p.parts →
        (β.parts.map (· ^ 2)).sum + ((conjugateParts β.parts).map (· ^ 2)).sum =
          (p.parts.map (· ^ 2)).sum + ((conjugateParts p.parts).map (· ^ 2)).sum := by
  refine ⟨sum_sq_eq_diagonal_weight p, fun β h ↦ ?_⟩
  rw [sum_sq_eq_diagonal_weight β, sum_sq_eq_diagonal_weight p, h]

end MathlibExt.Combinatorics.Enumerative.Partition.ExtremalDiagonalSequences
