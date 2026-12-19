/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Maximal perfect haplotype blocks and their linear-time enumeration

The positional-BWT method of J. Alanko, H. Bannai, B. Cazaux, P. Peterlongo and J. Stoye,
*Finding all maximal perfect haplotype blocks in linear time*, Algorithms for Molecular Biology
15 (2020) 2 (Definitions 1–2, Lemmas 1–2 and the second linear-time method, based on the
positional BWT), with the positional BWT and its divergence array of R. Durbin, *Efficient
haplotype matching and storage using the positional Burrows–Wheeler transform (PBWT)*,
Bioinformatics 30 (2014) 1266–1272.

A haplotype matrix is `S : Fin k → Fin n → Fin σ`: `k` sequences (its rows) of common length `n`
(its sites, or columns) over the alphabet `Fin σ`. A maximal perfect haplotype block is a set `K`
of at least two rows that agree on an interval `[i, j]` of sites and that cannot be extended to
the left, to the right or by another row (`IsMaximalPerfectBlock`). The positional BWT sorts the
rows by their prefixes read from right to left (`pbwtOrder`, with ranks `pbwtRank`), and its
divergence array (`divergence`) records where adjacent rows in that order start to agree. The
maximality conditions are read from the divergence array (`IsAvailableBlock`), and all blocks
are found site by site with a stack (`findBlocks`).

Rows, sites, ranks and divergence values are numbered from `0` here: row `u` is the source's row
`u + 1`, site `q` is its site `q + 1`, rank `r` is its rank `r + 1`, and a block `(K, i, j)`
here is its block `(K', i + 1, j + 1)` with `K' = {u + 1 | u ∈ K}`. Under this shift, the
source's arrays `a_l`, `a_l⁻¹` and `d_l` of column `l` correspond to `pbwtOrder S l`,
`pbwtRank S l` and `divergence S l` here, for the prefixes of length `l` (those ending at site
`l - 1`), with each entry of `divergence S l` equal to the source's entry minus one. The source
sorts the prefixes with `≤` and leaves the order of rows with equal prefixes open (it
assumes the rows distinct for simplicity of presentation); here they are ordered by index, as
Durbin's stable update orders them, and no distinctness assumption is needed.

`maximal_perfect_haplotype_blocks_linear_time` states:

* (Lemma 1) the ranks in `pbwtOrder S (j + 1)` of the rows of a maximal perfect haplotype block
  `(K, i, j)` form an interval `[x, y]`, and `(i, j; x, y)` is an available block;
* at most `k` available blocks end at any site;
* (Lemma 2) an available block `(i, j; x, y)` is a maximal perfect haplotype block, with the
  rows of ranks `x, …, y`, if and only if `j` is the last site or those rows do not all carry the
  same symbol at site `j + 1`;
* `findBlocks` lists every maximal perfect haplotype block exactly once and takes at most
  `(σ + 5) k n + 1` units of time in the cost model below, which is `O(k n)`, linear in the size
  of the matrix, for an alphabet of fixed size `σ`;
* there are at most `k n` maximal perfect haplotype blocks.

## Algorithm and cost model

When `k ≥ 2` and `n ≥ 1`, `findBlocks` keeps the positional BWT `a` and the divergence array `d`
of the current prefix length as arrays of length `k`, starting from the identity order and the
zero array of the empty prefixes, and for each site `j` in turn:

1. updates them to the prefixes ending at site `j` by Durbin's stable partition (`pbwtStep`): one
   pass over the `k` ranks for each symbol `c`, which appends each row that carries `c` at site `j`
   with the maximum of the divergence values passed since the previous such row (`bucketPass`);
2. if `j + 1 < n`, computes the prefix sums of the bit vector that marks the ranks whose row
   differs at site `j + 1` from the row before it (`columnSums`);
3. scans the ranks `1, …, k`, with a sentinel divergence value `j + 1` at rank `k`, keeping a stack
   of pairs (rank, nearest rank to its left with a divergence value at least as large) above the
   entry of rank `0`, a variant of the stack enumeration of LCP intervals of M. I. Abouelhoda,
   S. Kurtz and E. Ohlebusch, *Replacing suffix trees with enhanced suffix arrays*, Journal of
   Discrete Algorithms 2 (2004) 53–86 (`stackScan`); popping a rank reports its interval if it is
   an available block that is right-maximal, which the prefix sums test in constant time
   (`reportColumn`);
4. writes out `a` and the colexicographic ranges `(i, x, y)` of the blocks found.

As in the source, a block ending at site `j` is reported by its colexicographic range `[x, y]`
and the array `a` of site `j`, from which `decodeBlocks` reads its rows `a[x], …, a[y]`; listing
the rows of every block explicitly instead takes time proportional to the total size of the
blocks.

The time annotations charge one unit for each rank read in each pass of step 1 (reading the row,
its symbol and its divergence value, a comparison, a maximum and possibly writing the row and its
new divergence value); one for each rank after the first in step 2; one for each rank in step 3
and one for each pop of the stack together with its report; `k` units at each site for writing
out `a`; `k` units for setting up the initial arrays; and one unit for the initial test of
`k < 2 ∨ n = 0`. Reading an entry of the matrix or of an array, pushing onto or popping from the
stack, and comparing or adding numbers take constant time, as in the RAM model with arrays; the
lists in the code stand for such arrays, and writing the rows of each pass of step 1 directly
after those of the previous pass is not charged beyond the units of the passes. Each site then
costs at most `(σ + 4) k` units, so with `k ≥ 2` and `n ≥ 1` the total is at most
`(σ + 5) k n + 1`; otherwise `findBlocks` returns no block after the initial test.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Haplotyping.PerfectHaplotypeBlocks

open Finset

variable {k n σ : ℕ}

/-! ### Definitions -/

/-- **Rows that agree on an interval of sites.** For a haplotype matrix `S` with sites numbered
from `0`, a set `K` of rows and sites `i, j`: every two rows `s, t ∈ K` carry the same symbol at
every site `q` with `i ≤ q ≤ j` (the equality condition of Definition 1 of Alanko et al.). It holds
trivially when `j < i` or when `K` has at most one row. -/
def IsPerfect (S : Fin k → Fin n → Fin σ) (K : Finset (Fin k)) (i j : ℕ) : Prop :=
  ∀ s ∈ K, ∀ t ∈ K, ∀ q : Fin n, i ≤ (q : ℕ) → (q : ℕ) ≤ j → S s q = S t q

/-- **Maximal perfect haplotype block** (Definition 1 of Alanko et al., with sites numbered from
`0`). For a haplotype matrix `S` with `k` rows and `n` sites, a set `K` of rows and sites `i, j`:
`K` has at least two rows, `i ≤ j < n`, the rows of `K` agree at every site of `[i, j]`, they do
not all agree at site `i - 1` unless `i = 0`, they do not all agree at site `j + 1` unless `j` is
the last site, and no set of rows strictly containing `K` agrees at every site of `[i, j]`. -/
structure IsMaximalPerfectBlock (S : Fin k → Fin n → Fin σ) (K : Finset (Fin k)) (i j : ℕ) :
    Prop where
  /-- The block has at least two rows. -/
  two_le_card : 2 ≤ K.card
  /-- The interval of sites is nonempty. -/
  le : i ≤ j
  /-- The interval ends at a site of the matrix. -/
  lt : j < n
  /-- Equality: the rows agree at every site of `[i, j]`. -/
  perfect : IsPerfect S K i j
  /-- Left-maximality: `i = 0`, or two rows of `K` differ at site `i - 1`. -/
  left : i = 0 ∨ ∃ q : Fin n, (q : ℕ) + 1 = i ∧ ∃ s ∈ K, ∃ t ∈ K, S s q ≠ S t q
  /-- Right-maximality: `j` is the last site, or two rows of `K` differ at site `j + 1`. -/
  right : j + 1 = n ∨ ∃ q : Fin n, (q : ℕ) = j + 1 ∧ ∃ s ∈ K, ∃ t ∈ K, S s q ≠ S t q
  /-- Row-maximality: no strictly larger set of rows agrees at every site of `[i, j]`. -/
  row : ¬ ∃ K' : Finset (Fin k), K ⊂ K' ∧ IsPerfect S K' i j

/-- **Colexicographic key of a row.** The key by which the positional BWT sorts the rows for
prefixes of length `m`: the prefix `S u 0, …, S u (m - 1)` of row `u` (the whole row when
`m ≥ n`) read from right to left, compared lexicographically, and then the index `u`. Rows are
thus ordered by their prefixes of length `m` in colexicographic order, and rows with equal
prefixes by index. -/
def colexKey (S : Fin k → Fin n → Fin σ) (m : ℕ) (u : Fin k) : Lex (List (Fin σ) × Fin k) :=
  toLex (((List.ofFn (S u)).take m).reverse, u)

/-- **Positional BWT order** `a_m`. The list of all `k` rows sorted by `colexKey S m`: by their
prefixes of length `m` in colexicographic (right-to-left lexicographic) order, and rows with equal
prefixes by index (`pairwise_pbwtOrder`, `perm_pbwtOrder`). For `1 ≤ m ≤ n` it is an array `a_m`
of Alanko et al. (exactly Durbin's) for the prefixes ending at site `m - 1`, with ranks numbered
from `0`. -/
def pbwtOrder (S : Fin k → Fin n → Fin σ) (m : ℕ) : List (Fin k) :=
  (List.finRange k).mergeSort (fun u v => decide (colexKey S m u ≤ colexKey S m v))

/-- **Rank in the positional BWT** `a_m⁻¹`. The position, counted from `0`, of row `u` in
`pbwtOrder S m`; it is below `k`, and distinct rows have distinct ranks. -/
def pbwtRank (S : Fin k → Fin n → Fin σ) (m : ℕ) (u : Fin k) : ℕ := (pbwtOrder S m).idxOf u

/-- **Agreement of two rows on a range of sites.** Rows `u` and `v` carry the same symbol at every
site `q` with `i ≤ q < m`. -/
def AgreeOn (S : Fin k → Fin n → Fin σ) (u v : Fin k) (i m : ℕ) : Prop :=
  ∀ q : Fin n, i ≤ (q : ℕ) → (q : ℕ) < m → S u q = S v q

/-- **Start of the common suffix of two prefixes.** For a prefix length `m` and rows `u, v`: one
more than the last site `q < m` at which `S u q ≠ S v q`, or `0` if the rows agree at every site
below `m`. It is the first site of the longest common suffix of their prefixes of length `m`
(`lcsStart_le_iff`), at most `m`, and equal to `m` when the rows differ at site `m - 1`. -/
def lcsStart (S : Fin k → Fin n → Fin σ) (m : ℕ) (u v : Fin k) : ℕ :=
  (univ.filter (fun q : Fin n => (q : ℕ) < m ∧ S u q ≠ S v q)).sup (fun q => (q : ℕ) + 1)

/-- **Divergence values along a list of rows.** For a prefix length `m` and a list `A` of rows,
the list of the same length whose entry at position `0` is `m` and whose entry at each position
`r ≥ 1` is `lcsStart S m A[r - 1] A[r]`; it is empty when `A` is empty. -/
def divOf (S : Fin k → Fin n → Fin σ) (m : ℕ) : List (Fin k) → List ℕ
  | [] => []
  | u :: A => m :: List.zipWith (lcsStart S m) (u :: A) A

/-- **Divergence array** `d_m` of the positional BWT. The list of length `k`, empty when `k = 0`;
otherwise its entry at rank `0` is `m` and its entry at each rank `r` with `1 ≤ r < k` is
`lcsStart S m a[r - 1] a[r]`, for `a = pbwtOrder S m`: one more than the last site below `m` at
which the rows of ranks `r - 1` and `r` differ, or `0` if they agree below `m`. For `1 ≤ m ≤ n`
each entry is the entry of the divergence array `d_m` of Alanko et al. for this order (whose
sites are numbered from `1`), minus one; at each rank `r` with `1 ≤ r < k` it equals Durbin's
`d_m[r]` (whose sites are numbered from `0`). -/
def divergence (S : Fin k → Fin n → Fin σ) (m : ℕ) : List ℕ := divOf S m (pbwtOrder S m)

/-- **Rows of a range of ranks.** The set of the rows `A[x], A[x + 1], …, A[y]` of a list `A`:
positions from the length of `A` on are ignored, and the set is empty when `y < x`. -/
def blockRows (A : List (Fin k)) (x y : ℕ) : Finset (Fin k) :=
  ((A.drop x).take (y + 1 - x)).toFinset

/-- **Available block** (Definition 2 of Alanko et al., with sites and ranks numbered from `0`).
A quadruple `(i, j; x, y)` with `i ≤ j < n` and `x < y < k` such that, for the divergence array
`d = divergence S (j + 1)` of the prefixes ending at site `j`: `d[r] ≤ i` for every rank `r` with
`x < r ≤ y` (equality), `d[r] = i` for at least one such `r` (left-maximality), and (`x = 0` or
`d[x] > i`) and (`y + 1 = k` or `d[y + 1] > i`) (row-maximality). The entries of `d` read here
have rank below `k`, the length of `d`, except `d[y + 1]` when `y + 1 = k`, which then does not
matter. -/
def IsAvailableBlock (S : Fin k → Fin n → Fin σ) (i j x y : ℕ) : Prop :=
  i ≤ j ∧ j < n ∧ x < y ∧ y < k ∧
    (∀ r, x < r → r ≤ y → (divergence S (j + 1)).getD r 0 ≤ i) ∧
    (∃ r, x < r ∧ r ≤ y ∧ (divergence S (j + 1)).getD r 0 = i) ∧
    (x = 0 ∨ i < (divergence S (j + 1)).getD x 0) ∧
    (y + 1 = k ∨ i < (divergence S (j + 1)).getD (y + 1) 0)

/-! ### The positional BWT order -/

variable (S : Fin k → Fin n → Fin σ)

theorem colexKey_injective (m : ℕ) : Function.Injective (colexKey S m) := by
  intro u v h
  simpa [colexKey] using congrArg (fun z => (ofLex z).2) h

theorem colexKey_succ_lt {m : ℕ} (hm : m < n) (u v : Fin k) :
    colexKey S (m + 1) u < colexKey S (m + 1) v ↔
      S u ⟨m, hm⟩ < S v ⟨m, hm⟩ ∨
        (S u ⟨m, hm⟩ = S v ⟨m, hm⟩ ∧ colexKey S m u < colexKey S m v) := by
  have htake : ∀ w : Fin k, ((List.ofFn (S w)).take (m + 1)).reverse =
      S w ⟨m, hm⟩ :: ((List.ofFn (S w)).take m).reverse := by
    intro w
    rw [List.take_add_one, List.reverse_append]
    simp [hm]
  simp only [colexKey, htake, Prod.Lex.toLex_lt_toLex, List.cons_lt_cons_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · rcases h with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, Or.inl h'⟩
    · simp only [List.cons.injEq] at h1
      exact Or.inr ⟨h1.1, Or.inr ⟨h1.2, h2⟩⟩
  · rintro (h | ⟨h, h' | ⟨h1, h2⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr ⟨by rw [h, h1], h2⟩

theorem perm_pbwtOrder (m : ℕ) : List.Perm (pbwtOrder S m) (List.finRange k) :=
  List.mergeSort_perm _ _

theorem mem_pbwtOrder (m : ℕ) (u : Fin k) : u ∈ pbwtOrder S m :=
  (perm_pbwtOrder S m).symm.subset (List.mem_finRange u)

theorem nodup_pbwtOrder (m : ℕ) : (pbwtOrder S m).Nodup :=
  (perm_pbwtOrder S m).symm.nodup_iff.1 (List.nodup_finRange k)

theorem length_pbwtOrder (m : ℕ) : (pbwtOrder S m).length = k := by
  rw [(perm_pbwtOrder S m).length_eq, List.length_finRange]

theorem pairwise_pbwtOrder (m : ℕ) :
    (pbwtOrder S m).Pairwise (fun u v => colexKey S m u < colexKey S m v) := by
  have h := List.pairwise_mergeSort (l := List.finRange k)
    (le := fun u v => decide (colexKey S m u ≤ colexKey S m v))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (by intro a b; simp only [decide_eq_true_eq, Bool.or_eq_true]; exact le_total _ _)
  refine (h.and (nodup_pbwtOrder S m)).imp ?_
  rintro u v ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1
  exact lt_of_le_of_ne h1 (fun h => h2 (colexKey_injective S m h))

-- Durbin's update: the order for prefixes of length `m + 1` is the stable partition of the
-- order for length `m` by the symbol at site `m`.
theorem pbwtOrder_succ {m : ℕ} (hm : m < n) :
    pbwtOrder S (m + 1) = (List.finRange σ).flatMap
      (fun c => (pbwtOrder S m).filter (fun u => S u ⟨m, hm⟩ = c)) := by
  have hnd : ((List.finRange σ).flatMap
      (fun c => (pbwtOrder S m).filter (fun u => S u ⟨m, hm⟩ = c))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => (nodup_pbwtOrder S m).filter _, ?_⟩
    refine (List.nodup_finRange σ).pairwise_of_forall_ne ?_
    intro a _ b _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_filter, decide_eq_true_eq]
    rintro u ⟨_, hu⟩ ⟨_, hu'⟩
    exact hab (hu.symm.trans hu')
  have hperm : List.Perm (pbwtOrder S (m + 1)) ((List.finRange σ).flatMap
      (fun c => (pbwtOrder S m).filter (fun u => S u ⟨m, hm⟩ = c))) := by
    rw [List.perm_ext_iff_of_nodup (nodup_pbwtOrder S _) hnd]
    intro u
    simp [mem_pbwtOrder]
  refine hperm.eq_of_pairwise (le := fun u v => colexKey S (m + 1) u < colexKey S (m + 1) v)
    (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) (pairwise_pbwtOrder S _) ?_
  rw [List.pairwise_flatMap]
  constructor
  · intro c _
    refine ((pairwise_pbwtOrder S m).filter _).imp_of_mem ?_
    intro u v hu hv huv
    simp only [List.mem_filter, decide_eq_true_eq] at hu hv
    exact (colexKey_succ_lt S hm u v).2 (Or.inr ⟨hu.2.trans hv.2.symm, huv⟩)
  · refine (List.pairwise_lt_finRange σ).imp ?_
    intro a b hab u hu v hv
    simp only [List.mem_filter, decide_eq_true_eq] at hu hv
    exact (colexKey_succ_lt S hm u v).2 (Or.inl (by rw [hu.2, hv.2]; exact hab))

/-! ### Agreement of rows and the divergence array -/

variable {S}

theorem AgreeOn.symm {u v : Fin k} {i m : ℕ} (h : AgreeOn S u v i m) : AgreeOn S v u i m :=
  fun q h1 h2 => (h q h1 h2).symm

theorem AgreeOn.trans {u v w : Fin k} {i m : ℕ} (h : AgreeOn S u v i m)
    (h' : AgreeOn S v w i m) : AgreeOn S u w i m :=
  fun q h1 h2 => (h q h1 h2).trans (h' q h1 h2)

theorem agreeOn_refl (u : Fin k) (i m : ℕ) : AgreeOn S u u i m := fun _ _ _ => rfl

theorem agreeOn_succ {u v : Fin k} {i m : ℕ} (hm : m < n) :
    AgreeOn S u v i (m + 1) ↔ AgreeOn S u v i m ∧ (i ≤ m → S u ⟨m, hm⟩ = S v ⟨m, hm⟩) := by
  constructor
  · intro h
    exact ⟨fun q h1 h2 => h q h1 (by omega), fun hi => h ⟨m, hm⟩ hi (by simp)⟩
  · rintro ⟨h, h'⟩ q h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
    · exact h q h1 h2
    · have hq : q = ⟨m, hm⟩ := Fin.ext h2
      subst hq
      exact h' h1

theorem lcsStart_le_iff {m i : ℕ} {u v : Fin k} : lcsStart S m u v ≤ i ↔ AgreeOn S u v i m := by
  simp only [lcsStart, Finset.sup_le_iff, mem_filter, mem_univ, true_and, AgreeOn]
  constructor
  · intro h q h1 h2
    by_contra hne
    have := h q ⟨h2, hne⟩
    omega
  · rintro h q ⟨h1, h2⟩
    by_contra hlt
    exact h2 (h q (by omega) h1)

theorem lcsStart_le (m : ℕ) (u v : Fin k) : lcsStart S m u v ≤ m :=
  lcsStart_le_iff.2 (fun _ h1 h2 => absurd h2 (by omega))

theorem lcsStart_self (m : ℕ) (u : Fin k) : lcsStart S m u u = 0 :=
  Nat.le_zero.1 (lcsStart_le_iff.2 (agreeOn_refl u 0 m))

theorem lcsStart_succ_of_eq {m : ℕ} (hm : m < n) {u v : Fin k}
    (h : S u ⟨m, hm⟩ = S v ⟨m, hm⟩) : lcsStart S (m + 1) u v = lcsStart S m u v := by
  refine eq_of_forall_ge_iff (fun i => ?_)
  rw [lcsStart_le_iff, lcsStart_le_iff, agreeOn_succ hm]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', fun _ => h⟩⟩

theorem lcsStart_succ_of_ne {m : ℕ} (hm : m < n) {u v : Fin k}
    (h : S u ⟨m, hm⟩ ≠ S v ⟨m, hm⟩) : lcsStart S (m + 1) u v = m + 1 := by
  refine le_antisymm (lcsStart_le _ _ _) ?_
  by_contra hlt
  have h' := (lcsStart_le_iff (S := S)).1 (show lcsStart S (m + 1) u v ≤ m by omega)
  exact h (((agreeOn_succ hm).1 h').2 le_rfl)

-- Convexity: a row between two rows in the colexicographic order agrees with them wherever
-- they agree with each other.
theorem agreeOn_of_between {m i : ℕ} (hm : m ≤ n) {u w v : Fin k}
    (huw : colexKey S m u ≤ colexKey S m w) (hwv : colexKey S m w ≤ colexKey S m v)
    (h : AgreeOn S u v i m) : AgreeOn S u w i m := by
  induction m generalizing u w v with
  | zero => exact fun q _ h2 => absurd h2 (by omega)
  | succ m ih =>
    have hm' : m < n := by omega
    rcases eq_or_lt_of_le huw with huw | huw
    · rw [colexKey_injective S _ huw]; exact agreeOn_refl _ _ _
    rcases eq_or_lt_of_le hwv with hwv | hwv
    · rw [colexKey_injective S _ hwv]; exact h
    rw [agreeOn_succ hm'] at h ⊢
    by_cases hi : i ≤ m
    · have hc := h.2 hi
      rw [colexKey_succ_lt S hm'] at huw hwv
      have hcw : S u ⟨m, hm'⟩ = S w ⟨m, hm'⟩ := by
        rcases huw with huw | huw <;> rcases hwv with hwv | hwv
        · exact absurd (huw.trans (hwv.trans_eq hc.symm)) (lt_irrefl _)
        · exact absurd (huw.trans_eq (hwv.1.trans hc.symm)) (lt_irrefl _)
        · exact huw.1
        · exact huw.1
      have hk : colexKey S m u < colexKey S m w ∧ colexKey S m w < colexKey S m v := by
        rcases huw with huw | huw
        · exact absurd hcw (ne_of_lt huw)
        rcases hwv with hwv | hwv
        · exact absurd (hcw.symm.trans hc) (ne_of_lt hwv)
        exact ⟨huw.2, hwv.2⟩
      exact ⟨ih (by omega) hk.1.le hk.2.le h.1, fun _ => hcw⟩
    · exact ⟨fun q h1 h2 => absurd h1 (by omega), fun h' => absurd h' hi⟩

theorem length_divOf (m : ℕ) (A : List (Fin k)) : (divOf S m A).length = A.length := by
  cases A with
  | nil => rfl
  | cons a A => simp [divOf]

theorem getD_divOf_zero {m : ℕ} {A : List (Fin k)} (hA : A ≠ []) :
    (divOf S m A).getD 0 0 = m := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a A => simp [divOf]

theorem getD_divOf_succ {m t : ℕ} {A : List (Fin k)} (ht : t + 1 < A.length) :
    (divOf S m A).getD (t + 1) 0 = lcsStart S m (A[t]'(by omega)) A[t + 1] := by
  cases A with
  | nil => simp at ht
  | cons a A =>
    simp only [List.length_cons] at ht
    simp [divOf, List.getD_eq_getElem?_getD, ht, List.getElem_cons_succ]

-- Two rows of a colexicographically sorted list agree on `[i, m)` exactly when every divergence
-- value between them is at most `i`.
theorem agreeOn_getElem_iff {m i : ℕ} (hm : m ≤ n) {A : List (Fin k)}
    (hA : A.Pairwise (fun u v => colexKey S m u < colexKey S m v)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h₂ : r₂ < A.length) :
    AgreeOn S (A[r₁]'(by omega)) A[r₂] i m ↔
      ∀ t, r₁ < t → t ≤ r₂ → (divOf S m A).getD t 0 ≤ i := by
  have hle : ∀ a b (ha : a < A.length) (hb : b < A.length), a ≤ b →
      colexKey S m A[a] ≤ colexKey S m A[b] := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with h | h
    · subst h; exact le_rfl
    · exact (List.pairwise_iff_getElem.1 hA a b ha hb h).le
  constructor
  · intro h t h1 h2
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [getD_divOf_succ (by omega), lcsStart_le_iff]
    have ha := agreeOn_of_between hm (hle r₁ t (by omega) (by omega) (by omega))
      (hle t r₂ (by omega) h₂ (by omega)) h
    have hb := agreeOn_of_between hm (hle r₁ (t + 1) (by omega) (by omega) (by omega))
      (hle (t + 1) r₂ (by omega) h₂ (by omega)) h
    exact ha.symm.trans hb
  · intro h
    induction r₂, hr using Nat.le_induction with
    | base => exact agreeOn_refl _ _ _
    | succ r hr ih =>
      have h' := h (r + 1) (by omega) le_rfl
      rw [getD_divOf_succ h₂, lcsStart_le_iff] at h'
      exact (ih (by omega) (fun t h1 h2 => h t h1 (by omega))).trans h'

/-! ### Lemmas 1 and 2 and the number of blocks -/

theorem isPerfect_iff {K : Finset (Fin k)} {i j : ℕ} :
    IsPerfect S K i j ↔ ∀ s ∈ K, ∀ t ∈ K, AgreeOn S s t i (j + 1) := by
  simp only [IsPerfect, AgreeOn, Nat.lt_succ_iff]

theorem mem_blockRows {A : List (Fin k)} {x y : ℕ} {u : Fin k} :
    u ∈ blockRows A x y ↔ ∃ r, ∃ h : r < A.length, x ≤ r ∧ r ≤ y ∧ A[r] = u := by
  simp only [blockRows, List.mem_toFinset, List.mem_iff_getElem, List.length_take,
    List.length_drop, List.getElem_take, List.getElem_drop]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨x + s, by omega, by omega, by omega, rfl⟩
  · rintro ⟨r, hr, h1, h2, rfl⟩
    exact ⟨r - x, by omega, by congr 1; omega⟩

theorem card_blockRows {A : List (Fin k)} (hA : A.Nodup) {x y : ℕ} (hxy : x ≤ y)
    (hy : y < A.length) : (blockRows A x y).card = y + 1 - x := by
  rw [blockRows, List.toFinset_card_of_nodup ((hA.sublist (List.drop_sublist _ _)).sublist
    (List.take_sublist _ _))]
  simp only [List.length_take, List.length_drop]
  omega

theorem pbwtRank_lt (m : ℕ) (u : Fin k) : pbwtRank S m u < (pbwtOrder S m).length :=
  List.idxOf_lt_length_of_mem (mem_pbwtOrder S m u)

theorem getElem_pbwtRank (m : ℕ) (u : Fin k) :
    (pbwtOrder S m)[pbwtRank S m u]'(pbwtRank_lt m u) = u :=
  List.getElem_idxOf (pbwtRank_lt m u)

theorem pbwtRank_getElem (m r : ℕ) (h : r < (pbwtOrder S m).length) :
    pbwtRank S m (pbwtOrder S m)[r] = r :=
  (nodup_pbwtOrder S m).idxOf_getElem r h

theorem pbwtRank_injective (m : ℕ) : Function.Injective (pbwtRank S m) := by
  intro u v h
  rw [← getElem_pbwtRank (S := S) m u, ← getElem_pbwtRank (S := S) m v]
  simp only [h]

theorem mem_blockRows_pbwtOrder {m x y : ℕ} {u : Fin k} :
    u ∈ blockRows (pbwtOrder S m) x y ↔ x ≤ pbwtRank S m u ∧ pbwtRank S m u ≤ y := by
  rw [mem_blockRows]
  constructor
  · rintro ⟨r, hr, h1, h2, rfl⟩
    rw [pbwtRank_getElem]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, pbwtRank_lt m u, h1, h2, getElem_pbwtRank m u⟩

theorem colexKey_le_of_pbwtRank_le {m : ℕ} {u v : Fin k} (h : pbwtRank S m u ≤ pbwtRank S m v) :
    colexKey S m u ≤ colexKey S m v := by
  rcases eq_or_lt_of_le h with h | h
  · rw [pbwtRank_injective m h]
  · have := List.pairwise_iff_getElem.1 (pairwise_pbwtOrder S m) _ _ (pbwtRank_lt m u)
      (pbwtRank_lt m v) h
    simp only [getElem_pbwtRank] at this
    exact this.le

theorem agreeOn_iff_divergence {m i : ℕ} (hm : m ≤ n) {u v : Fin k}
    (huv : pbwtRank S m u ≤ pbwtRank S m v) :
    AgreeOn S u v i m ↔
      ∀ t, pbwtRank S m u < t → t ≤ pbwtRank S m v → (divergence S m).getD t 0 ≤ i := by
  have := agreeOn_getElem_iff (i := i) hm (pairwise_pbwtOrder S m) huv (pbwtRank_lt m v)
  simp only [getElem_pbwtRank] at this
  exact this

theorem divergence_succ {m t : ℕ} (ht : t + 1 < k) :
    (divergence S m).getD (t + 1) 0 =
      lcsStart S m ((pbwtOrder S m)[t]'(by rw [length_pbwtOrder]; omega))
        ((pbwtOrder S m)[t + 1]'(by rw [length_pbwtOrder]; omega)) :=
  getD_divOf_succ _

theorem isPerfect_blockRows_iff {i j x y : ℕ} (hj : j < n) (hy : y < k) :
    IsPerfect S (blockRows (pbwtOrder S (j + 1)) x y) i j ↔
      ∀ r, x < r → r ≤ y → (divergence S (j + 1)).getD r 0 ≤ i := by
  have hlen := length_pbwtOrder S (j + 1)
  rw [isPerfect_iff]
  constructor
  · intro h r h1 h2
    have hx : x < (pbwtOrder S (j + 1)).length := by omega
    have hy' : y < (pbwtOrder S (j + 1)).length := by omega
    have hu := mem_blockRows_pbwtOrder.2 (show x ≤ pbwtRank S (j + 1) (pbwtOrder S (j + 1))[x] ∧
      pbwtRank S (j + 1) (pbwtOrder S (j + 1))[x] ≤ y by rw [pbwtRank_getElem]; omega)
    have hv := mem_blockRows_pbwtOrder.2 (show x ≤ pbwtRank S (j + 1) (pbwtOrder S (j + 1))[y] ∧
      pbwtRank S (j + 1) (pbwtOrder S (j + 1))[y] ≤ y by rw [pbwtRank_getElem]; omega)
    have := (agreeOn_iff_divergence (by omega)
      (show pbwtRank S (j + 1) (pbwtOrder S (j + 1))[x] ≤
        pbwtRank S (j + 1) (pbwtOrder S (j + 1))[y] by
          rw [pbwtRank_getElem, pbwtRank_getElem]; omega)).1 (h _ hu _ hv)
    rw [pbwtRank_getElem, pbwtRank_getElem] at this
    exact this r h1 h2
  · intro h s hs t ht
    rw [mem_blockRows_pbwtOrder] at hs ht
    rcases le_total (pbwtRank S (j + 1) s) (pbwtRank S (j + 1) t) with hst | hst
    · exact (agreeOn_iff_divergence (by omega) hst).2 (fun r h1 h2 => h r (by omega) (by omega))
    · exact ((agreeOn_iff_divergence (by omega) hst).2
        (fun r h1 h2 => h r (by omega) (by omega))).symm

theorem left_blockRows_iff {i j x y : ℕ} (hij : i ≤ j) (hj : j < n) (hxy : x < y) (hy : y < k)
    (hD : ∀ r, x < r → r ≤ y → (divergence S (j + 1)).getD r 0 ≤ i) :
    (i = 0 ∨ ∃ q : Fin n, (q : ℕ) + 1 = i ∧ ∃ s ∈ blockRows (pbwtOrder S (j + 1)) x y,
        ∃ t ∈ blockRows (pbwtOrder S (j + 1)) x y, S s q ≠ S t q) ↔
      ∃ r, x < r ∧ r ≤ y ∧ (divergence S (j + 1)).getD r 0 = i := by
  have hlen := length_pbwtOrder S (j + 1)
  constructor
  · rintro (rfl | ⟨q, hq, s, hs, t, ht, hst⟩)
    · exact ⟨x + 1, by omega, by omega, Nat.le_zero.1 (hD _ (by omega) (by omega))⟩
    · rw [mem_blockRows_pbwtOrder] at hs ht
      have key : ∀ s t : Fin k, x ≤ pbwtRank S (j + 1) s → pbwtRank S (j + 1) t ≤ y →
          pbwtRank S (j + 1) s ≤ pbwtRank S (j + 1) t → S s q ≠ S t q →
          ∃ r, x < r ∧ r ≤ y ∧ (divergence S (j + 1)).getD r 0 = i := by
        intro s t h1 h2 h3 hne
        by_contra hcon
        push Not at hcon
        have hag : AgreeOn S s t (i - 1) (j + 1) :=
          (agreeOn_iff_divergence (by omega) h3).2 (fun r hr1 hr2 => by
            have := hD r (by omega) (by omega)
            have := hcon r (by omega) (by omega)
            omega)
        exact hne (hag q (by omega) (by omega))
      rcases le_total (pbwtRank S (j + 1) s) (pbwtRank S (j + 1) t) with h3 | h3
      · exact key s t hs.1 ht.2 h3 hst
      · exact key t s ht.1 hs.2 h3 (Ne.symm hst)
  · rintro ⟨r, h1, h2, hr⟩
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact Or.inl hi
    · right
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [divergence_succ (by omega)] at hr
      have hag := (lcsStart_le_iff (S := S)).1 hr.le
      have hnag : ¬ AgreeOn S ((pbwtOrder S (j + 1))[t]'(by omega))
          ((pbwtOrder S (j + 1))[t + 1]'(by omega)) (i - 1) (j + 1) := fun h => by
        have := (lcsStart_le_iff (S := S)).2 h
        omega
      refine ⟨⟨i - 1, by omega⟩, by simp only; omega, (pbwtOrder S (j + 1))[t]'(by omega), ?_,
        (pbwtOrder S (j + 1))[t + 1]'(by omega), ?_, ?_⟩
      · rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
      · rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
      · intro heq
        apply hnag
        intro q hq1 hq2
        by_cases hq : i ≤ (q : ℕ)
        · exact hag q hq hq2
        · have : q = ⟨i - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]
          exact heq

theorem row_blockRows_iff {i j x y : ℕ} (hj : j < n) (hxy : x < y) (hy : y < k)
    (hD : ∀ r, x < r → r ≤ y → (divergence S (j + 1)).getD r 0 ≤ i) :
    (¬ ∃ K' : Finset (Fin k), blockRows (pbwtOrder S (j + 1)) x y ⊂ K' ∧ IsPerfect S K' i j) ↔
      (x = 0 ∨ i < (divergence S (j + 1)).getD x 0) ∧
        (y + 1 = k ∨ i < (divergence S (j + 1)).getD (y + 1) 0) := by
  have hlen := length_pbwtOrder S (j + 1)
  constructor
  · intro h
    constructor
    · by_contra hc
      push Not at hc
      apply h
      refine ⟨blockRows (pbwtOrder S (j + 1)) (x - 1) y, ?_, ?_⟩
      · rw [Finset.ssubset_iff_of_subset (fun u hu => by
          rw [mem_blockRows_pbwtOrder] at hu ⊢; omega)]
        refine ⟨(pbwtOrder S (j + 1))[x - 1]'(by omega), ?_, ?_⟩
        · rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
        · rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
      · rw [isPerfect_blockRows_iff hj hy]
        intro r h1 h2
        rcases eq_or_lt_of_le (show x ≤ r by omega) with h3 | h3
        · subst h3; exact hc.2
        · exact hD r h3 h2
    · by_contra hc
      push Not at hc
      apply h
      refine ⟨blockRows (pbwtOrder S (j + 1)) x (y + 1), ?_, ?_⟩
      · rw [Finset.ssubset_iff_of_subset (fun u hu => by
          rw [mem_blockRows_pbwtOrder] at hu ⊢; omega)]
        refine ⟨(pbwtOrder S (j + 1))[y + 1]'(by omega), ?_, ?_⟩
        · rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
        · rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
      · rw [isPerfect_blockRows_iff hj (by omega)]
        intro r h1 h2
        rcases eq_or_lt_of_le h2 with h3 | h3
        · subst h3; exact hc.2
        · exact hD r h1 (by omega)
  · rintro ⟨hx, hy'⟩ ⟨K', hsub, hperf⟩
    obtain ⟨w, hw, hwK⟩ := Finset.exists_of_ssubset hsub
    rw [mem_blockRows_pbwtOrder] at hwK
    rw [isPerfect_iff] at hperf
    have hwk : pbwtRank S (j + 1) w < k := by have := pbwtRank_lt (S := S) (j + 1) w; omega
    by_cases hlt : pbwtRank S (j + 1) w < x
    · have hxK : (pbwtOrder S (j + 1))[x]'(by omega) ∈ blockRows (pbwtOrder S (j + 1)) x y := by
        rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
      have := (agreeOn_iff_divergence (by omega)
        (show pbwtRank S (j + 1) w ≤ pbwtRank S (j + 1) (pbwtOrder S (j + 1))[x] by
          rw [pbwtRank_getElem]; omega)).1 (hperf w hw _ (hsub.subset hxK))
      rw [pbwtRank_getElem] at this
      have := this x hlt le_rfl
      omega
    · have hyK : (pbwtOrder S (j + 1))[y]'(by omega) ∈ blockRows (pbwtOrder S (j + 1)) x y := by
        rw [mem_blockRows_pbwtOrder, pbwtRank_getElem]; omega
      have := (agreeOn_iff_divergence (by omega)
        (show pbwtRank S (j + 1) (pbwtOrder S (j + 1))[y] ≤ pbwtRank S (j + 1) w by
          rw [pbwtRank_getElem]; omega)).1 (hperf _ (hsub.subset hyK) w hw)
      rw [pbwtRank_getElem] at this
      have := this (y + 1) (by omega) (by omega)
      omega

theorem right_iff {K : Finset (Fin k)} {j : ℕ} :
    (j + 1 = n ∨ ∃ q : Fin n, (q : ℕ) = j + 1 ∧ ∃ s ∈ K, ∃ t ∈ K, S s q ≠ S t q) ↔
      (j + 1 = n ∨ ∃ h : j + 1 < n, 1 < (K.image (fun u => S u ⟨j + 1, h⟩)).card) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨q, hq'⟩, hq, s, hs, t, ht, hst⟩
    simp only at hq
    subst hq
    exact ⟨hq', Finset.one_lt_card.2 ⟨_, mem_image_of_mem _ hs, _, mem_image_of_mem _ ht, hst⟩⟩
  · rintro ⟨h, hc⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
    simp only [mem_image] at ha hb
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact ⟨⟨j + 1, h⟩, rfl, s, hs, t, ht, hab⟩

-- The rows of a range `[x, y]` of ranks form a maximal perfect haplotype block exactly when
-- `(i, j; x, y)` is an available block and the rows are right-maximal.
theorem isMaximalPerfectBlock_blockRows_iff {i j x y : ℕ} (hxy : x < y) (hy : y < k) :
    IsMaximalPerfectBlock S (blockRows (pbwtOrder S (j + 1)) x y) i j ↔
      IsAvailableBlock S i j x y ∧
        (j + 1 = n ∨ ∃ h : j + 1 < n,
          1 < ((blockRows (pbwtOrder S (j + 1)) x y).image (fun u => S u ⟨j + 1, h⟩)).card) := by
  have hlen := length_pbwtOrder S (j + 1)
  constructor
  · intro h
    have hD := (isPerfect_blockRows_iff h.lt hy).1 h.perfect
    have hrow := (row_blockRows_iff h.lt hxy hy hD).1 h.row
    exact ⟨⟨h.le, h.lt, hxy, hy, hD, (left_blockRows_iff h.le h.lt hxy hy hD).1 h.left,
      hrow.1, hrow.2⟩, right_iff.1 h.right⟩
  · rintro ⟨⟨hij, hj, -, -, hD, hl, hx, hy'⟩, hr⟩
    exact
      { two_le_card := by
          rw [card_blockRows (nodup_pbwtOrder S _) hxy.le (by omega)]; omega
        le := hij
        lt := hj
        perfect := (isPerfect_blockRows_iff hj hy).2 hD
        left := (left_blockRows_iff hij hj hxy hy hD).2 hl
        right := right_iff.2 hr
        row := (row_blockRows_iff hj hxy hy hD).2 ⟨hx, hy'⟩ }

-- The rows of a maximal perfect haplotype block are those of a range of ranks.
theorem exists_eq_blockRows {K : Finset (Fin k)} {i j : ℕ} (h : IsMaximalPerfectBlock S K i j) :
    ∃ x y, x < y ∧ y < k ∧ K = blockRows (pbwtOrder S (j + 1)) x y := by
  classical
  have hlen := length_pbwtOrder S (j + 1)
  have hj := h.lt
  obtain ⟨u, hu⟩ : K.Nonempty := Finset.card_pos.1 (by have := h.two_le_card; omega)
  have hperf := isPerfect_iff.1 h.perfect
  have hK : K = univ.filter (fun w => AgreeOn S u w i (j + 1)) := by
    have hsub : K ⊆ univ.filter (fun w => AgreeOn S u w i (j + 1)) := fun w hw => by
      simp [hperf u hu w hw]
    by_contra hne
    exact h.row ⟨_, Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩, isPerfect_iff.2
      (fun s hs t ht => by
        simp only [mem_filter, mem_univ, true_and] at hs ht
        exact hs.symm.trans ht)⟩
  have hI : (K.image (pbwtRank S (j + 1))).Nonempty := ⟨_, mem_image_of_mem _ hu⟩
  obtain ⟨a, ha, hax⟩ := mem_image.1 (min'_mem _ hI)
  obtain ⟨b, hb, hby⟩ := mem_image.1 (max'_mem _ hI)
  have hKeq : K = blockRows (pbwtOrder S (j + 1)) ((K.image (pbwtRank S (j + 1))).min' hI)
      ((K.image (pbwtRank S (j + 1))).max' hI) := by
    ext w
    rw [mem_blockRows_pbwtOrder]
    constructor
    · intro hw
      exact ⟨min'_le _ _ (mem_image_of_mem _ hw), le_max' _ _ (mem_image_of_mem _ hw)⟩
    · rintro ⟨h1, h2⟩
      have haw : AgreeOn S a w i (j + 1) := agreeOn_of_between (by omega)
        (colexKey_le_of_pbwtRank_le (by rw [hax]; exact h1))
        (colexKey_le_of_pbwtRank_le (by rw [hby]; exact h2)) (hperf a ha b hb)
      rw [hK]
      simp only [mem_filter, mem_univ, true_and]
      exact (hperf u hu a ha).trans haw
  refine ⟨_, _, ?_, ?_, hKeq⟩
  · have hc := h.two_le_card
    have hxy : (K.image (pbwtRank S (j + 1))).min' hI ≤ (K.image (pbwtRank S (j + 1))).max' hI :=
      (min'_le _ _ (mem_image_of_mem _ hu)).trans (le_max' _ _ (mem_image_of_mem _ hu))
    rw [hKeq, card_blockRows (nodup_pbwtOrder S _) hxy
      (by have := pbwtRank_lt (S := S) (j + 1) b; omega)] at hc
    omega
  · have := pbwtRank_lt (S := S) (j + 1) b; omega

theorem IsMaximalPerfectBlock.exists_isAvailableBlock {K : Finset (Fin k)} {i j : ℕ}
    (h : IsMaximalPerfectBlock S K i j) :
    ∃ x y, K.image (pbwtRank S (j + 1)) = Icc x y ∧ IsAvailableBlock S i j x y := by
  obtain ⟨x, y, hxy, hy, rfl⟩ := exists_eq_blockRows h
  have hlen := length_pbwtOrder S (j + 1)
  refine ⟨x, y, ?_, ((isMaximalPerfectBlock_blockRows_iff hxy hy).1 h).1⟩
  ext r
  simp only [mem_image, mem_blockRows_pbwtOrder, mem_Icc]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(pbwtOrder S (j + 1))[r]'(by omega), by rw [pbwtRank_getElem]; omega,
      pbwtRank_getElem _ _ _⟩

theorem IsAvailableBlock.isMaximalPerfectBlock_iff {i j x y : ℕ} (h : IsAvailableBlock S i j x y) :
    IsMaximalPerfectBlock S (blockRows (pbwtOrder S (j + 1)) x y) i j ↔
      (j + 1 = n ∨ ∃ h : j + 1 < n,
        1 < ((blockRows (pbwtOrder S (j + 1)) x y).image (fun u => S u ⟨j + 1, h⟩)).card) := by
  rw [isMaximalPerfectBlock_blockRows_iff h.2.2.1 h.2.2.2.1]
  exact and_iff_right h

-- An available block is determined by its site and any rank `t` of its range with
-- `d[t] = i`, so ranks represent the available blocks of a site injectively.
theorem available_unique {i i' j x x' y y' t : ℕ} (h : IsAvailableBlock S i j x y)
    (h' : IsAvailableBlock S i' j x' y')
    (ht : x < t ∧ t ≤ y ∧ (divergence S (j + 1)).getD t 0 = i)
    (ht' : x' < t ∧ t ≤ y' ∧ (divergence S (j + 1)).getD t 0 = i') :
    i = i' ∧ x = x' ∧ y = y' := by
  obtain ⟨-, -, -, hy, hD, -, hx, hy1⟩ := h
  obtain ⟨-, -, -, hy', hD', -, hx', hy1'⟩ := h'
  have hii : i = i' := ht.2.2.symm.trans ht'.2.2
  subst hii
  refine ⟨rfl, ?_, ?_⟩
  · rcases lt_trichotomy x x' with hlt | heq | hlt
    · have := hD x' hlt (by omega); rcases hx' with hx' | hx' <;> omega
    · exact heq
    · have := hD' x hlt (by omega); rcases hx with hx | hx <;> omega
  · rcases lt_trichotomy y y' with hlt | heq | hlt
    · have := hD' (y + 1) (by omega) (by omega); rcases hy1 with hy1 | hy1 <;> omega
    · exact heq
    · have := hD (y' + 1) (by omega) (by omega); rcases hy1' with hy1' | hy1' <;> omega

theorem encard_isAvailableBlock_le (l : ℕ) :
    {b : ℕ × ℕ × ℕ | IsAvailableBlock S b.1 l b.2.1 b.2.2}.encard ≤ k := by
  classical
  have hex : ∀ b : ℕ × ℕ × ℕ, IsAvailableBlock S b.1 l b.2.1 b.2.2 →
      ∃ t, b.2.1 < t ∧ t ≤ b.2.2 ∧ (divergence S (l + 1)).getD t 0 = b.1 :=
    fun b hb => hb.2.2.2.2.2.1
  let f : ℕ × ℕ × ℕ → ℕ := fun b =>
    if hb : IsAvailableBlock S b.1 l b.2.1 b.2.2 then Nat.find (hex b hb) else 0
  have hf : ∀ b, IsAvailableBlock S b.1 l b.2.1 b.2.2 →
      b.2.1 < f b ∧ f b ≤ b.2.2 ∧ (divergence S (l + 1)).getD (f b) 0 = b.1 := by
    intro b hb
    simp only [f, hb, ↓reduceDIte]
    exact Nat.find_spec (hex b hb)
  calc _ ≤ ((Finset.range k : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard_of_injOn (f := f) (fun b hb => by
          have := hf b hb; have := hb.2.2.2.1; simp only [coe_range, Set.mem_Iio]; omega)
          (fun b hb b' hb' heq => by
            have h1 := hf b hb
            have h2 := hf b' hb'
            rw [heq] at h1
            obtain ⟨e1, e2, e3⟩ := available_unique hb hb' h1 h2
            exact Prod.ext e1 (Prod.ext e2 e3))
    _ = k := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

theorem encard_isMaximalPerfectBlock_le :
    {b : Finset (Fin k) × ℕ × ℕ | IsMaximalPerfectBlock S b.1 b.2.1 b.2.2}.encard ≤ k * n := by
  classical
  let T := {p : ℕ × ℕ × ℕ × ℕ | IsAvailableBlock S p.1 p.2.1 p.2.2.1 p.2.2.2}
  have hex : ∀ p : ℕ × ℕ × ℕ × ℕ, IsAvailableBlock S p.1 p.2.1 p.2.2.1 p.2.2.2 →
      ∃ t, p.2.2.1 < t ∧ t ≤ p.2.2.2 ∧ (divergence S (p.2.1 + 1)).getD t 0 = p.1 :=
    fun p hp => hp.2.2.2.2.2.1
  let f : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun p =>
    if hp : IsAvailableBlock S p.1 p.2.1 p.2.2.1 p.2.2.2 then (p.2.1, Nat.find (hex p hp))
    else (0, 0)
  have hf : ∀ p, IsAvailableBlock S p.1 p.2.1 p.2.2.1 p.2.2.2 →
      (f p).1 = p.2.1 ∧ p.2.2.1 < (f p).2 ∧ (f p).2 ≤ p.2.2.2 ∧
        (divergence S (p.2.1 + 1)).getD (f p).2 0 = p.1 := by
    intro p hp
    simp only [f, hp, ↓reduceDIte, true_and]
    exact Nat.find_spec (hex p hp)
  have hT : T.encard ≤ k * n := by
    calc T.encard ≤ ((Finset.range n ×ˢ Finset.range k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).encard :=
          Set.encard_le_encard_of_injOn (f := f) (fun p hp => by
            have := hf p hp; have := hp.2.2.2.1; have := hp.2.1
            simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]; omega)
            (fun p hp p' hp' heq => by
              have hp : IsAvailableBlock S p.1 p.2.1 p.2.2.1 p.2.2.2 := hp
              have hp' : IsAvailableBlock S p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := hp'
              have h1 := hf p hp
              have h2 := hf p' hp'
              have hj : p.2.1 = p'.2.1 := h1.1.symm.trans (heq ▸ h2.1)
              obtain ⟨i, j, x, y⟩ := p
              obtain ⟨i', j', x', y'⟩ := p'
              simp only at hj
              subst hj
              rw [heq] at h1
              obtain ⟨e1, e2, e3⟩ := available_unique hp hp' h1.2 h2.2
              subst e1 e2 e3
              rfl)
      _ = k * n := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_product, Finset.card_range,
          Finset.card_range, mul_comm]
        rfl
  refine le_trans (Set.encard_le_encard (s := _)
    (t := (fun p : ℕ × ℕ × ℕ × ℕ => (blockRows (pbwtOrder S (p.2.1 + 1)) p.2.2.1 p.2.2.2,
      p.1, p.2.1)) '' T) ?_) ((Set.encard_image_le _ _).trans hT)
  rintro ⟨K, i, j⟩ hb
  have hb : IsMaximalPerfectBlock S K i j := hb
  obtain ⟨x, y, hxy, hy, rfl⟩ := exists_eq_blockRows hb
  exact ⟨(i, j, x, y), ((isMaximalPerfectBlock_blockRows_iff hxy hy).1 hb).1, rfl⟩

/-! ### The positional BWT update -/

open Cslib.Algorithms.Lean

theorem lcsStart_eq_max {m : ℕ} (hm : m ≤ n) {u v w : Fin k}
    (huv : colexKey S m u ≤ colexKey S m v) (hvw : colexKey S m v ≤ colexKey S m w) :
    lcsStart S m u w = max (lcsStart S m u v) (lcsStart S m v w) := by
  refine eq_of_forall_ge_iff (fun i => ?_)
  rw [max_le_iff, lcsStart_le_iff, lcsStart_le_iff, lcsStart_le_iff]
  constructor
  · intro h
    have h1 := agreeOn_of_between hm huv hvw h
    exact ⟨h1, h1.symm.trans h⟩
  · rintro ⟨h1, h2⟩
    exact h1.trans h2

theorem divOf_le (m : ℕ) (A : List (Fin k)) : ∀ b ∈ divOf S m A, b ≤ m := by
  cases A with
  | nil => simp [divOf]
  | cons a A =>
    intro b hb
    simp only [divOf, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact le_rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hb
      simp only [List.getElem_zipWith]
      exact lcsStart_le _ _ _

/-- **One pass of the positional BWT update** (`findBlocks`, step 1). For a column `col`, a
symbol `c`, a running value `p` and lists `A` of rows and `D` of their divergence values, read the
pairs `(A[r], D[r])` in order (up to the shorter list), at one unit each; replace `p` by
`max p D[r]`, and when `col A[r] = c` output `A[r]` with the value `p` and restart from `p = 0`.
It returns the rows output and their values. -/
def bucketPass (col : Fin k → Fin σ) (c : Fin σ) : ℕ → List (Fin k) → List ℕ →
    TimeM ℕ (List (Fin k) × List ℕ)
  | p, w :: A, e :: D =>
      TimeM.tick 1 >>= fun _ =>
        if col w = c then
          bucketPass col c 0 A D >>= fun r => pure (w :: r.1, max p e :: r.2)
        else bucketPass col c (max p e) A D
  | _, _, _ => pure ([], [])

theorem bucketPass_fst (col : Fin k → Fin σ) (c : Fin σ) :
    ∀ (p : ℕ) (A : List (Fin k)) (D : List ℕ), A.length ≤ D.length →
      (bucketPass col c p A D).ret.1 = A.filter (fun u => col u = c)
  | p, [], D, _ => by simp [bucketPass]
  | p, w :: A, [], h => by simp at h
  | p, w :: A, e :: D, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    by_cases hw : col w = c
    · simp [bucketPass, hw, bucketPass_fst col c 0 A D h]
    · simp [bucketPass, hw, bucketPass_fst col c _ A D h]

theorem bucketPass_time (col : Fin k → Fin σ) (c : Fin σ) :
    ∀ (p : ℕ) (A : List (Fin k)) (D : List ℕ), A.length ≤ D.length →
      (bucketPass col c p A D).time = A.length
  | p, [], D, _ => by simp [bucketPass]
  | p, w :: A, [], h => by simp at h
  | p, w :: A, e :: D, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    by_cases hw : col w = c
    · simp [bucketPass, hw, bucketPass_time col c 0 A D h, Nat.add_comm]
    · simp [bucketPass, hw, bucketPass_time col c _ A D h, Nat.add_comm]

theorem bucketPass_snd_aux {m : ℕ} (hm : m < n) (c : Fin σ) :
    ∀ (L : List (Fin k)) (prev : Fin k) (u₀ : Option (Fin k)),
      (prev :: L).Pairwise (fun u v => colexKey S m u < colexKey S m v) →
      (∀ u ∈ u₀, colexKey S m u ≤ colexKey S m prev ∧ S u ⟨m, hm⟩ = c) →
      (bucketPass (fun u => S u ⟨m, hm⟩) c (u₀.elim (m + 1) (fun u => lcsStart S m u prev))
          L (List.zipWith (lcsStart S m) (prev :: L) L)).ret.2 =
        u₀.elim (divOf S (m + 1) (L.filter (fun u => S u ⟨m, hm⟩ = c)))
          (fun u => List.zipWith (lcsStart S (m + 1))
              (u :: L.filter (fun u => S u ⟨m, hm⟩ = c)) (L.filter (fun u => S u ⟨m, hm⟩ = c)))
  | [], prev, u₀, _, _ => by cases u₀ <;> simp [bucketPass, divOf]
  | w :: L, prev, u₀, hp, hu => by
    have hpw : colexKey S m prev < colexKey S m w := List.rel_of_pairwise_cons hp (by simp)
    have hL : (w :: L).Pairwise (fun u v => colexKey S m u < colexKey S m v) := hp.of_cons
    -- the running value after reading `w`
    have hmax : max (u₀.elim (m + 1) (fun u => lcsStart S m u prev)) (lcsStart S m prev w) =
        u₀.elim (m + 1) (fun u => lcsStart S m u w) := by
      cases u₀ with
      | none => exact max_eq_left ((lcsStart_le _ _ _).trans (Nat.le_succ m))
      | some u =>
        exact (lcsStart_eq_max hm.le (hu u rfl).1 hpw.le).symm
    by_cases hw : S w ⟨m, hm⟩ = c
    · have ih := bucketPass_snd_aux hm c L w (some w) hL
        (fun u hu' => by cases hu'; exact ⟨le_rfl, hw⟩)
      simp only [Option.elim, lcsStart_self] at ih
      have hf : (w :: L).filter (fun u => decide (S u ⟨m, hm⟩ = c)) =
          w :: L.filter (fun u => decide (S u ⟨m, hm⟩ = c)) := by simp [hw]
      rw [hf]
      simp only [bucketPass, hw, List.zipWith_cons_cons, TimeM.ret_bind, TimeM.ret_pure,
        ite_true]
      rw [ih, hmax]
      cases u₀ with
      | none => simp [divOf]
      | some u =>
        simp only [Option.elim]
        rw [lcsStart_succ_of_eq hm ((hu u rfl).2.trans hw.symm)]
    · have ih := bucketPass_snd_aux hm c L w u₀ hL
        (fun u hu' => ⟨((hu u hu').1.trans hpw.le), (hu u hu').2⟩)
      have hf : (w :: L).filter (fun u => decide (S u ⟨m, hm⟩ = c)) =
          L.filter (fun u => decide (S u ⟨m, hm⟩ = c)) := by simp [hw]
      rw [hf]
      simp only [bucketPass, hw, List.zipWith_cons_cons, TimeM.ret_bind, ite_false]
      rw [hmax, ih]

theorem bucketPass_snd {m : ℕ} (hm : m < n) (c : Fin σ) {A : List (Fin k)}
    (hA : A.Pairwise (fun u v => colexKey S m u < colexKey S m v)) :
    (bucketPass (fun u => S u ⟨m, hm⟩) c (m + 1) A (divOf S m A)).ret.2 =
      divOf S (m + 1) (A.filter (fun u => S u ⟨m, hm⟩ = c)) := by
  cases A with
  | nil => simp [bucketPass, divOf]
  | cons a L =>
    have hmax : max (m + 1) m = m + 1 := max_eq_left (Nat.le_succ m)
    by_cases ha : S a ⟨m, hm⟩ = c
    · have ih := bucketPass_snd_aux hm c L a (some a) hA
        (fun u hu' => by cases hu'; exact ⟨le_rfl, ha⟩)
      simp only [Option.elim, lcsStart_self] at ih
      have hf : (a :: L).filter (fun u => decide (S u ⟨m, hm⟩ = c)) =
          a :: L.filter (fun u => decide (S u ⟨m, hm⟩ = c)) := by simp [ha]
      rw [hf]
      simp only [divOf, bucketPass, ha, TimeM.ret_bind, TimeM.ret_pure, ite_true, hmax]
      rw [ih]
    · have ih := bucketPass_snd_aux hm c L a none hA (fun u hu' => by cases hu')
      have hf : (a :: L).filter (fun u => decide (S u ⟨m, hm⟩ = c)) =
          L.filter (fun u => decide (S u ⟨m, hm⟩ = c)) := by simp [ha]
      rw [hf]
      simp only [divOf, bucketPass, ha, TimeM.ret_bind, ite_false, hmax]
      exact ih

theorem zipWith_append_divOf {m : ℕ} (hm : m < n) (L₂ : List (Fin k)) :
    ∀ (a : Fin k) (L₁ : List (Fin k)),
      (∀ u ∈ a :: L₁, ∀ v ∈ L₂, S u ⟨m, hm⟩ ≠ S v ⟨m, hm⟩) →
      List.zipWith (lcsStart S (m + 1)) (a :: (L₁ ++ L₂)) (L₁ ++ L₂) =
        List.zipWith (lcsStart S (m + 1)) (a :: L₁) L₁ ++ divOf S (m + 1) L₂
  | a, [], h => by
    cases L₂ with
    | nil => simp [divOf]
    | cons b L₂ =>
      simp only [List.nil_append, List.zipWith_cons_cons, divOf, List.zipWith_nil_right,
        List.nil_append]
      rw [lcsStart_succ_of_ne hm (h a (by simp) b (by simp))]
  | a, b :: L₁, h => by
    simp only [List.cons_append, List.zipWith_cons_cons]
    rw [zipWith_append_divOf hm L₂ b L₁ (fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v hv)]

theorem divOf_append {m : ℕ} (hm : m < n) (L₁ L₂ : List (Fin k))
    (h : ∀ u ∈ L₁, ∀ v ∈ L₂, S u ⟨m, hm⟩ ≠ S v ⟨m, hm⟩) :
    divOf S (m + 1) (L₁ ++ L₂) = divOf S (m + 1) L₁ ++ divOf S (m + 1) L₂ := by
  cases L₁ with
  | nil => simp [divOf]
  | cons a L₁ =>
    simp only [List.cons_append, divOf]
    rw [zipWith_append_divOf hm L₂ a L₁ h]
    rfl

/-- **Positional BWT update** (Durbin's algorithm; `findBlocks`, step 1). The concatenation of
the outputs of `bucketPass col c (m + 1) A D` over the symbols `c` of `cs`, in order. For the
symbols `List.finRange σ`, the column `col` of site `m < n`, `A = pbwtOrder S m` and
`D = divergence S m` it returns `pbwtOrder S (m + 1)` and `divergence S (m + 1)`
(`pbwtStep_correct`), in `σ k` units (`pbwtStep_time`). -/
def pbwtStep (col : Fin k → Fin σ) (m : ℕ) (A : List (Fin k)) (D : List ℕ) :
    List (Fin σ) → TimeM ℕ (List (Fin k) × List ℕ)
  | [] => pure ([], [])
  | c :: cs =>
      bucketPass col c (m + 1) A D >>= fun r =>
        pbwtStep col m A D cs >>= fun r' => pure (r.1 ++ r'.1, r.2 ++ r'.2)

theorem pbwtStep_time (col : Fin k → Fin σ) (m : ℕ) (A : List (Fin k)) (D : List ℕ)
    (h : A.length ≤ D.length) : ∀ cs : List (Fin σ),
      (pbwtStep col m A D cs).time = cs.length * A.length
  | [] => by simp [pbwtStep]
  | c :: cs => by
    simp [pbwtStep, bucketPass_time col c _ A D h, pbwtStep_time col m A D h cs, Nat.succ_mul,
      Nat.add_comm]

theorem pbwtStep_ret {m : ℕ} (hm : m < n) {A : List (Fin k)}
    (hA : A.Pairwise (fun u v => colexKey S m u < colexKey S m v)) :
    ∀ cs : List (Fin σ), cs.Nodup →
      (pbwtStep (fun u => S u ⟨m, hm⟩) m A (divOf S m A) cs).ret =
        (cs.flatMap (fun c => A.filter (fun u => S u ⟨m, hm⟩ = c)),
          divOf S (m + 1) (cs.flatMap (fun c => A.filter (fun u => S u ⟨m, hm⟩ = c))))
  | [], _ => by simp [pbwtStep, divOf]
  | c :: cs, hcs => by
    have hlen : A.length ≤ (divOf S m A).length := by rw [length_divOf]
    have ih := pbwtStep_ret hm hA cs (List.nodup_cons.1 hcs).2
    simp only [pbwtStep, TimeM.ret_bind, TimeM.ret_pure, ih, bucketPass_fst _ c _ A _ hlen,
      bucketPass_snd hm c hA, List.flatMap_cons]
    rw [divOf_append hm]
    intro u hu v hv
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_flatMap] at hu hv
    obtain ⟨c', hc', hv⟩ := hv
    rw [hu.2, hv.2]
    rintro rfl
    exact (List.nodup_cons.1 hcs).1 hc'

-- One step of `pbwtStep` turns the positional BWT and divergence array of the prefixes of
-- length `m` into those of length `m + 1`.
theorem pbwtStep_correct {m : ℕ} (hm : m < n) :
    (pbwtStep (fun u => S u ⟨m, hm⟩) m (pbwtOrder S m) (divergence S m) (List.finRange σ)).ret =
      (pbwtOrder S (m + 1), divergence S (m + 1)) := by
  rw [divergence, pbwtStep_ret hm (pairwise_pbwtOrder S m) _ (List.nodup_finRange σ),
    divergence, pbwtOrder_succ S hm]

theorem pbwtOrder_zero : pbwtOrder S 0 = List.finRange k := by
  refine (perm_pbwtOrder S 0).eq_of_pairwise
    (le := fun u v => colexKey S 0 u < colexKey S 0 v)
    (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) (pairwise_pbwtOrder S _) ?_
  refine (List.pairwise_lt_finRange k).imp ?_
  intro u v huv
  simp only [colexKey, List.take_zero, List.reverse_nil, Prod.Lex.toLex_lt_toLex, lt_self_iff_false,
    true_and, false_or]
  exact huv

theorem divergence_zero : divergence S 0 = List.replicate k 0 := by
  rw [List.eq_replicate_iff]
  refine ⟨by rw [divergence, length_divOf, length_pbwtOrder], fun b hb => ?_⟩
  exact Nat.le_zero.1 (divOf_le 0 _ b hb)

/-! ### Enumerating the available blocks of one column with a stack -/

/-- **Popping the stack at a rank** (`findBlocks`, step 3). For divergence values `Dv`, a
right-maximality test `ok` and a rank `t`: while the top `(u, p)` of the stack has
`Dv u < Dv t`, pop it, at one unit, and report the range `(Dv u, p, t - 1)` when `Dv u < Dv p`
and `ok p (t - 1)`. It returns the remaining stack and the reports. -/
def popLoop (Dv : ℕ → ℕ) (ok : ℕ → ℕ → Bool) (t : ℕ) :
    List (ℕ × ℕ) → TimeM ℕ (List (ℕ × ℕ) × List (ℕ × ℕ × ℕ))
  | [] => pure ([], [])
  | e :: st =>
      if Dv e.1 < Dv t then
        TimeM.tick 1 >>= fun _ => popLoop Dv ok t st >>= fun r =>
          pure (r.1, if Dv e.1 < Dv e.2 ∧ ok e.2 (t - 1) = true then (Dv e.1, e.2, t - 1) :: r.2
            else r.2)
      else pure (e :: st, [])

/-- **Stack scan of a divergence array** (`findBlocks`, step 3). For each rank `t` of `ts` in
turn, at one unit: pop the stack with `popLoop Dv ok t`, then push `(t, p)` with `p` the rank on
top of the remaining stack (`0` if it is empty). It returns all the reports. -/
def stackScan (Dv : ℕ → ℕ) (ok : ℕ → ℕ → Bool) :
    List ℕ → List (ℕ × ℕ) → TimeM ℕ (List (ℕ × ℕ × ℕ))
  | [], _ => pure []
  | t :: ts, st =>
      TimeM.tick 1 >>= fun _ => popLoop Dv ok t st >>= fun r =>
        stackScan Dv ok ts ((t, (r.1.head?.map Prod.fst).getD 0) :: r.1) >>= fun out =>
          pure (r.2 ++ out)

section Stack

variable (Dv : ℕ → ℕ) (ok : ℕ → ℕ → Bool)

theorem popLoop_fst (t : ℕ) : ∀ st : List (ℕ × ℕ),
    (popLoop Dv ok t st).ret.1 = st.dropWhile (fun e => Dv e.1 < Dv t)
  | [] => by simp [popLoop]
  | e :: st => by
    by_cases h : Dv e.1 < Dv t
    · simp [popLoop, h, popLoop_fst t st]
    · simp [popLoop, h]

theorem popLoop_snd (t : ℕ) : ∀ st : List (ℕ × ℕ),
    (popLoop Dv ok t st).ret.2 = (st.takeWhile (fun e => Dv e.1 < Dv t)).filterMap
      (fun e => if Dv e.1 < Dv e.2 ∧ ok e.2 (t - 1) = true then some (Dv e.1, e.2, t - 1)
        else none)
  | [] => by simp [popLoop]
  | e :: st => by
    by_cases h : Dv e.1 < Dv t
    · by_cases h' : Dv e.1 < Dv e.2 ∧ ok e.2 (t - 1) = true
      · simp [popLoop, h, h', popLoop_snd t st]
      · simp only [popLoop, h, ite_true, TimeM.ret_bind, TimeM.ret_pure, h', ite_false,
          popLoop_snd t st, decide_true, List.takeWhile_cons_of_pos, List.filterMap_cons]
    · simp [popLoop, h]

theorem popLoop_time (t : ℕ) : ∀ st : List (ℕ × ℕ),
    (popLoop Dv ok t st).time + (popLoop Dv ok t st).ret.1.length = st.length
  | [] => by simp [popLoop]
  | e :: st => by
    by_cases h : Dv e.1 < Dv t
    · have := popLoop_time t st
      simp only [popLoop, h, ite_true, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      omega
    · simp [popLoop, h]

theorem stackScan_time : ∀ (ts : List ℕ) (st : List (ℕ × ℕ)),
    (stackScan Dv ok ts st).time ≤ 2 * ts.length + st.length
  | [], st => by simp [stackScan]
  | t :: ts, st => by
    have h1 := popLoop_time Dv ok t st
    have h2 := stackScan_time ts ((t, ((popLoop Dv ok t st).ret.1.head?.map Prod.fst).getD 0) ::
      (popLoop Dv ok t st).ret.1)
    simp only [List.length_cons] at h2
    simp only [stackScan, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega

private def IsSuffixMax (t u : ℕ) : Prop := u < t ∧ ∀ w, u < w → w < t → Dv w ≤ Dv u

private def StackGood (e : ℕ × ℕ) : Prop :=
  e.2 < e.1 ∧ Dv e.1 ≤ Dv e.2 ∧ ∀ w, e.2 < w → w < e.1 → Dv w < Dv e.1

private def StackInv (t : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  st.Pairwise (fun a b => b.1 < a.1) ∧ (∀ u, u ∈ st.map Prod.fst ↔ IsSuffixMax Dv t u) ∧
    ∀ e ∈ st, e.1 ≠ 0 → StackGood Dv e

private def AvailFor (L i x y : ℕ) : Prop :=
  x < y ∧ y < L ∧ (∀ r, x < r → r ≤ y → Dv r ≤ i) ∧ (∃ r, x < r ∧ r ≤ y ∧ Dv r = i) ∧
    (x = 0 ∨ i < Dv x) ∧ (y + 1 = L ∨ i < Dv (y + 1))

private theorem takeWhile_eq_filter {α : Type*} (p : α → Bool) : ∀ l : List α,
    l.Pairwise (fun a b => p b = true → p a = true) → l.takeWhile p = l.filter p
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha, List.filter_cons_of_pos ha, takeWhile_eq_filter p l h.2]
    · rw [List.takeWhile_cons_of_neg ha, List.filter_cons_of_neg ha, eq_comm,
        List.filter_eq_nil_iff]
      exact fun b hb hpb => ha (h.1 b hb hpb)

private theorem dropWhile_eq_filter {α : Type*} (p : α → Bool) : ∀ l : List α,
    l.Pairwise (fun a b => p b = true → p a = true) → l.dropWhile p = l.filter (fun a => !p a)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a = true
    · rw [List.dropWhile_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha]),
        dropWhile_eq_filter p l h.2]
    · rw [List.dropWhile_cons_of_neg ha, List.filter_cons_of_pos (by simpa using ha),
        List.filter_eq_self.2]
      exact fun b hb => by simpa using fun hpb => ha (h.1 b hb hpb)

private theorem exists_isSuffixMax_ge {t w : ℕ} (hw : w < t) :
    ∃ w', w ≤ w' ∧ IsSuffixMax Dv t w' ∧ Dv w ≤ Dv w' := by
  classical
  have hne : (Finset.Ico w t).Nonempty := ⟨w, by simp [hw]⟩
  obtain ⟨r, hr, hrM⟩ := Finset.exists_mem_eq_sup' hne Dv
  have hne' : ((Finset.Ico w t).filter (fun r => Dv r = (Finset.Ico w t).sup' hne Dv)).Nonempty :=
    ⟨r, by simp only [Finset.mem_filter]; exact ⟨hr, hrM.symm⟩⟩
  have hw' := Finset.max'_mem _ hne'
  simp only [Finset.mem_filter, Finset.mem_Ico] at hw'
  refine ⟨_, hw'.1.1, ⟨hw'.1.2, fun r h1 h2 => ?_⟩, ?_⟩
  · rw [hw'.2]; exact Finset.le_sup' Dv (by simp only [Finset.mem_Ico]; omega)
  · rw [hw'.2]; exact Finset.le_sup' Dv (by simp only [Finset.mem_Ico]; omega)

-- One step of the stack scan at a rank `t` reports exactly the right-maximal available blocks
-- ending at rank `t - 1`, each once, and keeps the stack invariant.
private theorem popLoop_spec {L t : ℕ} (hD0 : ∀ r ≤ L, Dv r ≤ Dv 0) (hDL : Dv 0 ≤ Dv L)
    (ht1 : 1 ≤ t) (htL : t ≤ L) {st : List (ℕ × ℕ)} (hst : StackInv Dv t st) :
    ((popLoop Dv ok t st).ret.2).Nodup ∧
      (∀ b, b ∈ (popLoop Dv ok t st).ret.2 ↔ b.2.2 + 1 = t ∧ AvailFor Dv L b.1 b.2.1 b.2.2 ∧
        b.1 < Dv 0 ∧ ok b.2.1 b.2.2 = true) ∧
      (t < L → StackInv Dv (t + 1)
        ((t, (((popLoop Dv ok t st).ret.1).head?.map Prod.fst).getD 0) ::
          (popLoop Dv ok t st).ret.1)) := by
  obtain ⟨hpw, hmem, hgood⟩ := hst
  have hmem' : ∀ e ∈ st, IsSuffixMax Dv t e.1 := fun e he => (hmem e.1).1 (List.mem_map_of_mem he)
  have hP : st.Pairwise (fun a b => decide (Dv b.1 < Dv t) = true →
      decide (Dv a.1 < Dv t) = true) := by
    refine hpw.imp_of_mem ?_
    intro a b ha hb hab h
    simp only [decide_eq_true_eq] at h ⊢
    exact lt_of_le_of_lt ((hmem' b hb).2 a.1 hab (hmem' a ha).1) h
  rw [popLoop_snd, popLoop_fst, takeWhile_eq_filter _ _ hP, dropWhile_eq_filter _ _ hP]
  have hnz : ∀ e ∈ st, Dv e.1 < Dv t → e.1 ≠ 0 := fun e _ h h0 => by
    rw [h0] at h; have := hD0 t htL; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_filterMap]
    refine (hpw.filter _).imp_of_mem ?_
    intro a b ha hb hab x hx y hy hxy
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    split_ifs at hx hy with h1 h2
    simp only [Option.some.injEq] at hx hy
    subst hx hy
    simp only [Prod.mk.injEq] at hxy
    have ga := hgood a ha.1 (hnz a ha.1 ha.2)
    have := ga.2.2 b.1 (by rw [hxy.2.1]; exact (hgood b hb.1 (hnz b hb.1 hb.2)).1) hab
    omega
  · intro b
    constructor
    · intro hb
      rw [List.mem_filterMap] at hb
      obtain ⟨⟨u, p⟩, he, hrep⟩ := hb
      rw [List.mem_filter, decide_eq_true_eq] at he
      simp only at he hrep
      split_ifs at hrep with hc
      simp only [Option.some.injEq] at hrep
      subst hrep
      have hu0 := hnz _ he.1 he.2
      obtain ⟨hpu, -, hbetween⟩ := hgood _ he.1 hu0
      obtain ⟨hut, hsm⟩ := hmem' _ he.1
      simp only at hpu hbetween hut hsm hu0 ⊢
      refine ⟨by omega, ⟨by omega, by omega, fun r h1 h2 => ?_, ⟨u, hpu, by omega, rfl⟩,
        Or.inr hc.1, Or.inr ?_⟩, lt_of_lt_of_le hc.1 (hD0 p (by omega)), hc.2⟩
      · rcases lt_trichotomy r u with h | h | h
        · exact (hbetween r h1 h).le
        · rw [h]
        · exact hsm r h (by omega)
      · rw [show t - 1 + 1 = t by omega]; exact he.2
    · obtain ⟨i, x, y⟩ := b
      rintro ⟨hy, ⟨hxy, hyL, hle, hex, hx, hy1⟩, hi0, hok⟩
      simp only at hy hxy hyL hle hex hx hy1 hi0 hok
      classical
      have hu : x < Nat.find hex ∧ Nat.find hex ≤ y ∧ Dv (Nat.find hex) = i := Nat.find_spec hex
      have hmin : ∀ r, x < r → r < Nat.find hex → Dv r < i := fun r h1 h2 => by
        have h3 := hle r h1 (by omega)
        have hne : ¬ (x < r ∧ r ≤ y ∧ Dv r = i) := Nat.find_min hex h2
        have : Dv r ≠ i := fun h => hne ⟨h1, by omega, h⟩
        omega
      have hsm : IsSuffixMax Dv t (Nat.find hex) :=
        ⟨by omega, fun w h1 h2 => by rw [hu.2.2]; exact hle w (by omega) (by omega)⟩
      obtain ⟨⟨u, p⟩, he, heu⟩ := List.mem_map.1 ((hmem _).2 hsm)
      simp only at heu
      rw [← heu] at hu hmin
      have hu0 : u ≠ 0 := by omega
      obtain ⟨hpu, hDup, hbetween⟩ := hgood _ he hu0
      simp only at hpu hDup hbetween
      have hDx : i < Dv x := by
        rcases hx with hx | hx
        · rw [hx]; exact hi0
        · exact hx
      have hpx : p = x := by
        rcases lt_trichotomy p x with h | h | h
        · have := hbetween x h (by omega); omega
        · exact h
        · have := hmin p h hpu; omega
      subst hpx
      have hut : Dv u < Dv t := by
        rcases hy1 with h | h
        · have : t = L := by omega
          rw [this]; omega
        · rw [show y + 1 = t by omega] at h; omega
      rw [List.mem_filterMap]
      refine ⟨(u, p), List.mem_filter.2 ⟨he, by simpa using hut⟩, ?_⟩
      have hty : t - 1 = y := by omega
      simp only [hty, hu.2.2, hok, hDx, and_self, ↓reduceIte]
  · intro htL'
    have h0 : ∃ e ∈ st.filter (fun e => !decide (Dv e.1 < Dv t)), e.1 = 0 := by
      have h0sm : IsSuffixMax Dv t 0 := ⟨by omega, fun w _ h2 => hD0 w (by omega)⟩
      obtain ⟨e, he, he0⟩ := List.mem_map.1 ((hmem 0).2 h0sm)
      refine ⟨e, List.mem_filter.2 ⟨he, ?_⟩, he0⟩
      have := hD0 t htL
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt]
      rw [he0]; exact this
    obtain ⟨e0, rest, hst'⟩ : ∃ e0 rest,
        st.filter (fun e => !decide (Dv e.1 < Dv t)) = e0 :: rest := by
      obtain ⟨e, he, -⟩ := h0
      cases hl : st.filter (fun e => !decide (Dv e.1 < Dv t)) with
      | nil => rw [hl] at he; simp at he
      | cons e0 rest => exact ⟨e0, rest, rfl⟩
    have hpw' : (st.filter (fun e => !decide (Dv e.1 < Dv t))).Pairwise (fun a b => b.1 < a.1) :=
      hpw.filter _
    have hmemf : ∀ e, e ∈ st.filter (fun e => !decide (Dv e.1 < Dv t)) ↔
        e ∈ st ∧ Dv t ≤ Dv e.1 := by
      intro e
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_lt]
    rw [hst'] at hpw' hmemf ⊢
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    have he0 := (hmemf e0).1 (List.mem_cons_self)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun e he => (hmem' e ((hmemf e).1 he).1).1, hpw'⟩
    · intro u
      rw [List.map_cons, List.mem_cons]
      constructor
      · rintro (rfl | hu)
        · exact ⟨by omega, fun w h1 h2 => absurd h2 (by omega)⟩
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
          obtain ⟨he1, he2⟩ := (hmemf e).1 he
          obtain ⟨hlt, hsm⟩ := hmem' e he1
          refine ⟨by omega, fun w h1 h2 => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
          · exact hsm w h1 h2
          · rw [h2]; exact he2
      · rintro ⟨hlt, hsm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | hlt
        · right
          obtain ⟨e, he, rfl⟩ :=
            List.mem_map.1 ((hmem u).2 ⟨hlt, fun w h1 h2 => hsm w h1 (by omega)⟩)
          exact List.mem_map_of_mem ((hmemf e).2 ⟨he, hsm t hlt (by omega)⟩)
        · left; exact hlt
    · intro e he hne
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(hmem' e0 he0.1).1, he0.2, fun w h1 h2 => ?_⟩
        change Dv w < Dv t
        obtain ⟨w', hww', hsm', hDw⟩ := exists_isSuffixMax_ge Dv h2
        by_contra hcon
        have hw't : Dv t ≤ Dv w' := by omega
        obtain ⟨e', he', he'w⟩ := List.mem_map.1 ((hmem w').2 hsm')
        have hmem'' := (hmemf e').2 ⟨he', by rw [he'w]; exact hw't⟩
        rcases List.mem_cons.1 hmem'' with h | h
        · rw [h] at he'w; simp only at he'w h1; omega
        · have := List.rel_of_pairwise_cons hpw' h
          simp only at this h1
          omega
      · exact hgood e ((hmemf e).1 he).1 hne

private theorem stackScan_spec {L : ℕ} (hD0 : ∀ r ≤ L, Dv r ≤ Dv 0) (hDL : Dv 0 ≤ Dv L) :
    ∀ (d t : ℕ) (st : List (ℕ × ℕ)), t + d = L + 1 → 1 ≤ t → StackInv Dv t st →
      ((stackScan Dv ok (List.range' t d) st).ret).Nodup ∧
        ∀ b, b ∈ (stackScan Dv ok (List.range' t d) st).ret ↔
          t ≤ b.2.2 + 1 ∧ AvailFor Dv L b.1 b.2.1 b.2.2 ∧ b.1 < Dv 0 ∧ ok b.2.1 b.2.2 = true
  | 0, t, st, h, _, _ => by
    simp only [List.range'_zero, stackScan, TimeM.ret_pure, List.nodup_nil, List.not_mem_nil,
      false_iff, true_and]
    rintro b ⟨h1, ⟨_, h2, _⟩, _⟩
    omega
  | d + 1, t, st, h, ht1, hst => by
    obtain ⟨hnd, hmem, hinv⟩ := popLoop_spec Dv ok hD0 hDL ht1 (by omega) hst
    rw [List.range'_succ]
    simp only [stackScan, TimeM.ret_bind, TimeM.ret_pure]
    by_cases htL : t < L
    · obtain ⟨hnd', hmem'⟩ := stackScan_spec hD0 hDL d (t + 1) _ (by omega) (by omega) (hinv htL)
      refine ⟨List.nodup_append.2 ⟨hnd, hnd', ?_⟩, ?_⟩
      · intro a ha b hb hab
        have h1 := ((hmem a).1 ha).1
        have h2 := ((hmem' b).1 hb).1
        rw [hab] at h1
        omega
      · intro b
        rw [List.mem_append, hmem, hmem']
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with h1 | h1
          · exact Or.inl ⟨h1.symm, h2⟩
          · exact Or.inr ⟨h1, h2⟩
    · have hd : d = 0 := by omega
      subst hd
      simp only [List.range'_zero, stackScan, TimeM.ret_pure, List.append_nil]
      refine ⟨hnd, fun b => ?_⟩
      rw [hmem]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by have := h2.1.2.1; omega, h2⟩

private theorem stackScan_initial {L : ℕ} (hD0 : ∀ r ≤ L, Dv r ≤ Dv 0) (hDL : Dv 0 ≤ Dv L) :
    ((stackScan Dv ok (List.range' 1 L) [(0, 0)]).ret).Nodup ∧
      ∀ b, b ∈ (stackScan Dv ok (List.range' 1 L) [(0, 0)]).ret ↔
        AvailFor Dv L b.1 b.2.1 b.2.2 ∧ b.1 < Dv 0 ∧ ok b.2.1 b.2.2 = true := by
  have hinv : StackInv Dv 1 [(0, 0)] := by
    refine ⟨List.pairwise_singleton _ _, fun u => ?_, fun e he hne => ?_⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton, IsSuffixMax]
      constructor
      · rintro rfl; exact ⟨by omega, fun w h1 h2 => absurd h2 (by omega)⟩
      · rintro ⟨h, -⟩; omega
    · simp only [List.mem_singleton] at he
      subst he
      exact absurd rfl hne
  obtain ⟨hnd, hmem⟩ := stackScan_spec Dv ok hD0 hDL L 1 _ (by omega) le_rfl hinv
  exact ⟨hnd, fun b => by rw [hmem]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩⟩

end Stack

/-! ### Right-maximality by prefix sums -/

/-- **Running counts of changes of symbol** (`findBlocks`, step 2). For a column `col`, a count
`acc`, a row `u` and a list `A` of the rows after it: the list of the counts after each row of `A`,
where the count goes up by one at a row whose symbol differs from that of the row before it; one
unit for each row of `A`. -/
def prefixSums (col : Fin k → Fin σ) : ℕ → Fin k → List (Fin k) → TimeM ℕ (List ℕ)
  | _, _, [] => pure []
  | acc, u, v :: A =>
      TimeM.tick 1 >>= fun _ =>
        prefixSums col (if col u = col v then acc else acc + 1) v A >>= fun r =>
          pure ((if col u = col v then acc else acc + 1) :: r)

/-- **Prefix sums of the change vector** (`findBlocks`, step 2). For a column `col` and a list
`A` of rows: `0` followed by `prefixSums col 0 A[0] (A.drop 1)`, so that the entry at each
position `t < A.length` is `diffCount col A t` (`columnSums_getD`); empty when `A` is empty. -/
def columnSums (col : Fin k → Fin σ) : List (Fin k) → TimeM ℕ (List ℕ)
  | [] => pure []
  | a :: A => prefixSums col 0 a A >>= fun P => pure (0 :: P)

/-- **Number of changes of symbol before a position.** For a column `col`, a list `A` of rows and
a position `t`: the number of positions `r < t` at which `A[r]` and `A[r + 1]` are both present and
carry different symbols in `col`, or exactly one of them is present. -/
def diffCount (col : Fin k → Fin σ) (A : List (Fin k)) (t : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, if A[r]?.map col = A[r + 1]?.map col then 0 else 1

theorem prefixSums_time (col : Fin k → Fin σ) : ∀ (acc : ℕ) (u : Fin k) (A : List (Fin k)),
    (prefixSums col acc u A).time = A.length
  | _, _, [] => by simp [prefixSums]
  | acc, u, v :: A => by
    simp [prefixSums, prefixSums_time col _ v A, Nat.add_comm]

theorem columnSums_time (col : Fin k → Fin σ) (A : List (Fin k)) :
    (columnSums col A).time = A.length - 1 := by
  cases A with
  | nil => simp [columnSums]
  | cons a A => simp [columnSums, prefixSums_time]

theorem diffCount_succ (col : Fin k → Fin σ) (A : List (Fin k)) (t : ℕ) :
    diffCount col A (t + 1) =
      diffCount col A t + if A[t]?.map col = A[t + 1]?.map col then 0 else 1 := by
  simp only [diffCount, Finset.sum_range_succ]

theorem prefixSums_getD (col : Fin k → Fin σ) :
    ∀ (L pre : List (Fin k)) (A : List (Fin k)) (u : Fin k), A = pre ++ u :: L →
      ∀ t, t < L.length →
        (prefixSums col (diffCount col A pre.length) u L).ret.getD t 0 =
          diffCount col A (pre.length + 1 + t)
  | [], _, _, _, _, t, ht => by simp at ht
  | v :: L, pre, A, u, hA, t, ht => by
    have hs : A[pre.length]? = some u := by simp [hA]
    have hs1 : A[pre.length + 1]? = some v := by
      rw [hA, List.getElem?_append_right (by omega)]
      simp
    have hstep : (if col u = col v then diffCount col A pre.length
        else diffCount col A pre.length + 1) = diffCount col A (pre.length + 1) := by
      rw [diffCount_succ, hs, hs1]
      by_cases h : col u = col v <;> simp [h]
    simp only [prefixSums, TimeM.ret_bind, TimeM.ret_pure]
    rw [hstep]
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.getD_cons_succ]
      have := prefixSums_getD col L (pre ++ [u]) A v (by simp [hA]) t (by simp at ht; omega)
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      congr 1
      omega

theorem columnSums_getD (col : Fin k → Fin σ) (A : List (Fin k)) (t : ℕ) (ht : t < A.length) :
    (columnSums col A).ret.getD t 0 = diffCount col A t := by
  cases A with
  | nil => simp at ht
  | cons a L =>
    simp only [columnSums, TimeM.ret_bind, TimeM.ret_pure]
    cases t with
    | zero => simp [diffCount]
    | succ t =>
      simp only [List.getD_cons_succ]
      have := prefixSums_getD col L [] (a :: L) a rfl t (by simp at ht; omega)
      simp only [List.length_nil, diffCount, Finset.range_zero, Finset.sum_empty] at this ⊢
      rw [this, show 0 + 1 + t = t + 1 by omega]

theorem diffCount_lt_iff (col : Fin k → Fin σ) (A : List (Fin k)) {x y : ℕ} (hxy : x ≤ y) :
    diffCount col A x < diffCount col A y ↔
      ∃ r, x ≤ r ∧ r < y ∧ A[r]?.map col ≠ A[r + 1]?.map col := by
  rw [diffCount, diffCount, ← Finset.sum_range_add_sum_Ico _ hxy, Nat.lt_add_right_iff_pos,
    Finset.sum_pos_iff]
  constructor
  · rintro ⟨r, hr, hpos⟩
    simp only [Finset.mem_Ico] at hr
    refine ⟨r, hr.1, hr.2, fun h => ?_⟩
    simp [h] at hpos
  · rintro ⟨r, h1, h2, hne⟩
    exact ⟨r, Finset.mem_Ico.2 ⟨h1, h2⟩, by simp [hne]⟩

theorem exists_ne_iff_one_lt_card (col : Fin k → Fin σ) (A : List (Fin k)) {x y : ℕ}
    (hxy : x ≤ y) (hy : y < A.length) :
    (∃ r, x ≤ r ∧ r < y ∧ A[r]?.map col ≠ A[r + 1]?.map col) ↔
      1 < ((blockRows A x y).image col).card := by
  constructor
  · rintro ⟨r, h1, h2, hne⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hne
    simp only [Option.map_some, ne_eq, Option.some.injEq] at hne
    refine Finset.one_lt_card.2 ⟨_, mem_image_of_mem _ (mem_blockRows.2 ⟨r, by omega, h1, by omega,
      rfl⟩), _, mem_image_of_mem _ (mem_blockRows.2 ⟨r + 1, by omega, by omega, by omega, rfl⟩),
      hne⟩
  · intro hc
    by_contra hcon
    push Not at hcon
    have hall : ∀ r (hr : r < A.length), x ≤ r → r ≤ y → col A[r] = col (A[x]'(by omega)) := by
      intro r hr h1 h2
      induction r, h1 using Nat.le_induction with
      | base => rfl
      | succ r hr' ih =>
        have := hcon r hr' (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [← this]
        exact ih (by omega) (by omega)
    have : (blockRows A x y).image col ⊆ {col (A[x]'(by omega))} := by
      intro c hc'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hc'
      obtain ⟨r, hr, h1, h2, rfl⟩ := mem_blockRows.1 hu
      simp [hall r hr h1 h2]
    have := Finset.card_le_card this
    simp at this
    omega

/-! ### One column of the enumeration -/

variable (S) in
/-- **Blocks ending at one site** (`findBlocks`, steps 2 and 3). For the site `j`, a list `A` of
rows and a list `D` of divergence values: computes `P` via `columnSums` of the symbols of `A` at
site `j + 1` when `j + 1 < n` (and `[]` otherwise), then runs `stackScan` over the ranks
`1, …, k` from stack `[(0, 0)]` using the divergence lookup `D[t]` if present and `j + 1`
otherwise, and the test `j + 1 = n` or `P.getD x 0 < P.getD y 0`. For `A = pbwtOrder S (j + 1)`
and `D = divergence S (j + 1)` (which has length `k`, so rank `k` sees the sentinel `j + 1`), it
reports each right-maximal available block `(i, j; x, y)` once, as `(i, x, y)`
(`reportColumn_spec`, for `1 ≤ k`). -/
def reportColumn (j : Fin n) (A : List (Fin k)) (D : List ℕ) : TimeM ℕ (List (ℕ × ℕ × ℕ)) :=
  (if h : (j : ℕ) + 1 < n then columnSums (fun u => S u ⟨j + 1, h⟩) A else pure []) >>= fun P =>
    stackScan (fun t => D.getD t (j + 1))
      (fun x y => decide ((j : ℕ) + 1 = n) || decide (P.getD x 0 < P.getD y 0))
      (List.range' 1 k) [(0, 0)]

theorem reportColumn_time (j : Fin n) (A : List (Fin k)) (D : List ℕ) (hA : A.length = k)
    (hk : 1 ≤ k) : (reportColumn S j A D).time ≤ 3 * k := by
  have h2 := stackScan_time (fun t => D.getD t (j + 1))
    (fun x y => decide ((j : ℕ) + 1 = n) ||
      decide (((if h : (j : ℕ) + 1 < n then columnSums (fun u => S u ⟨j + 1, h⟩) A
        else pure []).ret.getD x 0 < (if h : (j : ℕ) + 1 < n then
          columnSums (fun u => S u ⟨j + 1, h⟩) A else pure []).ret.getD y 0)))
    (List.range' 1 k) [(0, 0)]
  simp only [List.length_range', List.length_singleton] at h2
  have h1 : (if h : (j : ℕ) + 1 < n then columnSums (fun u => S u ⟨j + 1, h⟩) A
      else (pure [] : TimeM ℕ (List ℕ))).time ≤ k - 1 := by
    split_ifs
    · rw [columnSums_time, hA]
    · simp
  simp only [reportColumn, TimeM.time_bind]
  omega

private theorem getD_eq_getD_of_lt {l : List ℕ} {r : ℕ} (h : r < l.length) (a b : ℕ) :
    l.getD r a = l.getD r b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

-- `reportColumn` reports each right-maximal available block ending at site `j` once.
theorem reportColumn_spec (j : Fin n) (hk : 1 ≤ k) :
    ((reportColumn S j (pbwtOrder S (j + 1)) (divergence S (j + 1))).ret).Nodup ∧
      ∀ b, b ∈ (reportColumn S j (pbwtOrder S (j + 1)) (divergence S (j + 1))).ret ↔
        IsAvailableBlock S b.1 j b.2.1 b.2.2 ∧
          ((j : ℕ) + 1 = n ∨ ∃ h : (j : ℕ) + 1 < n,
            1 < ((blockRows (pbwtOrder S (j + 1)) b.2.1 b.2.2).image
              (fun u => S u ⟨j + 1, h⟩)).card) := by
  have hlenA := length_pbwtOrder S (j + 1)
  have hlenD : (divergence S (j + 1)).length = k := by
    rw [divergence, length_divOf, length_pbwtOrder]
  have hne : pbwtOrder S (j + 1) ≠ [] := by
    intro h; rw [h] at hlenA; simp at hlenA; omega
  have hDv0 : (divergence S (j + 1)).getD 0 (j + 1) = j + 1 := by
    rw [getD_eq_getD_of_lt (by omega) _ 0]
    exact getD_divOf_zero hne
  have hD0 : ∀ r ≤ k, (divergence S (j + 1)).getD r (j + 1) ≤
      (divergence S (j + 1)).getD 0 (j + 1) := by
    intro r hr
    rw [hDv0]
    rcases eq_or_lt_of_le hr with hr | hr
    · rw [List.getD_eq_default _ _ (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact divOf_le _ _ _ (List.getElem_mem _)
  have hDL : (divergence S (j + 1)).getD 0 (j + 1) ≤ (divergence S (j + 1)).getD k (j + 1) := by
    rw [hDv0, List.getD_eq_default _ _ (by omega)]
  have hconv : ∀ r < k, (divergence S (j + 1)).getD r (j + 1) = (divergence S (j + 1)).getD r 0 :=
    fun r hr => getD_eq_getD_of_lt (by omega) _ _
  obtain ⟨hnd, hmem⟩ := stackScan_initial (fun t => (divergence S (j + 1)).getD t (j + 1))
    (fun x y => decide ((j : ℕ) + 1 = n) ||
      decide (((if h : (j : ℕ) + 1 < n then
        columnSums (fun u => S u ⟨j + 1, h⟩) (pbwtOrder S (j + 1)) else pure []).ret.getD x 0 <
        (if h : (j : ℕ) + 1 < n then columnSums (fun u => S u ⟨j + 1, h⟩) (pbwtOrder S (j + 1))
          else pure []).ret.getD y 0)))
    hD0 hDL
  refine ⟨hnd, fun b => ?_⟩
  obtain ⟨i, x, y⟩ := b
  simp only [reportColumn, TimeM.ret_bind] at hmem ⊢
  rw [hmem]
  simp only [AvailFor, IsAvailableBlock, hDv0]
  constructor
  · rintro ⟨⟨hxy, hy, hle, ⟨r, hr1, hr2, hr⟩, hx, hy1⟩, hi, hok⟩
    refine ⟨⟨by omega, j.isLt, hxy, hy, fun r h1 h2 => ?_, ⟨r, hr1, hr2, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [← hconv r (by omega)]; exact hle r h1 h2
    · rw [← hconv r (by omega)]; exact hr
    · rcases hx with hx | hx
      · exact Or.inl hx
      · rw [← hconv x (by omega)]; exact Or.inr hx
    · rcases hy1 with hy1 | hy1
      · exact Or.inl hy1
      · rcases eq_or_lt_of_le (show y + 1 ≤ k by omega) with h | h
        · exact Or.inl h
        · rw [← hconv (y + 1) h]; exact Or.inr hy1
    · by_cases hn : (j : ℕ) + 1 < n
      · right
        refine ⟨hn, ?_⟩
        simp only [hn, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq] at hok
        rcases hok with hok | hok
        · omega
        rw [columnSums_getD _ _ _ (by omega), columnSums_getD _ _ _ (by omega),
          diffCount_lt_iff _ _ hxy.le, exists_ne_iff_one_lt_card _ _ hxy.le (by omega)] at hok
        exact hok
      · left; have := j.isLt; omega
  · rintro ⟨⟨hij, -, hxy, hy, hle, ⟨r, hr1, hr2, hr⟩, hx, hy1⟩, hright⟩
    refine ⟨⟨hxy, hy, fun r h1 h2 => ?_, ⟨r, hr1, hr2, ?_⟩, ?_, ?_⟩, by omega, ?_⟩
    · rw [hconv r (by omega)]; exact hle r h1 h2
    · rw [hconv r (by omega)]; exact hr
    · rcases hx with hx | hx
      · exact Or.inl hx
      · rw [hconv x (by omega)]; exact Or.inr hx
    · rcases hy1 with hy1 | hy1
      · exact Or.inl hy1
      · rcases eq_or_lt_of_le (show y + 1 ≤ k by omega) with h | h
        · exact Or.inl h
        · rw [hconv (y + 1) h]; exact Or.inr hy1
    · rcases hright with hn | ⟨hn, hc⟩
      · simp [hn]
      · simp only [hn, ↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [columnSums_getD _ _ _ (by omega), columnSums_getD _ _ _ (by omega),
          diffCount_lt_iff _ _ hxy.le, exists_ne_iff_one_lt_card _ _ hxy.le (by omega)]
        exact hc

/-! ### The whole algorithm -/

variable (S) in
/-- **The site loop of `findBlocks`.** Threads `pbwtStep` and `reportColumn` across an arbitrary
list of sites from initial lists `A` and `D`: for each site `j` in turn, runs
`pbwtStep (fun u => S u j) j A D (List.finRange σ)` to obtain `(A', D')`, runs
`reportColumn S j A' D'` to obtain `bs`, charges `k` units for writing out `A'`, emits
`((j : ℕ), A', bs)`, and continues with `(A', D')`. When `1 ≤ k`, `m + d = n`, the site list is
the consecutive suffix `(List.finRange n).drop m`, and `A = pbwtOrder S m`, `D = divergence S m`,
each emitted record has `A' = pbwtOrder S (j + 1)` and `bs` listing each right-maximal available
block ending at `j` once, and the loop takes at most `d * ((σ + 4) * k)` units (`columnLoop_spec`,
`reportColumn_spec`). -/
def columnLoop : List (Fin n) → List (Fin k) → List ℕ →
    TimeM ℕ (List (ℕ × List (Fin k) × List (ℕ × ℕ × ℕ)))
  | [], _, _ => pure []
  | j :: js, A, D =>
      pbwtStep (fun u => S u j) j A D (List.finRange σ) >>= fun r =>
        reportColumn S j r.1 r.2 >>= fun bs =>
          TimeM.tick k >>= fun _ =>
            columnLoop js r.1 r.2 >>= fun rest => pure (((j : ℕ), r.1, bs) :: rest)

variable (S) in
/-- **Enumeration of all maximal perfect haplotype blocks** (Alanko et al., linear-time method
II). After a unit-cost test, it returns `[]` when `k < 2` or `n = 0`; otherwise it sets up the
identity order and the zero divergence array of the empty prefixes, at `k` units, and runs
`columnLoop` over the sites `0, …, n - 1`. The output has one record `(j, a, B)` for each site
`j`, in increasing order, with `a = pbwtOrder S (j + 1)` and `B` the list of the colexicographic
ranges `(i, x, y)` of the maximal perfect haplotype blocks `(K, i, j)`, whose rows are
`a[x], …, a[y]` (`decodeBlocks`). The algorithm and its cost model are described in the module
docstring. -/
def findBlocks : TimeM ℕ (List (ℕ × List (Fin k) × List (ℕ × ℕ × ℕ))) :=
  TimeM.tick 1 >>= fun _ =>
    if k < 2 ∨ n = 0 then pure []
    else TimeM.tick k >>= fun _ =>
      columnLoop S (List.finRange n) (List.finRange k) (List.replicate k 0)

/-- **Reading blocks back from their colexicographic ranges.** For each record `(j, a, B)` of an
output of `findBlocks` and each `(i, x, y) ∈ B`, in order, the block `(blockRows a x y, i, j)`
with the rows `a[x], …, a[y]`. -/
def decodeBlocks (out : List (ℕ × List (Fin k) × List (ℕ × ℕ × ℕ))) :
    List (Finset (Fin k) × ℕ × ℕ) :=
  out.flatMap (fun c => c.2.2.map (fun b => (blockRows c.2.1 b.2.1 b.2.2, b.1, c.1)))

theorem drop_finRange {m : ℕ} (hm : m < n) :
    (List.finRange n).drop m = ⟨m, hm⟩ :: (List.finRange n).drop (m + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hm)]
  simp

theorem columnLoop_spec (hk : 1 ≤ k) : ∀ d m, m + d = n →
    ((columnLoop S ((List.finRange n).drop m) (pbwtOrder S m) (divergence S m)).ret.map
        Prod.fst = List.range' m d ∧
      ∀ c ∈ (columnLoop S ((List.finRange n).drop m) (pbwtOrder S m) (divergence S m)).ret,
        ∃ j : Fin n, c = ((j : ℕ), pbwtOrder S (j + 1),
          (reportColumn S j (pbwtOrder S (j + 1)) (divergence S (j + 1))).ret)) ∧
      (columnLoop S ((List.finRange n).drop m) (pbwtOrder S m) (divergence S m)).time ≤
        d * ((σ + 4) * k)
  | 0, m, h => by
    have : (List.finRange n).drop m = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [this, columnLoop]
  | d + 1, m, h => by
    have hm : m < n := by omega
    have ih := columnLoop_spec hk d (m + 1) (by omega)
    have hstep := pbwtStep_correct (S := S) hm
    have hlenA := length_pbwtOrder S m
    have hlenD : (divergence S m).length = k := by rw [divergence, length_divOf, length_pbwtOrder]
    have htime := pbwtStep_time (fun u => S u ⟨m, hm⟩) m (pbwtOrder S m) (divergence S m)
      (by omega) (List.finRange σ)
    have hrep := reportColumn_time (S := S) ⟨m, hm⟩ (pbwtOrder S (m + 1)) (divergence S (m + 1))
      (length_pbwtOrder S _) hk
    rw [drop_finRange hm]
    simp only [columnLoop, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, hstep, List.map_cons, List.range'_succ, List.mem_cons] at ih htime ⊢
    refine ⟨⟨by rw [ih.1.1], ?_⟩, ?_⟩
    · rintro c (rfl | hc)
      · exact ⟨⟨m, hm⟩, rfl⟩
      · exact ih.1.2 c hc
    · simp only [List.length_finRange] at htime
      rw [htime, hlenA]
      have := ih.2
      nlinarith

theorem blockRows_pbwtOrder_inj {m x y x' y' : ℕ} (hxy : x ≤ y) (hy : y < k) (hxy' : x' ≤ y')
    (hy' : y' < k) (h : blockRows (pbwtOrder S m) x y = blockRows (pbwtOrder S m) x' y') :
    x = x' ∧ y = y' := by
  have hlen := length_pbwtOrder S m
  have key : ∀ r (hr : r < k), (x ≤ r ∧ r ≤ y) ↔ (x' ≤ r ∧ r ≤ y') := by
    intro r hr
    have := congrArg (fun K => (pbwtOrder S m)[r]'(by omega) ∈ K) h
    simp only [mem_blockRows_pbwtOrder, pbwtRank_getElem, eq_iff_iff] at this
    exact this
  have h1 := (key x (by omega)).1 ⟨le_rfl, hxy⟩
  have h2 := (key x' (by omega)).2 ⟨le_rfl, hxy'⟩
  have h3 := (key y (by omega)).1 ⟨hxy, le_rfl⟩
  have h4 := (key y' (by omega)).2 ⟨hxy', le_rfl⟩
  omega

-- The time bound of `findBlocks`.
theorem findBlocks_time : (findBlocks S).time ≤ (σ + 5) * (k * n) + 1 := by
  unfold findBlocks
  simp only [TimeM.time_bind, TimeM.time_tick]
  split_ifs with h
  · simp
  · push Not at h
    have hloop := (columnLoop_spec (S := S) (by omega) n 0 (by omega)).2
    rw [List.drop_zero, pbwtOrder_zero, divergence_zero] at hloop
    simp only [TimeM.time_bind, TimeM.time_tick]
    have : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega)
    nlinarith

-- `findBlocks` lists every maximal perfect haplotype block exactly once.
theorem findBlocks_correct :
    (decodeBlocks (findBlocks S).ret).Nodup ∧
      ∀ K i j, (K, i, j) ∈ decodeBlocks (findBlocks S).ret ↔ IsMaximalPerfectBlock S K i j := by
  unfold findBlocks
  simp only [TimeM.ret_bind]
  split_ifs with h
  · simp only [TimeM.ret_pure, decodeBlocks, List.flatMap_nil,
      List.nodup_nil, List.not_mem_nil, false_iff, true_and]
    intro K i j hb
    rcases h with h | h
    · have := hb.two_le_card
      have := Finset.card_le_univ K
      simp at this
      omega
    · have := hb.lt; omega
  · have hk : 1 ≤ k := by omega
    obtain ⟨⟨hcols, hrec⟩, -⟩ := columnLoop_spec (S := S) hk n 0 (by omega)
    rw [List.drop_zero, pbwtOrder_zero, divergence_zero] at hcols hrec
    simp only [TimeM.ret_bind]
    set out := (columnLoop S (List.finRange n) (List.finRange k) (List.replicate k 0)).ret
    have hnd : (out.map Prod.fst).Nodup := by rw [hcols]; exact List.nodup_range'
    refine ⟨?_, fun K i j => ?_⟩
    · rw [decodeBlocks, List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ := hrec c hc
        obtain ⟨hnd', hmem'⟩ := reportColumn_spec (S := S) j hk
        refine hnd'.map_on (fun b hb b' hb' hbb => ?_)
        have hb1 := ((hmem' b).1 hb).1
        have hb2 := ((hmem' b').1 hb').1
        simp only [Prod.mk.injEq] at hbb
        obtain ⟨e1, e2⟩ := blockRows_pbwtOrder_inj (S := S) hb1.2.2.1.le hb1.2.2.2.1
          hb2.2.2.1.le hb2.2.2.2.1 hbb.1
        exact Prod.ext hbb.2.1 (Prod.ext e1 e2)
      · rw [List.Nodup, List.pairwise_map] at hnd
        refine hnd.imp (fun hcc => ?_)
        simp only [Function.onFun, List.disjoint_left, List.mem_map]
        rintro a ⟨b, -, rfl⟩ ⟨b', -, hb'⟩
        simp only [Prod.mk.injEq] at hb'
        exact hcc hb'.2.2.symm
    · simp only [decodeBlocks, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨c, hc, b, hb, hbe⟩
        obtain ⟨j', rfl⟩ := hrec c hc
        obtain ⟨-, hmem'⟩ := reportColumn_spec (S := S) j' hk
        have hb' := (hmem' b).1 hb
        simp only [Prod.mk.injEq] at hbe
        obtain ⟨rfl, rfl, rfl⟩ := hbe
        exact (isMaximalPerfectBlock_blockRows_iff hb'.1.2.2.1 hb'.1.2.2.2.1).2 hb'
      · intro hb
        have hj := hb.lt
        obtain ⟨x, y, hxy, hy, rfl⟩ := exists_eq_blockRows hb
        have hjmem : j ∈ out.map Prod.fst := by rw [hcols]; simp [List.mem_range']; omega
        obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
        obtain ⟨j', rfl⟩ := hrec c hc
        simp only at hcj
        subst hcj
        obtain ⟨-, hmem'⟩ := reportColumn_spec (S := S) j' hk
        exact ⟨_, hc, (i, x, y), (hmem' (i, x, y)).2
          ((isMaximalPerfectBlock_blockRows_iff hxy hy).1 hb), rfl⟩

/-! ### The main theorem -/

/-- **Maximal perfect haplotype blocks and their linear-time enumeration** (Alanko, Bannai,
Cazaux, Peterlongo and Stoye, Lemmas 1–2 and the positional-BWT method, with sites and ranks
numbered from `0`). For a haplotype matrix `S` with `k` rows and `n` sites over an alphabet of
size `σ`:

1. (Lemma 1) for every maximal perfect haplotype block `(K, i, j)`, the ranks
   `pbwtRank S (j + 1) u` of its rows `u ∈ K` form an interval `[x, y]`, and `(i, j; x, y)` is an
   available block;
2. for every site `l`, at most `k` triples `(i, x, y)` make `(i, l; x, y)` an available block;
3. (Lemma 2) an available block `(i, j; x, y)` is a maximal perfect haplotype block with the rows
   `blockRows (pbwtOrder S (j + 1)) x y` of ranks `x, …, y` if and only if `j + 1 = n` or these
   rows carry at least two different symbols at site `j + 1`;
4. the blocks that `findBlocks` reports, read back by `decodeBlocks`, are exactly the maximal
   perfect haplotype blocks, each listed once, and `findBlocks` takes at most `(σ + 5) k n + 1`
   units of time in the cost model of the module docstring: `O(k n)` for an alphabet of fixed
   size;
5. there are at most `k n` maximal perfect haplotype blocks. -/
theorem maximal_perfect_haplotype_blocks_linear_time (S : Fin k → Fin n → Fin σ) :
    (∀ (K : Finset (Fin k)) (i j : ℕ), IsMaximalPerfectBlock S K i j →
      ∃ x y, K.image (pbwtRank S (j + 1)) = Icc x y ∧ IsAvailableBlock S i j x y) ∧
    (∀ l : ℕ, {b : ℕ × ℕ × ℕ | IsAvailableBlock S b.1 l b.2.1 b.2.2}.encard ≤ k) ∧
    (∀ i j x y : ℕ, IsAvailableBlock S i j x y →
      (IsMaximalPerfectBlock S (blockRows (pbwtOrder S (j + 1)) x y) i j ↔
        j + 1 = n ∨ ∃ h : j + 1 < n,
          1 < ((blockRows (pbwtOrder S (j + 1)) x y).image (fun u => S u ⟨j + 1, h⟩)).card)) ∧
    ((decodeBlocks (findBlocks S).ret).Nodup ∧
      (∀ (K : Finset (Fin k)) (i j : ℕ),
        (K, i, j) ∈ decodeBlocks (findBlocks S).ret ↔ IsMaximalPerfectBlock S K i j) ∧
      (findBlocks S).time ≤ (σ + 5) * (k * n) + 1) ∧
    {b : Finset (Fin k) × ℕ × ℕ | IsMaximalPerfectBlock S b.1 b.2.1 b.2.2}.encard ≤ k * n :=
  ⟨fun _ _ _ h => h.exists_isAvailableBlock, encard_isAvailableBlock_le,
    fun _ _ _ _ h => h.isMaximalPerfectBlock_iff,
    ⟨findBlocks_correct.1, findBlocks_correct.2, findBlocks_time⟩,
    encard_isMaximalPerfectBlock_le⟩

end Cslib.Bioinformatics.Haplotyping.PerfectHaplotypeBlocks

end
