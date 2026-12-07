/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Transposition of partitions in Stanley coordinates

For every length and total weight, transposition preserves the finite set of partitions
with strictly decreasing positive parts and positive multiplicities. Prefix sums of the
multiplicities and successive differences of the parts give a weight-preserving involution,
so the sum of any rational-valued function is unchanged by transposition. This also covers
length or weight zero, outside the positive range stated in the source.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  Section 4, Definitions 20–21 and Lemma 1 (p. 33), https://math.colgate.edu/~integers/y6/y6.pdf.
  Lemma 1 credits Benjamin Brindle, *Dualities of q-analogs of multiple zeta values*,
  Master's thesis, University of Hamburg (2021), Lemma 4.9.
  For the coordinates, Section 4 credits Richard P. Stanley, *Irreducible symmetric group
  characters of rectangular shape*, Sém. Lothar. Combin. 50 (2003/2004), Article B50d.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Partitions in Stanley coordinates.** For natural numbers $r$ and $N$, $\mathcal{P}_r(N)$ is
the finite set of partitions of $N$ of length $r$ in Stanley coordinates: the pairs of tuples
$((m_1, \dots, m_r), (n_1, \dots, n_r))$ of positive integers with $m_1 > m_2 > \dots > m_r$ and
$m_1 n_1 + \dots + m_r n_r = N$.

All coordinates of such a pair are then at most $N$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Stanley coordinates and of `𝒫_r(N)` (Section 4). -/
public def stanleyPartitions (r N : ℕ) : Finset ((Fin r → ℕ) × (Fin r → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin r => Finset.Icc 1 N) ×ˢ
      (Fintype.piFinset fun _ : Fin r => Finset.Icc 1 N)).filter
    fun p => (∀ i j : Fin r, i < j → p.1 j < p.1 i) ∧ ∑ j, p.1 j * p.2 j = N

/-- **Membership criterion for partitions in Stanley coordinates.** For natural numbers $r$ and
$N$, a pair $((m_1, \dots, m_r), (n_1, \dots, n_r))$ of $r$-tuples of natural numbers lies in the
set $\mathcal{P}_r(N)$ of partitions of $N$ of length $r$ in Stanley coordinates if and only if
$m_1 > m_2 > \dots > m_r$, every $m_j$ and every $n_j$ is positive, and
$m_1 n_1 + \dots + m_r n_r = N$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of `𝒫_r(N)` (Section 4). -/
public theorem mem_stanleyPartitions {r N : ℕ} {p : (Fin r → ℕ) × (Fin r → ℕ)} :
    p ∈ stanleyPartitions r N ↔
      (∀ i j : Fin r, i < j → p.1 j < p.1 i) ∧ (∀ j, 0 < p.1 j) ∧ (∀ j, 0 < p.2 j) ∧
        ∑ j, p.1 j * p.2 j = N := by
  constructor
  · intro h
    simp only [stanleyPartitions, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_Icc] at h
    exact ⟨h.2.1, fun j => (h.1.1 j).1, fun j => (h.1.2 j).1, h.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hle : ∀ j, p.1 j * p.2 j ≤ N := fun j =>
      h4 ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (p.1 i * p.2 i)) (Finset.mem_univ j)
    simp only [stanleyPartitions, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_Icc]
    exact ⟨⟨fun j => ⟨h2 j, (Nat.le_mul_of_pos_right _ (h3 j)).trans (hle j)⟩,
      fun j => ⟨h3 j, (Nat.le_mul_of_pos_left _ (h2 j)).trans (hle j)⟩⟩, h1, h4⟩

/-- **Transposed partition in Stanley coordinates.** For tuples $\mathbf{m} = (m_1, \dots, m_r)$
and $\mathbf{n} = (n_1, \dots, n_r)$ of natural numbers, the transpose
$\rho(\mathbf{m}, \mathbf{n})$ is the pair of tuples
$((n_1 + \dots + n_r, \dots, n_1 + n_2, n_1), (m_r, m_{r-1} - m_r, \dots, m_1 - m_2))$: for
$1 \le j \le r$, the $j$-th entry of the first tuple is $n_1 + \dots + n_{r+1-j}$ and the $j$-th
entry of the second tuple is $m_{r+1-j} - m_{r+2-j}$, where $m_{r+1} := 0$ and subtraction of
natural numbers is truncated at $0$.

On a partition with $m_1 > \dots > m_r$ this reflects its Young diagram in the main diagonal.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Section 4, transposed partition in Stanley coordinates. -/
public def stanleyTranspose {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) :
    (Fin r → ℕ) × (Fin r → ℕ) :=
  (fun j => ∑ i : Fin r with i.val + j.val < r, p.2 i,
    fun j => p.1 (Fin.rev j) -
      (if h : (Fin.rev j).val + 1 < r then p.1 ⟨(Fin.rev j).val + 1, h⟩ else 0))

/-- **Transpose of a one-part partition.** For all natural numbers $m$ and $n$, the transpose
$\rho$ in Stanley coordinates sends the pair of one-entry tuples $((m), (n))$ to $((n), (m))$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Section 4, transposed partition in Stanley coordinates. -/
public theorem stanleyTranspose_fin_one (m n : Fin 1 → ℕ) :
    stanleyTranspose (m, n) = (n, m) := by
  ext j <;> fin_cases j <;> simp [stanleyTranspose]

private def partPrefix {r : ℕ} (n : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.Iic i, n j

private def nextPart {r : ℕ} (m : Fin r → ℕ) (i : Fin r) : ℕ :=
  if h : i.val + 1 < r then m ⟨i.val + 1, h⟩ else 0

private def partGap {r : ℕ} (m : Fin r → ℕ) (i : Fin r) : ℕ :=
  m i - nextPart m i

private theorem stanleyTranspose_eq {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ)) :
    stanleyTranspose p = (fun i => partPrefix p.2 i.rev, fun i => partGap p.1 i.rev) := by
  unfold stanleyTranspose partPrefix partGap nextPart
  apply Prod.ext
  · funext i
    change (∑ j : Fin r with j.val + i.val < r, p.2 j) = ∑ j ∈ Finset.Iic i.rev, p.2 j
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      Fin.val_rev, Fin.le_def]
    have := i.isLt
    omega
  · rfl

private theorem partPrefix_pos {r : ℕ} {n : Fin r → ℕ} (hn : ∀ j, 0 < n j) (i : Fin r) :
    0 < partPrefix n i :=
  (hn i).trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_Iic.mpr le_rfl))

private theorem partPrefix_strictMono {r : ℕ} {n : Fin r → ℕ} (hn : ∀ j, 0 < n j) :
    StrictMono (partPrefix n) := by
  intro i j hij
  have hnot : j ∉ Finset.Iic i := by simp [hij.not_ge]
  have hsub : insert j (Finset.Iic i) ⊆ Finset.Iic j := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_Iic] at hk ⊢
    rcases hk with rfl | hk
    · exact le_rfl
    · exact hk.trans hij.le
  calc
    partPrefix n i < n j + partPrefix n i := by have := hn j; omega
    _ = ∑ k ∈ insert j (Finset.Iic i), n k := (Finset.sum_insert hnot).symm
    _ ≤ partPrefix n j := Finset.sum_le_sum_of_subset hsub

private theorem partGap_pos {r : ℕ} {m : Fin r → ℕ} (hm : StrictAnti m)
    (hm₀ : ∀ j, 0 < m j) (i : Fin r) : 0 < partGap m i := by
  unfold partGap nextPart
  split
  · next h =>
    have hi : i < (⟨i.val + 1, h⟩ : Fin r) := Nat.lt_succ_self _
    exact Nat.sub_pos_of_lt (hm hi)
  · simpa using hm₀ i

-- A suffix sum of the gaps recovers the corresponding part size.
private theorem sum_partGap {r : ℕ} {m : Fin r → ℕ} (hm : StrictAnti m) (i : Fin r) :
    ∑ j ∈ Finset.Ici i, partGap m j = m i := by
  by_cases h : i.val + 1 < r
  · let j : Fin r := ⟨i.val + 1, h⟩
    have hi : i < j := Nat.lt_succ_self _
    have heq : Finset.Ici i = insert i (Finset.Ici j) := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      change i.val ≤ k.val ↔ k.val = i.val ∨ i.val + 1 ≤ k.val
      omega
    rw [heq, Finset.sum_insert (by simpa using hi.not_ge), sum_partGap hm j]
    simpa [partGap, nextPart, h, j] using Nat.sub_add_cancel (hm hi).le
  · have heq : Finset.Ici i = {i} := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      have := k.isLt
      omega
    simp [heq, partGap, nextPart, h]
termination_by r - i.val
decreasing_by
  have := i.isLt
  omega

-- The next prefix in reverse order is the prefix ending just before `i`, or zero.
private theorem gap_partPrefix_rev {r : ℕ} (n : Fin r → ℕ) (i : Fin r) :
    partGap (fun j => partPrefix n j.rev) i.rev = n i := by
  simp only [partGap, nextPart, Fin.rev_rev]
  split
  · next h =>
    let j : Fin r := (⟨i.rev.val + 1, h⟩ : Fin r).rev
    have hj : j.val + 1 = i.val := by
      simp only [Fin.val_rev] at h
      simp only [j, Fin.val_rev]
      have := i.isLt
      omega
    have heq : Finset.Iic i = insert i (Finset.Iic j) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hnot : i ∉ Finset.Iic j := by
      simp only [Finset.mem_Iic, Fin.le_def]
      omega
    change partPrefix n i - partPrefix n j = n i
    simp only [partPrefix, heq, Finset.sum_insert hnot, Nat.add_sub_cancel]
  · next h =>
    have hi : i.val = 0 := by
      simp only [Fin.val_rev] at h
      have := i.isLt
      omega
    have heq : Finset.Iic i = {i} := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    simp [partPrefix, heq]

private theorem stanleyTranspose_twice {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ))
    (hm : StrictAnti p.1) : stanleyTranspose (stanleyTranspose p) = p := by
  by_cases hr : r = 1
  · subst r
    obtain ⟨m, n⟩ := p
    rw [stanleyTranspose_fin_one, stanleyTranspose_fin_one]
  simp only [stanleyTranspose_eq]
  apply Prod.ext
  · funext i
    change partPrefix (fun j => partGap p.1 j.rev) i.rev = p.1 i
    rw [partPrefix, ← sum_partGap hm i]
    apply Finset.sum_equiv Fin.revPerm
    · intro j
      simpa [Fin.revPerm] using (Fin.le_rev_iff : j ≤ i.rev ↔ i ≤ j.rev)
    · intro j _
      rfl
  · funext i
    exact gap_partPrefix_rev p.2 i

private theorem stanleyTranspose_weight {r : ℕ} (p : (Fin r → ℕ) × (Fin r → ℕ))
    (hm : StrictAnti p.1) :
    (∑ i, (stanleyTranspose p).1 i * (stanleyTranspose p).2 i) = ∑ i, p.1 i * p.2 i := by
  simp only [stanleyTranspose_eq]
  calc
    (∑ i : Fin r, partPrefix p.2 i.rev * partGap p.1 i.rev) =
        ∑ i, partPrefix p.2 i * partGap p.1 i :=
      Equiv.sum_comp Fin.revPerm (fun i => partPrefix p.2 i * partGap p.1 i)
    _ = ∑ i : Fin r, ∑ j : Fin r, if j ≤ i then p.2 j * partGap p.1 i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [partPrefix, Finset.sum_mul, ← Finset.sum_filter]
      congr 1
      ext j
      simp
    _ = ∑ j : Fin r, ∑ i : Fin r, if j ≤ i then p.2 j * partGap p.1 i else 0 := Finset.sum_comm
    _ = ∑ j, p.1 j * p.2 j := by
      apply Finset.sum_congr rfl
      intro j _
      have hfilter : Finset.univ.filter (fun i : Fin r => j ≤ i) = Finset.Ici j := by
        ext i
        simp
      rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum, sum_partGap hm, Nat.mul_comm]

private theorem stanleyTranspose_mem {r N : ℕ} {p : (Fin r → ℕ) × (Fin r → ℕ)}
    (hp : p ∈ stanleyPartitions r N) : stanleyTranspose p ∈ stanleyPartitions r N := by
  obtain ⟨hm, hm₀, hn₀, hw⟩ := mem_stanleyPartitions.mp hp
  refine mem_stanleyPartitions.mpr ⟨?_, ?_, ?_, (stanleyTranspose_weight p hm).trans hw⟩
  · intro i j hij
    rw [stanleyTranspose_eq]
    exact partPrefix_strictMono hn₀ (Fin.rev_lt_iff.mpr (by simpa using hij))
  · rw [stanleyTranspose_eq]
    exact fun i => partPrefix_pos hn₀ i.rev
  · rw [stanleyTranspose_eq]
    exact fun i => partGap_pos hm hm₀ i.rev

/-- **Sums over partitions are invariant under transposition.** For all natural numbers $r$ and
$N$ and every function $a$ from pairs of $r$-tuples of natural numbers to $\mathbb{Q}$,
$\sum_{p \in \mathcal{P}_r(N)} a(p) = \sum_{p \in \mathcal{P}_r(N)} a(\rho(p))$, where
$\mathcal{P}_r(N)$ is the set of partitions of $N$ of length $r$ in Stanley coordinates and $\rho$
is the transpose map.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Lemma 1 (`integers-2024-A6-lem-1`). -/
public theorem sum_stanleyPartitions_comp_stanleyTranspose (r N : ℕ)
    (a : (Fin r → ℕ) × (Fin r → ℕ) → ℚ) :
    ∑ p ∈ stanleyPartitions r N, a p = ∑ p ∈ stanleyPartitions r N, a (stanleyTranspose p) := by
  classical
  symm
  refine Finset.sum_bij (fun p _ => stanleyTranspose p)
    (fun p hp => stanleyTranspose_mem hp) ?_ ?_ ?_
  · intro p hp q hq hpq
    simpa only [stanleyTranspose_twice p (mem_stanleyPartitions.mp hp).1,
      stanleyTranspose_twice q (mem_stanleyPartitions.mp hq).1] using congrArg stanleyTranspose hpq
  · intro p hp
    exact ⟨stanleyTranspose p, stanleyTranspose_mem hp,
      stanleyTranspose_twice p (mem_stanleyPartitions.mp hp).1⟩
  · intro p _
    rfl

end

end MetaMathlibExt
