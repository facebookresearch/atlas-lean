/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MaximumAdjacencyOrdering
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Pendent pairs from maximum adjacency orderings

For a symmetric submodular real set function with a maximum adjacency ordering, the last two
vertices form a pendent pair: the last singleton minimizes the function over all sets
containing the last vertex and excluding the penultimate one. The proof builds an additive
vertex weight from consecutive ordering scores, shows by induction along the ordering that
the resulting slack of every set below each position is nonnegative, and combines the last
two slacks with symmetry to bound an arbitrary separating set.

Sources: M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4)
(1997), 585–591, §2; M. Queyranne, "Minimizing Symmetric Submodular Functions",
Mathematical Programming 82 (1998), 3–12, pendent-pair subroutine.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Graph

open Finset
open MaxNTimesCoverage (IsSubmodular)

/-- Strict prefix of an ordering: the vertices at positions below `m`. -/
private def prefSet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (m : ℕ) : Finset V :=
  (univ.filter (fun l : Fin (n + 2) => l.val < m)).image order

/-- Inclusive prefix: the strict prefix plus the vertex at position `i`. -/
private def inclSet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (i : Fin (n + 2)) : Finset V :=
  insert (order i) (prefSet order i.val)

/-- Membership in a strict prefix, by position. -/
private theorem mem_prefSet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (l : Fin (n + 2)) (m : ℕ) :
    order l ∈ prefSet order m ↔ l.val < m := by
  simp only [prefSet, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, h⟩
    have haj : a = l := (order.injective.eq_iff).mp h
    rw [haj] at ha
    exact ha
  · intro h
    exact ⟨l, h, rfl⟩

/-- Membership in a strict prefix, by vertex. -/
private theorem mem_prefSet_symm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (v : V) (m : ℕ) :
    v ∈ prefSet order m ↔ (order.symm v).val < m := by
  conv_lhs => rw [← Equiv.apply_symm_apply order v]
  exact mem_prefSet order _ m

/-- The empty strict prefix. -/
private theorem prefSet_zero {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) : prefSet order 0 = ∅ := by
  rw [prefSet, filter_false_of_mem (fun x _ => Nat.not_lt_zero x.val), image_empty]

/-- Positions with equal values are equal. -/
private theorem fin_eq_of_val_eq {n : ℕ} {l j : Fin (n + 2)} (h : l.val = j.val) :
    l = j :=
  Fin.ext h

/-- Extending a strict prefix by one position. -/
private theorem prefSet_succ {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (m : ℕ) (hm : m < n + 2) :
    prefSet order (m + 1) = insert (order ⟨m, hm⟩) (prefSet order m) := by
  have hflag : ∀ l : Fin (n + 2), (l.val < m + 1) ↔ (l = ⟨m, hm⟩ ∨ l.val < m) := by
    intro l
    constructor
    · intro h
      by_cases heq : l.val = m
      · left
        exact fin_eq_of_val_eq heq
      · right
        omega
    · rintro (rfl | h)
      · exact Nat.lt_succ_self m
      · omega
  have hfilter : univ.filter (fun l : Fin (n + 2) => l.val < m + 1) =
      insert (⟨m, hm⟩ : Fin (n + 2)) (univ.filter (fun l : Fin (n + 2) => l.val < m)) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    exact hflag l
  simp only [prefSet]
  rw [hfilter, image_insert]

/-- Membership in an inclusive prefix, by position. -/
private theorem mem_inclSet {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (l j : Fin (n + 2)) :
    order l ∈ inclSet order j ↔ l.val ≤ j.val := by
  rw [inclSet, mem_insert, mem_prefSet]
  constructor
  · rintro (h | h)
    · have hlj : l = j := order.injective h
      subst hlj
      exact Nat.le_refl _
    · exact Nat.le_of_lt h
  · intro h
    rcases eq_or_lt_of_le h with h' | h'
    · left
      exact congrArg order (fin_eq_of_val_eq h')
    · right
      exact h'

/-- An inclusive prefix is the next strict prefix. -/
private theorem inclSet_eq_prefSet_succ {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (j : Fin (n + 2)) :
    inclSet order j = prefSet order (j.val + 1) := by
  have hmk : (⟨j.val, j.isLt⟩ : Fin (n + 2)) = j := rfl
  rw [inclSet, prefSet_succ _ _ j.isLt, hmk]

/-- Applying the ordering to a rebuilt position. -/
private theorem order_mk_val {V : Type*} {n : ℕ}
    (order : Fin (n + 2) ≃ V) (k : Fin (n + 2)) (h : k.val < n + 2) :
    order ⟨k.val, h⟩ = order k :=
  congrArg order rfl

/-- The greedy prefix of the ordering hypothesis is a strict prefix. -/
private theorem ma_prefix_eq {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (i : Fin (n + 2)) :
    (univ.filter (· < i)).image order = prefSet order i.val := by
  have h : (· < i) = (fun l : Fin (n + 2) => l.val < i.val) :=
    funext fun l => propext Fin.lt_def
  simp only [prefSet, h]

/-- Additive vertex weight from consecutive ordering scores. At a vertex of position `k`
below the last, this is the score of position `k + 1` minus the score of position `k`,
where the score is the inclusive-prefix value minus the singleton value. -/
private def adjWeight {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (v : V) : ℝ :=
  if h : (order.symm v).val < n + 1 then
    (f (prefSet order ((order.symm v).val + 1 + 1)) -
      f {order ⟨(order.symm v).val + 1, by omega⟩}) -
    (f (prefSet order ((order.symm v).val + 1)) -
      f {order ⟨(order.symm v).val, (order.symm v).isLt⟩})
  else 0

/-- The weight at an ordered vertex below the last position. -/
private theorem adjWeight_at {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (k : Fin (n + 2)) (hk : k.val < n + 1) :
    adjWeight f order (order k) =
      (f (prefSet order (k.val + 1 + 1)) - f {order ⟨k.val + 1, by omega⟩}) -
      (f (prefSet order (k.val + 1)) - f {order k}) := by
  have hk' : (order.symm (order k)).val < n + 1 := by
    rw [Equiv.symm_apply_apply]
    exact hk
  have hmain : adjWeight f order (order k) =
      (f (prefSet order ((order.symm (order k)).val + 1 + 1)) -
        f {order ⟨(order.symm (order k)).val + 1, by omega⟩}) -
      (f (prefSet order ((order.symm (order k)).val + 1)) -
        f {order ⟨(order.symm (order k)).val, (order.symm (order k)).isLt⟩}) := by
    unfold adjWeight
    rw [dite_eq_left hk']
  simpa only [Equiv.symm_apply_apply, order_mk_val] using hmain

/-- The weight of a strict prefix telescopes to the next ordering score. -/
private theorem telescope_nat {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (m : ℕ) (hm : m ≤ n + 1) :
    ∑ v ∈ prefSet order m, adjWeight f order v =
      f (prefSet order (m + 1)) - f {order ⟨m, by omega⟩} := by
  induction m with
  | zero =>
    rw [prefSet_zero, sum_empty]
    have h1 : (1 : ℕ) = 0 + 1 := rfl
    rw [h1, prefSet_succ _ _ (by omega : (0 : ℕ) < n + 2), prefSet_zero, insert_empty]
    exact (sub_self _).symm
  | succ m ih =>
    have hm' : m ≤ n + 1 := by omega
    have hm2 : m < n + 2 := by omega
    have hm1 : m < n + 1 := by omega
    have hmv : (⟨m, hm2⟩ : Fin (n + 2)).val = m := rfl
    rw [prefSet_succ _ _ hm2]
    have hnot : order (⟨m, hm2⟩ : Fin (n + 2)) ∉ prefSet order m := by
      rw [mem_prefSet_symm, Equiv.symm_apply_apply, hmv]
      omega
    rw [sum_insert hnot, ih hm']
    have hw := adjWeight_at f order (⟨m, hm2⟩ : Fin (n + 2))
      (by omega : (⟨m, hm2⟩ : Fin (n + 2)).val < n + 1)
    linarith [hw]

/-- The weight of a strict prefix, stated with inclusive prefixes. -/
private theorem telescope_fin {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (k : Fin (n + 2)) :
    ∑ v ∈ prefSet order k.val, adjWeight f order v =
      f (inclSet order k) - f {order k} := by
  have hk2 := k.isLt
  have h := telescope_nat f order k.val (by omega)
  rw [← inclSet_eq_prefSet_succ, order_mk_val] at h
  exact h

/-- Slack of a set at a position: the score of adding the set to the vertex minus the
additive vertex weight of the set. -/
private def slack {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (i : Fin (n + 2)) (A : Finset V) : ℝ :=
  f (insert (order i) A) - f {order i} - ∑ v ∈ A, adjWeight f order v

/-- The slack of an inclusive prefix below the position is nonnegative by the greedy rule:
the weight of the prefix is the next score by telescoping, and the greedy choice minimizes
scores among the remaining vertices. -/
private theorem slack_incl_nonneg {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) {i j : Fin (n + 2)} (hji : j.val < i.val)
    (hma : ∀ p q : Fin (n + 2), p ≤ q →
      let P := (univ.filter (· < p)).image order
      f (insert (order p) P) - f {order p} ≤ f (insert (order q) P) - f {order q}) :
    0 ≤ slack f order i (inclSet order j) := by
  have hi2 := i.isLt
  have hj2 : j.val + 1 < n + 2 := by omega
  have hle : (⟨j.val + 1, hj2⟩ : Fin (n + 2)) ≤ i := by
    rw [Fin.le_def]
    change j.val + 1 ≤ i.val
    omega
  have h := hma ⟨j.val + 1, hj2⟩ i hle
  dsimp only at h
  rw [ma_prefix_eq] at h
  have hjv : (⟨j.val + 1, hj2⟩ : Fin (n + 2)).val = j.val + 1 := rfl
  have hpeq : prefSet order (⟨j.val + 1, hj2⟩ : Fin (n + 2)).val = inclSet order j := by
    rw [hjv, ← inclSet_eq_prefSet_succ]
  rw [hpeq] at h
  have hins : insert (order (⟨j.val + 1, hj2⟩ : Fin (n + 2))) (inclSet order j) =
      prefSet order (j.val + 1 + 1) := by
    have hs := prefSet_succ order (j.val + 1) (by omega : j.val + 1 < n + 2)
    rw [← inclSet_eq_prefSet_succ] at hs
    rw [hs]
  rw [hins] at h
  have htele : ∑ v ∈ inclSet order j, adjWeight f order v =
      f (prefSet order (j.val + 1 + 1)) - f {order ⟨j.val + 1, hj2⟩} := by
    have h2 := telescope_nat f order (j.val + 1) (by omega : j.val + 1 ≤ n + 1)
    rw [← inclSet_eq_prefSet_succ] at h2
    exact h2
  unfold slack
  linarith [h, htele]

/-- Slack is nonnegative below each position, by induction along the ordering. For a
nonempty set, split off its last vertex and combine the induction hypothesis, the greedy
rule on the inclusive prefix, and submodularity. -/
private theorem slack_nonneg_aux {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V)
    (hsub : IsSubmodular f)
    (hma : ∀ p q : Fin (n + 2), p ≤ q →
      let P := (univ.filter (· < p)).image order
      f (insert (order p) P) - f {order p} ≤ f (insert (order q) P) - f {order q}) :
    ∀ (m : ℕ) (i : Fin (n + 2)), i.val < m →
    ∀ (A : Finset V), A ⊆ prefSet order i.val → 0 ≤ slack f order i A := by
  intro m
  induction m with
  | zero =>
    intro i hi A hA
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi A hA
    by_cases hA0 : A = ∅
    · subst hA0
      simp only [slack, insert_empty, sum_empty, sub_self, le_refl]
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
      have hSne : (A.image order.symm).Nonempty := hne.image _
      have hjmem : (A.image order.symm).max' hSne ∈ A.image order.symm :=
        Finset.max'_mem _ _
      rw [mem_image] at hjmem
      obtain ⟨a0, ha0A, ha0j⟩ := hjmem
      set j := (A.image order.symm).max' hSne with hjdef
      have hle : ∀ a ∈ A, (order.symm a).val ≤ j.val := by
        intro a ha
        have hmem : order.symm a ∈ A.image order.symm := mem_image_of_mem _ ha
        have hle' : order.symm a ≤ (A.image order.symm).max' hSne := Finset.le_max' _ _ hmem
        have hlej : order.symm a ≤ j := hle'
        exact Fin.le_def.mp hlej
      have hji : j.val < i.val := by
        have hmem : a0 ∈ prefSet order i.val := hA ha0A
        rw [mem_prefSet_symm, ha0j] at hmem
        exact hmem
      have hja : order j ∈ A := by
        have h4 : order (order.symm a0) = order j := congrArg order ha0j
        rw [Equiv.apply_symm_apply] at h4
        rw [← h4]
        exact ha0A
      have hAsub : A ⊆ inclSet order j := by
        intro a ha
        have ha' : a = order (order.symm a) := (Equiv.apply_symm_apply order a).symm
        rw [ha', mem_inclSet]
        exact hle a ha
      have hAsub' : A \ {order j} ⊆ prefSet order j.val := by
        intro a ha
        rw [mem_sdiff, mem_singleton] at ha
        rw [mem_prefSet_symm]
        have h1 := hle a ha.1
        have h2 : (order.symm a).val ≠ j.val := by
          intro hcon
          apply ha.2
          have h3 : order.symm a = j := fin_eq_of_val_eq hcon
          have h4 : order (order.symm a) = order j := congrArg order h3
          rw [Equiv.apply_symm_apply] at h4
          exact h4
        omega
      have hiLt := i.isLt
      have hr1 : 0 ≤ slack f order j (A \ {order j}) :=
        ih j (by omega) (A \ {order j}) hAsub'
      have hr2 : 0 ≤ slack f order i (inclSet order j) :=
        slack_incl_nonneg f order hji hma
      have hnotmem : order i ∉ inclSet order j := by
        rw [mem_inclSet]
        omega
      have hdr : 0 ≤ f (insert (order i) A) - f A - f (insert (order i) (inclSet order j)) +
          f (inclSet order j) := by
        have h := hsub A (inclSet order j) (order i) hAsub hnotmem
        linarith [h]
      have hdecomp : slack f order i A = slack f order j (A \ {order j}) +
          slack f order i (inclSet order j) +
          (f (insert (order i) A) - f A - f (insert (order i) (inclSet order j)) +
            f (inclSet order j)) := by
        have hins : insert (order j) (A \ {order j}) = A := by
          rw [sdiff_singleton_eq_erase, insert_erase hja]
        have hwA : ∑ v ∈ A, adjWeight f order v =
            (∑ v ∈ A \ {order j}, adjWeight f order v) + adjWeight f order (order j) := by
          have h : (∑ v ∈ A \ {order j}, adjWeight f order v) +
              (∑ v ∈ {order j}, adjWeight f order v) = ∑ v ∈ A, adjWeight f order v :=
            sum_sdiff (singleton_subset_iff.mpr hja)
          rw [sum_singleton] at h
          linarith [h]
        have hwV : ∑ v ∈ inclSet order j, adjWeight f order v =
            adjWeight f order (order j) + ∑ v ∈ prefSet order j.val, adjWeight f order v := by
          have hnpj : order j ∉ prefSet order j.val := by
            rw [mem_prefSet_symm, Equiv.symm_apply_apply]
            omega
          rw [inclSet, sum_insert hnpj]
        have htele := telescope_fin f order j
        have hinsf : f (insert (order j) (A \ {order j})) = f A := congrArg f hins
        simp only [slack]
        linarith [hinsf, hwA, hwV, htele]
      linarith [hr1, hr2, hdr, hdecomp]

/-- Slack is nonnegative below each position. -/
private theorem slack_nonneg {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V)
    (hsub : IsSubmodular f)
    (hma : ∀ p q : Fin (n + 2), p ≤ q →
      let P := (univ.filter (· < p)).image order
      f (insert (order p) P) - f {order p} ≤ f (insert (order q) P) - f {order q})
    (i : Fin (n + 2)) (A : Finset V) (hA : A ⊆ prefSet order i.val) :
    0 ≤ slack f order i A :=
  slack_nonneg_aux f order hsub hma (i.val + 1) i (Nat.lt_succ_self _) A hA

/-- The value of the penultimate position. -/
private theorem last_castSucc_val {n : ℕ} : ((Fin.last n).castSucc : Fin (n + 2)).val = n := by
  rw [Fin.val_castSucc, Fin.val_last]

/-- The value of the last position. -/
private theorem last_val {n : ℕ} : (Fin.last (n + 1) : Fin (n + 2)).val = n + 1 :=
  Fin.val_last _

/-- Every vertex is in the prefix before the penultimate position or is one of the last
two vertices. -/
private theorem mem_or_eq_pendent {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (s t : V)
    (hs : s = order (Fin.last n).castSucc) (ht : t = order (Fin.last (n + 1))) (v : V) :
    v ∈ prefSet order n ∨ v = s ∨ v = t := by
  have hk2 := (order.symm v).isLt
  have htri : (order.symm v).val < n ∨ (order.symm v).val = n ∨ (order.symm v).val = n + 1 := by
    omega
  rcases htri with h | h | h
  · left
    rw [mem_prefSet_symm]
    exact h
  · right
    left
    have hkv : order.symm v = (Fin.last n).castSucc := by
      apply fin_eq_of_val_eq
      rw [h, last_castSucc_val]
    have hv : v = order (Fin.last n).castSucc := by
      have h4 : order (order.symm v) = order (Fin.last n).castSucc := congrArg order hkv
      rw [Equiv.apply_symm_apply] at h4
      exact h4
    rw [hv, ← hs]
  · right
    right
    have hkv : order.symm v = Fin.last (n + 1) := by
      apply fin_eq_of_val_eq
      rw [h, last_val]
    have hv : v = order (Fin.last (n + 1)) := by
      have h4 : order (order.symm v) = order (Fin.last (n + 1)) := congrArg order hkv
      rw [Equiv.apply_symm_apply] at h4
      exact h4
    rw [hv, ← ht]

/-- The last two vertices are distinct. -/
private theorem pendent_ne {V : Type*} {n : ℕ}
    (order : Fin (n + 2) ≃ V) (s t : V)
    (hs : s = order (Fin.last n).castSucc) (ht : t = order (Fin.last (n + 1))) : s ≠ t := by
  intro hcon
  have h1 : order.symm s = order.symm t := congrArg order.symm hcon
  rw [hs, ht, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  have h2 := congrArg Fin.val h1
  rw [last_castSucc_val, last_val] at h2
  omega

/-- The last vertex is not in the prefix before the penultimate position. -/
private theorem tpos_not_mem {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin (n + 2) ≃ V) (t : V) (ht : t = order (Fin.last (n + 1))) :
    t ∉ prefSet order n := by
  rw [ht, mem_prefSet, last_val]
  omega

/-- **Maximum adjacency orderings produce pendent pairs.** On a finite vertex set with at
least two elements, let `f` be a symmetric submodular real set function and `order` an ordering
of all vertices. If each successive vertex minimizes
`f (prefix ∪ {v}) - f {v}` among the remaining vertices, its penultimate and last vertices
`pendent.1` and `pendent.2` are distinct and form a pendent pair: `{pendent.2}` minimizes `f`
over all subsets containing `pendent.2` and excluding `pendent.1`.

The hypothesis `IsMaximumAdjacencyOrdering` includes symmetry, the existing `IsSubmodular`
predicate, the greedy comparisons, and the identification of the final pair. The equivalence
`Fin (n + 2) ≃ V` expresses finiteness and the lower bound of two vertices. The first vertex
is arbitrary and ties are allowed; no normalization or nonnegativity of `f` is required.

For an undirected graph with symmetric nonnegative real edge weights `w`, specialize to
`f = MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.cutCapacity w`.
By `isMaximumAdjacencyOrdering_cutCapacity_iff`, the greedy comparisons then say that each
vertex maximizes total edge weight to the prefix. The last singleton is a minimum cut
separating the final two vertices.

Sources: M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4)
(1997), 585–591, §2; M. Queyranne, "Minimizing Symmetric Submodular Functions",
Mathematical Programming 82 (1998), 3–12, pendent-pair subroutine. -/
public theorem isMaximumAdjacencyOrdering_pendentPair
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Finset V → ℝ) (order : Fin (n + 2) ≃ V) (pendent : V × V)
    (hMA : IsMaximumAdjacencyOrdering f order pendent) :
    pendent.1 ≠ pendent.2 ∧
      ∀ S : Finset V, pendent.2 ∈ S → pendent.1 ∉ S → f {pendent.2} ≤ f S
    := by
  obtain ⟨hsymm, hsub, hpair, hma⟩ := hMA
  subst hpair
  set s := order (Fin.last n).castSucc with hs
  set t := order (Fin.last (n + 1)) with ht
  change s ≠ t ∧ ∀ S : Finset V, t ∈ S → s ∉ S → f {t} ≤ f S
  have hst : s ≠ t := pendent_ne order s t hs ht
  have htP : t ∉ prefSet order n := tpos_not_mem order t ht
  have hcompl2 : univ \ insert s (prefSet order n) = {t} := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      rcases mem_or_eq_pendent order s t hs ht x with hP | hs' | ht'
      · exact absurd (Or.inr hP) h
      · exact absurd (Or.inl hs') h
      · exact ht'
    · intro heq
      subst heq
      intro hcon
      rcases hcon with hcon | hcon
      · exact hst hcon.symm
      · exact htP hcon
  refine ⟨hst, fun S htX hsX => ?_⟩
  have hinsX : insert t (S.erase t) = S := insert_erase htX
  have hsub_n : S.erase t ⊆ prefSet order n := by
    intro a ha
    rw [mem_erase] at ha
    rcases mem_or_eq_pendent order s t hs ht a with h | h | h
    · exact h
    · subst h
      exact absurd ha.2 hsX
    · exact absurd h ha.1
  have hsub_np1 : S.erase t ⊆ prefSet order (n + 1) := by
    intro a ha
    have h2 := hsub_n ha
    rw [mem_prefSet_symm] at h2 ⊢
    omega
  have hsub_np1' : S.erase t ⊆ prefSet order (Fin.last (n + 1)).val := by
    rw [last_val]
    exact hsub_np1
  have hrs' : prefSet order n \ S.erase t ⊆ prefSet order ((Fin.last n).castSucc).val := by
    rw [last_castSucc_val]
    exact sdiff_subset
  have rt := slack_nonneg f order hsub hma (Fin.last (n + 1)) (S.erase t) hsub_np1'
  have rs := slack_nonneg f order hsub hma ((Fin.last n).castSucc)
    (prefSet order n \ S.erase t) hrs'
  have hcompl1 : univ \ ((prefSet order n \ S.erase t) ∪ {s}) = S := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_singleton]
    constructor
    · intro h
      by_cases hx : x ∈ S
      · exact hx
      · exfalso
        have hnt : x ≠ t := by
          intro heq
          apply hx
          rw [heq]
          exact htX
        have hnA : x ∉ S.erase t := by
          intro hmem
          exact hx (erase_subset _ _ hmem)
        apply h
        rcases mem_or_eq_pendent order s t hs ht x with hP | hs' | ht'
        · left
          exact ⟨hP, hnA⟩
        · right
          exact hs'
        · exfalso
          exact hnt ht'
    · intro hx hcon
      rcases hcon with ⟨hP, hnA⟩ | hseq
      · by_cases heq : x = t
        · subst heq
          exact htP hP
        · exact hnA (mem_erase.mpr ⟨heq, hx⟩)
      · subst hseq
        exact hsX hx
  have hsym1 : f (insert s (prefSet order n \ S.erase t)) = f S := by
    have e : insert s (prefSet order n \ S.erase t) = (prefSet order n \ S.erase t) ∪ {s} :=
      (union_singleton _ _).symm
    rw [e]
    have e2 : f ((prefSet order n \ S.erase t) ∪ {s}) =
        f (univ \ ((prefSet order n \ S.erase t) ∪ {s})) :=
      hsymm _
    rw [e2, hcompl1]
  have hVs : f (inclSet order ((Fin.last n).castSucc)) = f {t} := by
    have e : inclSet order ((Fin.last n).castSucc) = insert s (prefSet order n) := by
      rw [inclSet, ← hs, last_castSucc_val]
    rw [e]
    have e2 : f (insert s (prefSet order n)) = f (univ \ insert s (prefSet order n)) := hsymm _
    rw [e2, hcompl2]
  have hwP : ∑ v ∈ prefSet order n, adjWeight f order v =
      (∑ v ∈ prefSet order n \ S.erase t, adjWeight f order v) +
      (∑ v ∈ S.erase t, adjWeight f order v) := by
    have h : (∑ v ∈ prefSet order n \ S.erase t, adjWeight f order v) +
        (∑ v ∈ S.erase t, adjWeight f order v) = ∑ v ∈ prefSet order n, adjWeight f order v :=
      sum_sdiff hsub_n
    linarith [h]
  have htele_n : ∑ v ∈ prefSet order n, adjWeight f order v =
      f (inclSet order ((Fin.last n).castSucc)) - f {order ((Fin.last n).castSucc)} := by
    have h2 := telescope_fin f order ((Fin.last n).castSucc)
    rw [last_castSucc_val] at h2
    exact h2
  have hfin : slack f order (Fin.last (n + 1)) (S.erase t) +
      slack f order ((Fin.last n).castSucc) (prefSet order n \ S.erase t) =
      2 * (f S - f {t}) := by
    have e1f : f (insert (order (Fin.last (n + 1))) (S.erase t)) = f S := by
      have e1 : insert (order (Fin.last (n + 1))) (S.erase t) = S := by
        rw [← ht]
        exact hinsX
      exact congrArg f e1
    have e2 : f {order (Fin.last (n + 1))} = f {t} := by
      rw [← ht]
    have e3 : f (insert (order ((Fin.last n).castSucc)) (prefSet order n \ S.erase t)) = f S := by
      rw [← hs]
      exact hsym1
    have e4 : f {order ((Fin.last n).castSucc)} = f {s} := by
      rw [← hs]
    simp only [slack]
    linarith [e1f, e2, e3, e4, hwP, htele_n, hVs]
  linarith [rt, rs, hfin]

end Cslib.Algorithms.Lean.Graph
