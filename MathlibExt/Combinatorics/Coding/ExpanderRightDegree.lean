/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Splitting the right vertices of a bipartite expander

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.1, Lemma 11.2.6, p. 206.
-/

public section

namespace MathlibExt.Combinatorics.Coding.ExpanderRightDegree

open Finset
variable {n m : ℕ} (A : Fin n → Finset (Fin m)) (d : ℕ)

private abbrev fiber (j : Fin m) := univ.filter fun x ↦ j ∈ A x

/-- **Split right vertices.** With chunk size $d>0$, the ordered neighbors of each right vertex
are grouped into consecutive blocks of at most $d$; an isolated vertex has one clone.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.1, Lemma 11.2.6, p. 206, for splitting right vertices; isolated
vertices here retain one copy. -/
abbrev Clones := (j : Fin m) × Fin (((univ.filter fun x ↦ j ∈ A x).card - 1) / d + 1)

private def pos (j : Fin m) (x : Fin n) : ℕ :=
  if h : x ∈ fiber A j then ((fiber A j).orderIsoOfFin rfl |>.symm ⟨x, h⟩).val else 0

/-- **Split adjacency.** At left vertex $x$, each old neighbor $j$ is replaced by the clone
indexed by the quotient of the position of $x$ in $j$'s fiber by $d$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.1, Lemma 11.2.6, p. 206, for redistributing each right vertex’s
incident edges among its copies. -/
@[expose] def splitRow (x : Fin n) : Finset (Clones A d) := (A x).map
  { toFun := fun j ↦
      let s := univ.filter fun y ↦ j ∈ A y
      let i := if h : x ∈ s then ((s.orderIsoOfFin rfl).symm ⟨x, h⟩).val else 0
      ⟨j, ⟨i / d, Nat.lt_succ_of_le (Nat.div_le_div_right (show i ≤ s.card - 1 by
        dsimp only [i]; split_ifs with h
        · have := ((s.orderIsoOfFin rfl).symm ⟨x, h⟩).isLt; omega
        · exact Nat.zero_le _))⟩⟩
    inj' := fun _ _ h ↦ congrArg Sigma.fst h }

private lemma split_degree (hd : 0 < d) (v : Clones A d) :
    #{x | v ∈ splitRow A d x} ≤ d := by
  let s := univ.filter fun x ↦ v ∈ splitRow A d x
  have hx (x : Fin n) (h : x ∈ s) : x ∈ fiber A v.1 ∧ pos A v.1 x / d = v.2.val := by
    obtain ⟨j, hj, he⟩ := mem_map.mp (mem_filter.mp h).2
    subst v; exact ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  let f (x : ↥s) : Fin d := ⟨pos A v.1 x.val % d, Nat.mod_lt _ hd⟩
  suffices Function.Injective f by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f this
  intro x y hxy
  have h₁ := hx x x.prop
  have h₂ := hx y y.prop
  have hpos : pos A v.1 x = pos A v.1 y := by
    calc _ = pos A v.1 x % d + d * (pos A v.1 x / d) := (Nat.mod_add_div ..).symm
         _ = pos A v.1 y % d + d * (pos A v.1 y / d) := by
           rw [h₁.2, h₂.2, show pos A v.1 x % d = pos A v.1 y % d from congrArg Fin.val hxy]
         _ = _ := Nat.mod_add_div ..
  simp only [pos, dite_eq_left h₁.1, dite_eq_left h₂.1] at hpos
  apply Subtype.ext
  exact congrArg (fun t : ↥(fiber A v.1) ↦ t.val)
    ((fiber A v.1).orderIsoOfFin rfl |>.symm.injective (Fin.ext hpos))

private lemma neighbor_le (S : Finset (Fin n)) :
    (S.biUnion A).card ≤ (S.biUnion (splitRow A d)).card := by
  apply card_le_card_of_surjOn Sigma.fst
  intro j hj
  obtain ⟨x, hx, hj⟩ := mem_biUnion.mp hj
  exact ⟨_, mem_biUnion.mpr ⟨x, hx, mem_map.mpr ⟨j, hj, rfl⟩⟩, rfl⟩

/-- **Right-degree regularization.** For $n$ left vertices of common degree $c$ and $m$ right
vertices, the split graph has between $m$ and $2m$ right vertices, left degree $c$, and right
degree at most $d=\lceil nc/m\rceil$. Every left set retains at least its original number of
neighbors. When $m=0$, natural ceiling division gives $d=0$ and both right sides are empty.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.1, Lemma 11.2.6, p. 206, for left-regular bipartite expanders.
The splitting bounds are proved here for every left-regular graph, including empty edge sets. -/
theorem regularize {c : ℕ} (hc : ∀ x, (A x).card = c) :
    let d := (n*c) ⌈/⌉ m
    let B := splitRow A d
    m ≤ Fintype.card (Clones A d) ∧ Fintype.card (Clones A d) ≤ 2*m ∧
      (∀ x, (B x).card = c) ∧ (∀ v, #{x | v ∈ B x} ≤ d) ∧
      ∀ S : Finset (Fin n), (S.biUnion A).card ≤ (S.biUnion B).card := by
  let d := (n*c) ⌈/⌉ m
  have hsum : ∑ j, (fiber A j).card = n*c := by
    simp only [fiber, card_filter]; rw [sum_comm]; simp [hc]
  have hnd : n*c ≤ m*d := by
    by_cases hm : 0 < m
    · exact (ceilDiv_le_iff_le_mul hm).1 (le_refl d)
    · have hm₀ : m = 0 := by omega
      subst m; simpa using hsum.symm.le
  let a (j : Fin m) := ((fiber A j).card - 1) / d
  have hsize : Fintype.card (Clones A d) = (∑ j, a j) + m := by
    simp [Clones, a, sum_add_distrib]
  have ha : ∑ j, a j ≤ m := by
    by_cases hd : d = 0
    · simp [a, hd]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hd)
    rw [sum_mul]
    exact (sum_le_sum fun j _ ↦ (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)).trans
      (hsum.le.trans (by simpa [Nat.mul_comm m d] using hnd))
  refine ⟨by rw [hsize]; omega, by rw [hsize]; omega, fun x ↦ (card_map _).trans (hc x), ?_,
    neighbor_le A d⟩
  intro v
  by_cases hd : d = 0
  · have hempty (j : Fin m) : (fiber A j).card = 0 := by
      have h := single_le_sum (fun (i : Fin m) (_ : i ∈ univ) ↦
        Nat.zero_le (fiber A i).card) (mem_univ j)
      rw [hsum] at h; rw [hd, Nat.mul_zero] at hnd
      exact Nat.eq_zero_of_le_zero (h.trans hnd)
    have hrow (x : Fin n) : A x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro j hj
      have hpos : 0 < (fiber A j).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      exact hpos.ne' (hempty j)
    simp [splitRow, hrow]
  · exact split_degree A d (Nat.pos_of_ne_zero hd) v

end MathlibExt.Combinatorics.Coding.ExpanderRightDegree
