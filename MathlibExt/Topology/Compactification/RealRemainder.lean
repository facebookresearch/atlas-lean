/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Compactification.CompactFrontierGerms
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # The two components of the Stone–Čech remainder of the real line -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace

namespace RemainderCuts

local notation "R" => ((range (stoneCechUnit : ℝ → StoneCech ℝ))ᶜ : Set (StoneCech ℝ))
local notation "P" => trace (Ici (0 : ℝ))

private lemma trace_same {A B K : Set ℝ} (a : IsCompact (frontier A)) (b : IsCompact (frontier B))
    (k : IsCompact K) (agree : ∀ x ∉ K, x ∈ A ↔ x ∈ B) : trace A = trace B := by
  have sub {S : Set ℝ} (h : S ⊆ K) :=
    k.of_isClosed_subset isClosed_closure (closure_minimal h k.isClosed)
  exact subset_antisymm ((trace_le _ _ b).mpr (sub fun x hx ↦ by
    by_contra out; exact hx.2 ((agree x out).mp hx.1))) ((trace_le _ _ a).mpr (sub fun x hx ↦ by
    by_contra out; exact hx.2 ((agree x out).mpr hx.1)))

private lemma classify (C : Set R) (c : IsClopen C) : C = ∅ ∨ C = univ ∨ C = P ∨ C = Pᶜ := by
  obtain ⟨e, readout⟩ := representation (X := ℝ)
  let D := e.symm ⟨C, c⟩
  obtain ⟨A, co, rep⟩ := D.prop
  have ta : C = trace A := by
    have eq : D = ⟨_, A, co, rfl⟩ := Subtype.ext rep.symm
    calc C = (e D : Set R) := congrArg SetLike.coe (e.apply_symm_apply ⟨C, c⟩).symm
         _ = _ := eq ▸ readout A co
  obtain ⟨l, lo⟩ := co.bddBelow; obtain ⟨u, hi⟩ := co.bddAbove
  let L := min l 0; let U := max u 0
  have side (S : Set ℝ) (conn : IsPreconnected S) (miss : Disjoint S (frontier A)) :
      S ⊆ A ∨ S ⊆ Aᶜ := by
    have cover := miss.subset_compl_right; rw [compl_frontier_eq_union_interior] at cover
    exact (conn.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_compl_right.mono interior_subset interior_subset) cover).imp
      (fun h ↦ h.trans interior_subset) (fun h ↦ h.trans interior_subset)
  have neg := side (Iio L) isPreconnected_Iio (disjoint_left.mpr fun x h m ↦
    (show x < L from h).not_ge ((min_le_left ..).trans (lo m)))
  have pos := side (Ioi U) isPreconnected_Ioi (disjoint_left.mpr fun x h m ↦
    (show U < x from h).not_ge ((hi m).trans (le_max_left ..)))
  have eu : trace (univ : Set ℝ) = univ := by simp [trace, denseRange_stoneCechUnit.closure_range]
  have ee : trace (∅ : Set ℝ) = ∅ := by simp [trace]
  have cut : IsCompact (frontier (Ici (0 : ℝ))) := by simp
  have nc := ((complementary (Ici (0 : ℝ))).2 cut).2
  have L0 : L ≤ 0 := min_le_right ..; have U0 : 0 ≤ U := le_max_right ..
  have consider {B : Set ℝ} (bc : IsCompact (frontier B))
      (left : ∀ x < L, x ∈ A ↔ x ∈ B) (right : ∀ x > U, x ∈ A ↔ x ∈ B) : C = trace B := by
    rw [ta]; apply trace_same co bc (isCompact_Icc (a := L) (b := U)); intro x outside
    by_cases h : x < L
    · exact left x h
    · exact right x (lt_of_not_ge (fun k ↦ outside ⟨le_of_not_gt h, k⟩))
  rcases neg with n | n <;> rcases pos with p | p
  · exact Or.inr (Or.inl ((consider (B := univ) (by simp) (fun x h ↦ iff_of_true (n h) trivial)
      (fun x h ↦ iff_of_true (p h) trivial)).trans eu))
  · refine Or.inr (Or.inr (Or.inr ((consider (B := (Ici (0 : ℝ))ᶜ) (by simp) ?_ ?_).trans nc)))
    · exact fun x h ↦ iff_of_true (n h) (not_le.mpr (h.trans_le L0))
    · exact fun x h ↦ iff_of_false (p h) (not_not_intro (U0.trans h.le))
  · refine Or.inr (Or.inr (Or.inl (consider cut ?_ ?_)))
    · exact fun x h ↦ iff_of_false (n h) (not_le.mpr (h.trans_le L0))
    · exact fun x h ↦ iff_of_true (p h) (U0.trans h.le)
  · exact Or.inl ((consider (B := ∅) (by simp) (fun x h ↦ iff_of_false (n h) (notMem_empty _))
      (fun x h ↦ iff_of_false (p h) (notMem_empty _))).trans ee)

/-- **The two tail components of the real remainder.**

In the Stone–Čech remainder of the real line the trace of the nonnegative half-line and
its complement are nonempty. They are precisely the connected components: the component
of each point is its own side. The only clopen sets are the empty set, the whole
remainder and those two sides.

Source: Tail component and clopen calculation derived here. D. S. Lipham,
[*Compactification of cut-point spaces*](https://arxiv.org/pdf/1909.10646v1), §1.1, p. 3,
for the distinction between a remainder and its compactification. -/
theorem real_tails : (P).Nonempty ∧ Pᶜ.Nonempty ∧
    (∀ p : R, (p ∈ P → connectedComponent p = P) ∧ (p ∉ P → connectedComponent p = Pᶜ)) ∧
    ∀ C : Set R, IsClopen C → C = ∅ ∨ C = univ ∨ C = P ∨ C = Pᶜ := by
  classical
  have cut : IsCompact (frontier (Ici (0 : ℝ))) := by simp
  obtain ⟨cp, nc⟩ := (complementary _).2 cut
  have non (A : Set ℝ) (h : ¬ IsCompact (closure A)) : (trace A).Nonempty := by
    by_contra! emp; exact h (by
      have c := (trace_le A ∅ (by simp)).mp (by rw [emp]; exact empty_subset _); simpa using c)
  have pos := non (Ici (0 : ℝ)) (by
    rw [isClosed_Ici.closure_eq]; intro c; obtain ⟨u, hu⟩ := c.bddAbove
    have := hu (show max 0 u + 1 ∈ Ici (0 : ℝ) by simp [mem_Ici]; linarith [le_max_left 0 u])
    linarith [le_max_right 0 u])
  have neg : Pᶜ.Nonempty := nc ▸ non (Ici (0 : ℝ))ᶜ (by
    intro c; obtain ⟨l, hl⟩ := c.bddBelow
    have := hl (subset_closure (show min 0 l - 1 ∈ (Ici (0 : ℝ))ᶜ by
      change ¬ 0 ≤ _; linarith [min_le_left 0 l])); linarith [min_le_right 0 l])
  have atom {S : Set R} (cl : IsClopen S) (ss : S = P ∨ S = Pᶜ) : IsPreconnected S := by
    apply cl.isPreconnected_iff.mpr; intro a b ca cb an bn d e
    have ha := classify _ ca; have hb := classify _ cb
    have bounds : a ⊆ S ∧ b ⊆ S := e ▸ ⟨subset_union_left, subset_union_right⟩
    obtain ⟨x, hx⟩ := an; obtain ⟨y, hy⟩ := bn
    obtain ⟨t, ht⟩ := pos; obtain ⟨z, hz⟩ := neg
    have xy := disjoint_left.mp d; grind
  refine ⟨pos, neg, fun p ↦ ?_, classify⟩
  constructor
  · intro mem; exact subset_antisymm (cp.connectedComponent_subset mem)
      ((atom cp (Or.inl rfl)).subset_connectedComponent mem)
  · intro mem; exact subset_antisymm (cp.compl.connectedComponent_subset mem)
      ((atom cp.compl (Or.inr rfl)).subset_connectedComponent mem)

end RemainderCuts
