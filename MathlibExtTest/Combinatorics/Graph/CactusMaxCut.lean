/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.CactusMaxCut
import MathlibExtTest.Combinatorics.Graph.WeightedCactus
import Mathlib.Tactic

/-! Concrete witnesses with tied light edges, two odd blocks meeting at an articulation,
a bridge, and the two-edge cycle from the existing cactus regression. -/

namespace WeightedCactus.MaxCutTests

open MathlibExtTest.Combinatorics.GraphWeightedCactus Finset

private theorem sum_at_ends {V E : Type*} [Fintype E] (ends : E → V × V) (s : V → Fin 2)
    (w : E → ℝ) : cutWeight (ofEnds ends) w s =
      ∑ e, if s (ends e).1 ≠ s (ends e).2 then w e else 0 := by
  classical
  have edges : (ofEnds ends).edgeSet.toFinite.toFinset = univ := by
    ext e; simp [mem_edgeSet_ofEnds]
  have cross (e : E) : InCut (ofEnds ends) s e ↔ s (ends e).1 ≠ s (ends e).2 :=
    inCut_iff_of_isLink (show (ofEnds ends).IsLink e _ _ from Or.inl rfl)
  simp only [cutWeight, cutEdges, edges, sum_filter, cross]

-- A triangle with weights 1,1,4 admits either light edge as its unique omission.
private def triEnds (e : Fin 3) : Fin 3 × Fin 3 := (e, e+1)
private abbrev tri := ofEnds triEnds
private instance (e : Fin 3) : DecidableRel (tri.IsLink e) := fun x y =>
  inferInstanceAs (Decidable (triEnds e = (x,y) ∨ triEnds e = (y,x)))
private theorem triCycle {C : Set (Fin 3)} (h : IsCycle tri C) : C = Set.univ := by
  obtain ⟨n,v,e,_,he,link,rfl⟩ := h
  have size := Fintype.card_le_of_injective e he; simp only [Fintype.card_fin] at size
  have nz : n ≠ 0 := by
    rintro rfl
    have h0 := link 0; have h1 := link 1
    change tri.IsLink (e 0) (v 0) (v 1) at h0
    change tri.IsLink (e 1) (v 1) (v 0) at h1
    have simple := (by decide : ∀ a b i j : Fin 3, tri.IsLink i a b → tri.IsLink j b a → i = j)
    exact (by decide : (0 : Fin 2) ≠ 1) (he (simple _ _ _ _ h0 h1))
  obtain rfl : n = 1 := by omega
  exact Set.range_eq_univ.mpr ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he,rfl⟩).surjective

private theorem tri_cactus : IsCactus tri := by
  refine ⟨⟨0,trivial⟩, ?_, fun _ _ _ h k _ _ => (triCycle h).trans (triCycle k).symm⟩
  intro a _ b _; by_cases eq : a = b
  · subst b; exact .refl
  · exact .single ((by decide : ∀ a b : Fin 3, a ≠ b → ∃ i, tri.IsLink i a b) a b eq)

private theorem any_tri_edge (C : OddCycle tri) (i : Fin 3) : i ∈ C.val := by
  change i ∈ (C.val : Set _); rw [triCycle C.property.1]; trivial

example (i : Fin 3) : ∃ s, ∀ e : Fin 3, ¬ InCut tri s e ↔ e = i := by
  have cyc : IsCycle tri (Set.univ : Set (Fin 3)) :=
    ⟨1,id,id,Function.injective_id,Function.injective_id, fun _ => Or.inl rfl, Set.range_id⟩
  let C : OddCycle tri := ⟨univ, by simpa using cyc, by decide⟩
  let _ : tri.Loopless := ⟨(by decide : ∀ e v, ¬tri.IsLink e v v)⟩
  obtain ⟨s,ok⟩ := exists_cut_omitting_exactly tri_cactus (fun _ => i) (fun D => any_tri_edge D i)
  refine ⟨s, fun e => (ok _ (mem_edgeSet_ofEnds _ _)).trans ?_⟩
  exact ⟨fun ⟨_,eq⟩ => eq.symm, fun eq => ⟨C,eq.symm⟩⟩

-- Instantiate the weighted optimum theorem itself on 1,1,4. There is just one
-- cycle index, of penalty one: both choices of the light edge give cost five.
example : IsGreatest (Set.range (cutWeight tri (![1,1,4] : Fin 3 → ℝ))) 5 := by
  classical
  let _ : tri.Loopless := ⟨(by decide : ∀ e v, ¬tri.IsLink e v v)⟩
  have cyc : IsCycle tri (Set.univ : Set (Fin 3)) :=
    ⟨1,id,id,Function.injective_id,Function.injective_id, fun _ => Or.inl rfl, Set.range_id⟩
  let C : OddCycle tri := ⟨univ, by simpa using cyc, by decide⟩
  let w : Fin 3 → ℝ := ![1,1,4]
  have unique (D : OddCycle tri) : D = C := Subtype.ext (Finset.eq_univ_of_forall (any_tri_edge D))
  have allCycles : (univ : Finset (OddCycle tri)) = {C} := by ext D; simp [unique D]
  have allEdges : tri.edgeSet.toFinite.toFinset = univ := by
    ext e; simp only [Set.Finite.mem_toFinset, mem_univ, iff_true]; exact mem_edgeSet_ofEnds _ _
  have delta : cyclePenalty w C = 1 := by
    apply le_antisymm (show cyclePenalty w C ≤ w 0 from inf'_le _ (any_tri_edge C 0))
    apply Finset.le_inf'; intro i _; fin_cases i <;> norm_num [w]
  have h := isGreatest_cutWeight tri_cactus w (by intro e _; fin_cases e <;> norm_num [w])
  rw [allEdges, allCycles, sum_singleton, delta] at h
  norm_num [Fin.sum_univ_succ, w] at h; exact h

-- The prescription theorem still gives the promised cut for negative weights. It does
-- not give an optimum: all three edges tie at −1, any one-edge omission scores −2,
-- while assigning every vertex the same color scores zero.
example : cutWeight tri (fun _ => -1) (![0,0,1] : Fin 3 → Fin 2) = -2 ∧
    IsGreatest (Set.range (cutWeight tri (fun _ => -1))) 0 := by
  constructor
  · norm_num [sum_at_ends, triEnds, Fin.sum_univ_succ]
  · refine ⟨⟨fun _ => 0, ?_⟩, ?_⟩
    · simp [sum_at_ends]
    · rintro y ⟨s,rfl⟩
      rw [sum_at_ends]; apply sum_nonpos; intro e _; split <;> norm_num

private def bow : Fin 7 → Fin 6 × Fin 6 := ![(0,1),(1,2),(2,0),(0,3),(3,4),(4,0),(4,5)]
private def weights : Fin 7 → ℕ := ![1,4,5,2,2,8,3]
private def value (s : Fin 6 → Fin 2) : ℕ :=
  ∑ e, if s (bow e).1 ≠ s (bow e).2 then weights e else 0
private def left : Fin 6 → Fin 2 := ![0,0,1,0,1,0]
private def right : Fin 6 → Fin 2 := ![0,0,1,1,1,0]

-- Independent check, directly against all cuts of two triangles with a common vertex
-- and one pendant edge: 25 − 1 − 2 = 22. The second triangle has a tie.
example : IsGreatest (Set.range (cutWeight (ofEnds bow) (fun e => (weights e : ℝ)))) 22 ∧
    (∀ e, left (bow e).1 = left (bow e).2 ↔ e = 0 ∨ e = 3) ∧
    (∀ e, right (bow e).1 = right (bow e).2 ↔ e = 0 ∨ e = 4) := by
  have realValue (s : Fin 6 → Fin 2) :
      cutWeight (ofEnds bow) (fun e => (weights e : ℝ)) s = value s := by
    rw [sum_at_ends]; simp [value]
  refine ⟨⟨⟨left, (realValue left).trans (by exact_mod_cast (by decide : value left = 22))⟩, ?_⟩,
    by decide, by decide⟩
  rintro _ ⟨s,rfl⟩; rw [realValue]; exact_mod_cast (by decide : ∀ t, value t ≤ 22) s

-- Parallel edges stay distinct and form an even cycle; there is no odd-cycle penalty.
example : IsGreatest (Set.range (fun s => (cutEdges twoParallel s).card)) 2 := by
  classical
  have empty : IsEmpty (OddCycle twoParallel) := ⟨fun C => by
    have univ : C.val = Finset.univ := Finset.coe_injective (by
      simpa using twoParallel_eq_univ_of_isCycle C.property.1)
    have odd := C.property.2; rw [univ] at odd; exact (by decide : ¬Odd 2) odd⟩
  have all : twoParallel.edgeSet.toFinite.toFinset = univ := by
    ext e; simp only [Set.Finite.mem_toFinset, mem_univ, iff_true]; exact mem_edgeSet_ofEnds _ _
  have loopless (e v : Fin 2) : ¬ twoParallel.IsLink e v v := by
    rintro (eq | eq) <;> change ((0,1) : Fin 2 × Fin 2) = (v,v) at eq <;> grind
  let _ : twoParallel.Loopless := ⟨loopless⟩
  have h := isGreatest_card_cutEdges twoParallel_isCactus
  rw [all, Fintype.card_eq_zero, Nat.sub_zero] at h; exact h

-- Nonnegativity matters. On the parallel pair, weights −3 and 1 give only the
-- two cut values 0 and −2; cutting all edges is no longer optimal.
example : IsGreatest (Set.range (cutWeight twoParallel (![-3,1] : Fin 2 → ℝ))) 0 := by
  have cost (s : Fin 2 → Fin 2) : cutWeight twoParallel (![-3,1] : Fin 2 → ℝ) s =
      if s 0 = s 1 then 0 else -2 := by
    rw [show twoParallel = ofEnds (fun _ : Fin 2 => ((0,1) : Fin 2 × Fin 2)) from rfl, sum_at_ends]
    by_cases eq : s 0 = s 1 <;> norm_num [eq, Fin.sum_univ_succ]
  refine ⟨⟨fun _ => 0, by rw [cost]; simp⟩, ?_⟩
  rintro _ ⟨s,rfl⟩; rw [cost]; split <;> norm_num

end WeightedCactus.MaxCutTests
