/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorWeights
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorSemantics
import Mathlib.Algebra.BigOperators.Fin

/-! # The disagreement energy of the actual coloring-gadget matrix

Coherent fragments give one phase to every covered pair. The absolute compass weight is
its covering multiplicity, and its majority phase is equality exactly at the reference SNP.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

open Finset SimpleGraph

-- Absolute compass weight counts the covering fragments, even off the graph.
theorem abs_weight_constraintMatrix (width : ℕ) (cs : List PhaseConstraint)
    (hcs : ∀ e ∈ cs, e.left ≠ e.right ∧ e.same = decide (e.left = 0 ∨ e.right = 0))
    (u v : Fin width) (huv : u ≠ v) :
    |weight (constraintMatrix width cs) u v| = (constraintPairCount width cs u v : ℤ) := by
  rw [weight_constraintMatrix width cs hcs u v huv]
  split_ifs
  · exact abs_of_nonneg (Int.natCast_nonneg _)
  · rw [abs_neg]
    exact abs_of_nonneg (Int.natCast_nonneg _)

-- Every actual compass edge has the common phase of its covering constraints.
theorem majorityPhase_constraintMatrix (width : ℕ) (cs : List PhaseConstraint)
    (hcs : ∀ e ∈ cs, e.left ≠ e.right ∧ e.same = decide (e.left = 0 ∨ e.right = 0))
    (u v : Fin width) (hadj : (compassGraph (constraintMatrix width cs)).Adj u v) :
    majorityPhase (constraintMatrix width cs) u v = some (decide (u.val = 0 ∨ v.val = 0)) := by
  have hn : constraintPairCount width cs u v ≠ 0 :=
    Nat.ne_of_gt (constraintPairCount_pos_of_adj width cs u v hadj)
  have hn' : (constraintPairCount width cs u v : ℤ) ≠ 0 := fun h => hn (Int.ofNat.inj h)
  have hpos : 0 < (constraintPairCount width cs u v : ℤ) := by
    have hle := Int.natCast_nonneg (constraintPairCount width cs u v)
    omega
  rw [majorityPhase, weight_constraintMatrix width cs hcs u v hadj.1]
  by_cases href : u.val = 0 ∨ v.val = 0
  · simp only [href, ite_true, hpos, decide_true]
  · have hnegative : -(constraintPairCount width cs u v : ℤ) < 0 := by omega
    have hnotpositive : ¬ 0 < -(constraintPairCount width cs u v : ℤ) := by omega
    simp only [href, ite_false, hnegative, hnotpositive, decide_false, ite_true]

private theorem cost_ite_eq (h : ℕ → Bool) (e : PhaseConstraint) (P : Prop)
    {inst : Decidable P} (hP : P ↔ ¬ e.same = (h e.left == h e.right)) :
    @ite ℤ P inst (1 : ℤ) 0 = (constraintCost h e : ℤ) := by
  unfold constraintCost
  by_cases hp : P
  · have hc : ¬ ((h e.left == h e.right) == e.same) = true := fun hc =>
      hP.mp hp (beq_iff_eq.mp hc).symm
    rw [ite_eq_left hp, ite_eq_right hc, Nat.cast_one]
  · have hs : e.same = (h e.left == h e.right) := by
      by_contra hn
      exact hp (hP.mpr hn)
    have hc : ((h e.left == h e.right) == e.same) = true := beq_iff_eq.mpr hs.symm
    rw [ite_eq_right hp, ite_eq_left hc, Nat.cast_zero]

private theorem sum_filter_eq_sum_fibres {R S : Type*} [Fintype R] [DecidableEq S]
    (E : Finset (Sym2 S)) (Q : Sym2 S → Prop) {instQ : DecidablePred Q}
    (wt : Sym2 S → ℤ) (pair : R → Sym2 S) (hmaps : ∀ r, pair r ∈ E)
    (hcard : ∀ e ∈ E, ((Finset.univ.filter (fun r => pair r = e)).card : ℤ) = wt e) :
    ∑ e ∈ @Finset.filter (Sym2 S) Q instQ E, wt e =
      ∑ r, @ite ℤ (Q (pair r)) (instQ (pair r)) (1 : ℤ) 0 := by
  let _ : DecidablePred Q := instQ
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (fun r (_ : r ∈ Finset.univ) => hmaps r)]
  apply Finset.sum_congr rfl
  intro e he
  have hin : ∀ r ∈ Finset.univ.filter (fun r => pair r = e),
      (if Q (pair r) then (1 : ℤ) else 0) = (if Q e then 1 else 0) := by
    intro r hr
    rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl hin]
  by_cases hq : Q e
  · simp only [hq, ite_true]
    simpa using (hcard e he).symm
  · simp only [hq, ite_false, Finset.sum_const_zero]

-- The existing weighted disagreement energy is exactly the sum of unit fragment costs.
theorem mwerPhasingCost_constraintMatrix (w : ℕ) (cs : List PhaseConstraint)
    (hvalid : ∀ e ∈ cs, e.left < w ∧ e.right < w ∧ e.left ≠ e.right ∧
      e.same = decide (e.left = 0 ∨ e.right = 0)) (h : ℕ → Bool) :
    mwerPhasingCost (constraintMatrix w cs) (fun k : Fin w => h k.val) =
      (constraintListCost h cs : ℤ) := by
  classical
  have hcs : ∀ e ∈ cs, e.left ≠ e.right ∧ e.same = decide (e.left = 0 ∨ e.right = 0) :=
    fun e he => ⟨(hvalid e he).2.2.1, (hvalid e he).2.2.2⟩
  have hmem : ∀ r : Fin (cs.map (constraintRow w)).length,
      cs.get ⟨r.val, by simpa using r.isLt⟩ ∈ cs := fun r => List.get_mem cs _
  obtain ⟨lo, hlo⟩ : ∃ lo : Fin (cs.map (constraintRow w)).length → Fin w,
      ∀ r, (lo r).val = (cs.get ⟨r.val, by simpa using r.isLt⟩).left :=
    ⟨fun r => ⟨_, (hvalid _ (hmem r)).1⟩, fun _ => rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : Fin (cs.map (constraintRow w)).length → Fin w,
      ∀ r, (hi r).val = (cs.get ⟨r.val, by simpa using r.isLt⟩).right :=
    ⟨fun r => ⟨_, (hvalid _ (hmem r)).2.1⟩, fun _ => rfl⟩
  obtain ⟨pair, hpair⟩ : ∃ pair : Fin (cs.map (constraintRow w)).length → Sym2 (Fin w),
      ∀ r, pair r = s(lo r, hi r) := ⟨fun r => s(lo r, hi r), fun _ => rfl⟩
  have hadj : ∀ r, (compassGraph (constraintMatrix w cs)).Adj (lo r) (hi r) := by
    intro r
    have hv := hvalid _ (hmem r)
    refine ⟨fun heq => hv.2.2.1 ((hlo r).symm.trans
      ((congrArg Fin.val heq).trans (hhi r))), r, ?_, ?_⟩
    · simp only [constraintMatrix]
      rw [ite_eq_left (hlo r)]
      exact Option.some_ne_none _
    · simp only [constraintMatrix]
      have hne : ¬ (hi r).val = (cs.get ⟨r.val, by simpa using r.isLt⟩).left := by
        rw [hhi r]
        exact fun h' => hv.2.2.1 h'.symm
      rw [ite_eq_right hne, ite_eq_left (hhi r)]
      exact Option.some_ne_none _
  have hlist : (constraintListCost h cs : ℤ) =
      ∑ r : Fin (cs.map (constraintRow w)).length,
        (constraintCost h (cs.get ⟨r.val, by simpa using r.isLt⟩) : ℤ) := by
    have h1 : constraintListCost h cs = ∑ i : Fin cs.length, constraintCost h (cs.get i) := by
      unfold constraintListCost
      rw [← Fin.sum_ofFn, List.ofFn_comp' cs.get (constraintCost h), List.ofFn_get]
    have h2 : ∑ i : Fin cs.length, constraintCost h (cs.get i) =
        ∑ r : Fin (cs.map (constraintRow w)).length,
          constraintCost h (cs.get ⟨r.val, by simpa using r.isLt⟩) :=
      Fintype.sum_equiv
        { toFun := fun i => ⟨i.val, by simp⟩
          invFun := fun r => ⟨r.val, by simpa using r.isLt⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun r => Fin.ext rfl } _ _ (fun _ => rfl)
    rw [h1, h2, Nat.cast_sum]
  unfold mwerPhasingCost mwerBadEdges
  refine (sum_filter_eq_sum_fibres _ _ _ pair ?_ ?_).trans ?_
  · intro r
    rw [hpair r, SimpleGraph.mem_edgeFinset]
    simpa using hadj r
  · intro e he
    revert he
    refine Sym2.ind (fun u v => ?_) e
    intro he
    have hadj' : (compassGraph (constraintMatrix w cs)).Adj u v := by simpa using he
    have hc : (Finset.univ.filter (fun r => pair r = s(u, v))).card =
        constraintPairCount w cs u v := by
      unfold constraintPairCount
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro r _
      simp only [hpair r, Sym2.eq_iff, Fin.ext_iff, hlo r, hhi r]
    rw [hc]
    exact (abs_weight_constraintMatrix w cs hcs u v hadj'.1).symm
  · rw [hlist]
    apply Finset.sum_congr rfl
    intro r _
    apply cost_ite_eq
    rw [hpair r, edgeAgrees_mk,
      majorityPhase_constraintMatrix w cs hcs (lo r) (hi r) (hadj r),
      Option.some.injEq, (hvalid _ (hmem r)).2.2.2, ← hlo r, ← hhi r]

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
