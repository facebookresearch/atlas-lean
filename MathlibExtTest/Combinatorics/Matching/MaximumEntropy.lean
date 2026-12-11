/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Matching.MaximumEntropy
import Mathlib.Tactic.NormNum

open EndpointMapMultigraph InformationTheory

-- Three distinct parallel labels connecting the same two vertices.
private abbrev left : Fin 3 → Bool := fun _ => false
private abbrev right : Fin 3 → Bool := fun _ => true
private abbrev Outcome := {M : Finset (Fin 3) // IsLabelledPerfectMatching left right M}

private def oneEdge (i : Fin 3) : Outcome := ⟨{i}, isLabelledPerfectMatching_iff.mpr fun v => by
  cases v <;> simp [degreeWithin, left, right]⟩

private noncomputable def labels : Fin 3 ≃ Outcome := Equiv.ofBijective oneEdge (by
  constructor
  · intro i j h
    simpa [oneEdge] using congrArg Subtype.val h
  · intro M
    have hc : M.val.card = 1 := by
      simpa [degreeWithin, left, right] using isLabelledPerfectMatching_iff.mp M.property false
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    exact ⟨i, Subtype.ext hi.symm⟩)

private lemma indicator (i e : Fin 3) : labelledEdgeIndicator {i} e = if e = i then 1 else 0 := by
  by_cases he : e = i <;> simp [he]

private lemma marginal_eq_prob (p : PMF Outcome) (e : Fin 3) :
    matchingEdgeMarginals left right p e = (p (oneEdge e)).toReal := by
  classical
  rw [matchingEdgeMarginals, ← labels.sum_comp]
  rw [Finset.sum_eq_single e]
  · change (p (oneEdge e)).toReal * labelledEdgeIndicator {e} e = _
    simp
  · intro i _ hi
    change (p (oneEdge i)).toReal * labelledEdgeIndicator {i} e = 0
    simp [hi.symm]
  · simp

private lemma entropy_at {x : Fin 3 → ℝ} (hx : x ∈ labelledPerfectMatchingPolytope left right) :
    maxMatchingEntropy left right x = ∑ i, Real.negMulLog (x i) := by
  classical
  obtain ⟨p, hmean, hmax⟩ := exists_matchingLaw_entropy_eq_max left right
    (fun _ => Bool.false_ne_true) hx
  rw [← hmax, shannonEntropyNats, ← labels.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Real.negMulLog ((marginal_eq_prob p i).symm.trans (congrFun hmean i))

-- At an extreme point only one matching can occur, so its optimal entropy is zero.
example : maxMatchingEntropy left right (labelledEdgeIndicator {0}) = 0 := by
  change maxMatchingEntropy left right (labelledEdgeIndicator (oneEdge 0).val) = 0
  rw [entropy_at (labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope (oneEdge 0).property)]
  norm_num [Fin.sum_univ_succ, oneEdge, indicator]

-- A boundary point with one zero coordinate need not have zero entropy: the two remaining
-- parallel labels each have marginal 1/2 and the maximum is log 2, in nats.
example : let x : Fin 3 → ℝ := fun e => if e = 2 then 0 else 1 / 2
    maxMatchingEntropy left right x = Real.log 2 := by
  intro x
  have hm (i : Fin 3) := labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope
    (oneEdge i).property
  have hK : Convex ℝ (labelledPerfectMatchingPolytope left right) := by
    rw [labelledPerfectMatchingPolytope_eq_convexHull]; exact convex_convexHull ..
  have mix := hK (hm 0) (hm 1) (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num)
    (by norm_num)
  have he : (1/2 : ℝ) • labelledEdgeIndicator (oneEdge 0).val +
      (1/2 : ℝ) • labelledEdgeIndicator (oneEdge 1).val = x := by
    ext e
    fin_cases e <;> norm_num [x, oneEdge, indicator]
  rw [he] at mix
  rw [entropy_at mix]
  norm_num [x, Fin.sum_univ_succ, Real.negMulLog, Real.log_div]
  ring
