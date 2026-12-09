/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.LOVOStructuralAlignment

/-!
# Tests for LOVO structural alignment

One displaced atom on either side exercises the real match score. Two consecutive gaps of the
same kind cost one opening. A tied minimum tests all active gradients, and a two-branch trace
with bounded smooth scores distinguishes strict ascent from finite switching.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.LOVOStructuralAlignment

open Domains.Biology.Bioinformatics.LOVOStructuralAlignment
open Domains.Biology.ComputationalBiology.ProteinStructuralAlignment
open MathlibExt.Analysis.Optimization.LowOrderValue
open Filter Topology

-- At distance 1 the optimal match has a nonintegral score; rounding would change the optimum.
example : structalDP [0] [EuclideanSpace.single 0 1] id = 62720 / 3761 := by
  change max (max (pairScore (dist (0 : Position) (EuclideanSpace.single 0 1)) + 0)
    (-10 + (-10 + 0))) (-10 + (-10 + 0)) = _
  norm_num [pairScore, dist_zero_left]

-- The empty-side boundary charges one gap run, not two gap columns.
example : structalDP [0, 0] [] id = -10 := by
  change (-10 : ℝ) + (0 + 0) = -10
  norm_num

-- At a perfect match the pair distance vanishes, but the squared-distance score stays smooth.
example (n : WithTop ℕ∞) (A : Correspondence 1 1) :
    let f := dpScores [0] [0] (fun t : Position => AffineIsometryEquiv.constVAdd ℝ Position t) A
    ContDiff ℝ n f ∧ Continuous f := by
  have h : ∀ q : Position, ContDiff ℝ n fun t : Position =>
      AffineIsometryEquiv.constVAdd ℝ Position t q := fun q =>
    (contDiff_id.add (contDiff_const (c := q)))
  have hs := contDiff_dpScores [0] [0] h A
  exact ⟨hs, hs.continuous⟩

private def bowl (i : Bool) (x : ℝ) : ℝ := if i then x ^ 2 else 2 * x ^ 2

private theorem bowl_active (i : Bool) : i ∈ activeMin bowl 0 := by
  apply mem_activeMin_iff.mpr
  intro j
  cases i <;> cases j <;> norm_num [bowl]

example : (∀ i : Bool, gradient (bowl i) 0 = 0) ∧
    IsClarkeStationary (lovoMin bowl) 0 := by
  have hm : IsLocalMin (lovoMin bowl) 0 := by
    apply Eventually.of_forall
    intro y
    obtain ⟨j, hj⟩ := exists_mem_activeMin bowl y
    rw [← (show bowl true 0 = lovoMin bowl 0 from bowl_active true),
      ← (show bowl j y = lovoMin bowl y from hj)]
    rw [show bowl true 0 = 0 by norm_num [bowl]]
    cases j
    · exact mul_nonneg (by norm_num) (sq_nonneg y)
    · exact sq_nonneg y
  have hd (i : Bool) : DifferentiableAt ℝ (bowl i) 0 := by
    cases i
    · change DifferentiableAt ℝ (fun x : ℝ => 2 * x ^ 2) 0
      fun_prop
    · change DifferentiableAt ℝ (fun x : ℝ => x ^ 2) 0
      fun_prop
  obtain ⟨hz, hcrit⟩ := critical_of_localMin hm (fun i _ => hd i)
  exact ⟨fun i => hz i (bowl_active i), (stationary_of_critical hcrit).1⟩

-- A maximum of two smooth branches with opposite slopes is not a local maximum at the tie.
example : ¬ IsMaxCritical (fun i : Bool => if i then (fun x : ℝ => x) else fun x => -x) 0 := by
  rintro ⟨i, -, hi⟩
  cases i
  · have h := (hasDerivAt_id (0 : ℝ)).fun_neg.unique hi.hasDerivAt
    norm_num at h
  · have h := (hasDerivAt_id (0 : ℝ)).unique hi.hasDerivAt
    norm_num at h

-- Two exact displacement updates attain the cardinality bound. The first improves the false
-- branch from 0 to 1. At that new displacement the true branch scores 2 and can improve to 3.
private def fittedScore (i : Bool) (k : ℕ) : ℝ :=
  if i then (if k = 0 then -1 else if k = 1 then 2 else 3) else if k = 0 then 0 else 1

example : let pick := fun k : ℕ => decide (k ≠ 0)
    Function.Injective (fun k : Fin 2 => pick k) ∧ 2 ≤ Fintype.card Bool := by
  intro pick
  apply exact_ascent_bound (f := fittedScore) (x := id) (ν := pick) 2
  · intro k hk
    apply mem_activeMax_iff.mpr
    intro i
    interval_cases k <;> cases i <;> norm_num [pick, fittedScore]
  · intro k hk
    interval_cases k <;> norm_num [pick, fittedScore]
  · intro k hk y
    interval_cases k <;> by_cases hy : y = 0 <;> by_cases hy' : y = 1 <;>
      norm_num [pick, fittedScore, hy, hy']

private def turn : ℕ → Bool
  | 0 => false
  | n + 1 => !(turn n)

private noncomputable def distances (k : ℕ) (i : Bool) : ℝ :=
  1 / (2 * (k : ℝ) + if i = turn k then 2 else 1)

private noncomputable def score (i : Bool) (x : Bool → ℝ) : ℝ := pairScore (x i)

example (i : Bool) (n : WithTop ℕ∞) : ContDiff ℝ n (score i) ∧
    ∀ x, score i x ∈ Set.Icc 0 20 := by
  refine ⟨?_, fun x => ⟨(pairScore_pos _).le, pairScore_le_twenty _⟩⟩
  unfold score pairScore
  apply contDiff_const.div
  · fun_prop (disch := norm_num)
  · intro x; positivity

private theorem distances_pos (k : ℕ) (i : Bool) : 0 < distances k i := by
  unfold distances
  split <;> positivity

private theorem distances_drop (k : ℕ) (i : Bool) : distances (k + 1) i < distances k i := by
  unfold distances
  apply one_div_lt_one_div_of_lt
  · split <;> positivity
  · push_cast; split <;> split <;> linarith

private theorem unique_active (k : ℕ) : activeMax score (distances k) = {turn k} := by
  ext i
  simp only [Set.mem_singleton_iff, mem_activeMax_iff]
  constructor
  · contrapose!
    intro h
    refine ⟨turn k, pairScore_lt_pairScore (distances_pos _ _).le ?_⟩
    simp only [distances, h, ite_true, ite_false]
    apply one_div_lt_one_div_of_lt <;> first | positivity | linarith
  · rintro rfl j
    by_cases h : j = turn k
    · subst j; rfl
    · apply pairScore_le_pairScore (distances_pos _ _).le
      simp only [distances, h, ite_true, ite_false]
      apply one_div_le_one_div_of_le <;> first | positivity | linarith

-- Even the unique active branch can switch at every step of a strict two-step ascent.
example : IsTwoStepAscent score distances turn ∧
    (∀ k, activeMax score (distances k) = {turn k}) ∧ (∀ k, turn (k + 1) ≠ turn k) := by
  refine ⟨fun k => ⟨?_, pairScore_lt_pairScore (distances_pos _ _).le (distances_drop k _)⟩,
    unique_active, ?_⟩
  · rw [unique_active]; rfl
  · intro k; simp [turn]

end DomainsTest.Biology.Bioinformatics.LOVOStructuralAlignment
