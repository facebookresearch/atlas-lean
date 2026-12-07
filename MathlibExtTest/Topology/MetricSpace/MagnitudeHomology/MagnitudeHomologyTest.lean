/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.MagnitudeHomology.Circle

/-! Tests of the magnitude differential and circle homology. -/

open CategoryTheory Metric

private def straight : ProperChain ℝ 2 2 :=
  ⟨![0, 1, 2], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [chainLength, Fin.sum_univ_two, Real.dist_eq]⟩

private def straightFace : ProperChain ℝ 1 2 :=
  ⟨![0, 2], by
    constructor
    · intro i
      fin_cases i
      norm_num
    · norm_num [chainLength, Fin.sum_univ_one, Real.dist_eq]⟩

private theorem straight_smooth :
    IsStrictlyBetween (straight.val 0) (straight.val 1) (straight.val 2) := by
  change IsStrictlyBetween (0 : ℝ) 1 2
  norm_num [IsStrictlyBetween, Real.dist_eq]

private theorem straight_boundary :
    (magnitudeComplex ℝ 2).d 2 1 (Finsupp.single straight 1) = -Finsupp.single straightFace 1 := by
  rw [magnitudeComplex_d_single]
  have hface : straight.delete (0 : Fin 1) straight_smooth = straightFace := by
    apply Subtype.ext
    rw [ProperChain.delete_val]
    funext i
    fin_cases i <;> rfl
  simp [straight_smooth, hface]
  rfl

-- Deleting the middle of (0, 1, 2) gives coefficient -1 on (0, 2).
private theorem differential_ne_zero : (magnitudeComplex ℝ 2).d 2 1 ≠ 0 := by
  intro h
  have hz := congrArg (fun f : (magnitudeComplex ℝ 2).X 2 ⟶ (magnitudeComplex ℝ 2).X 1 =>
    f (Finsupp.single straight 1)) h
  rw [straight_boundary] at hz
  have hz' : (-Finsupp.single straightFace 1 : ProperChain ℝ 1 2 →₀ ℤ) = 0 := by
    exact hz
  simpa using congrArg (fun z : ProperChain ℝ 1 2 →₀ ℤ => z straightFace) hz'

-- There are no interior vertices of a 1-chain.
private theorem degree_one_boundary : magnitudeBoundary ℝ 2 0 (Finsupp.single straightFace 1) = 0 := by
  have h := magnitudeComplex_d_single straightFace
  rw [magnitudeComplex_d] at h
  change magnitudeBoundary ℝ 2 0 (Finsupp.single straightFace 1) = _ at h
  simpa only [Fin.sum_univ_zero] using h

private def turn : ProperChain ℝ 2 2 :=
  ⟨![0, 1, 0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [chainLength, Fin.sum_univ_two, Real.dist_eq]⟩

-- The middle of (0, 1, 0) is singular even though both edges have positive length.
private theorem singular_boundary : (magnitudeComplex ℝ 2).d 2 1 (Finsupp.single turn 1) = 0 := by
  have hn : ¬IsStrictlyBetween (turn.val 0) (turn.val 1) (turn.val 2) := by
    change ¬IsStrictlyBetween (0 : ℝ) 1 0
    norm_num [IsStrictlyBetween, Real.dist_eq]
  rw [magnitudeComplex_d_single]
  simp [hn]
  rfl

-- The consecutive differentials of the length-two real complex compose to zero.
private theorem differential_squared : (magnitudeComplex ℝ 2).d 2 1 ≫ (magnitudeComplex ℝ 2).d 1 0 = 0 :=
  (magnitudeComplex ℝ 2).d_comp_d 2 1 0

-- The length-zero layer has a point in degree zero, but none in degree one on a singleton.
private theorem singleton_degree_zero (x : PUnit.{1}) : Nonempty (ProperChain PUnit.{1} 0 0) :=
  ⟨⟨fun _ => x, by simp [chainLength]⟩⟩

private theorem singleton_degree_one : IsEmpty (ProperChain PUnit.{1} 1 0) :=
  ⟨fun x => x.property.1 0 (Subsingleton.elim _ _)⟩

private theorem circle_homology (r : ℝ) (hr : 0 < r) (ℓ : ℝ) :
    Subsingleton (magnitudeHomology (AddCircle (2 * Real.pi * r)) 3 ℓ) :=
  subsingleton_magnitudeHomology_addCircle_three r hr ℓ

-- At the same length, degree three has a basis chain and its homology vanishes.
private theorem circle_chains_and_homology (r : ℝ) (hr : 0 < r) :
    Nontrivial ((magnitudeComplex (AddCircle (2 * Real.pi * r)) (3 * (Real.pi * r))).X 3) ∧
      Subsingleton (magnitudeHomology (AddCircle (2 * Real.pi * r)) 3 (3 * (Real.pi * r))) := by
  let p : ℝ := 2 * Real.pi * r
  let a : AddCircle p := 0
  let b : AddCircle p := (Real.pi * r : ℝ)
  have hrπ : 0 < Real.pi * r := mul_pos Real.pi_pos hr
  have hp : 0 < p := mul_pos (mul_pos zero_lt_two Real.pi_pos) hr
  have hd : dist a b = Real.pi * r := by
    rw [dist_eq_norm]
    change ‖(0 : AddCircle p) - (Real.pi * r : ℝ)‖ = Real.pi * r
    rw [zero_sub, norm_neg, (AddCircle.norm_coe_eq_abs_iff p hp.ne').2, abs_of_pos hrπ]
    rw [abs_of_pos hrπ, abs_of_pos hp]
    dsimp [p]
    linarith
  have hab : a ≠ b := by
    exact dist_pos.mp (hd.symm ▸ hrπ)
  let x : ProperChain (AddCircle p) 3 (3 * (Real.pi * r)) := ⟨![a, b, a, b], by
    constructor
    · intro i
      fin_cases i
      · exact hab
      · exact hab.symm
      · exact hab
    · simp only [chainLength, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      change dist a b + (dist b a + dist a b) = _
      rw [dist_comm b a, hd]
      ring⟩
  refine ⟨⟨⟨(Finsupp.single x 1 : ProperChain (AddCircle p) 3 _ →₀ ℤ), 0, ?_⟩⟩,
    subsingleton_magnitudeHomology_addCircle_three r hr _⟩
  intro h
  change (Finsupp.single x 1 : ProperChain (AddCircle p) 3 _ →₀ ℤ) = 0 at h
  simpa using congrArg (fun z : ProperChain (AddCircle p) 3 _ →₀ ℤ => z x) h
