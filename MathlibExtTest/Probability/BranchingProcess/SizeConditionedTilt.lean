/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SizeConditionedTilt
import MathlibExt.Probability.BranchingProcess.Binary
import Mathlib.Tactic

/-!
# Identifiable and invisible changes to a Galton–Watson law

Two binary offspring laws on opposite sides of criticality have identical finite-size
conditional forest laws. A second example changes the first unobserved degree and is
first distinguishable at the next size. Without any leaves the observations collapse.
-/

noncomputable section

namespace MathlibExtTest.SizeConditionedTilt

open MeasureTheory MathlibExt.Probability.GaltonWatson Set
open scoped ENNReal NNReal

example :
    (∀ k n, sizeConditioned (binaryOffspring (1 / 4)) k n =
      sizeConditioned (binaryOffspring (3 / 4)) k n) ∧
    extinctionProb (binaryOffspring (1 / 4)) = 1 ∧
    extinctionProb (binaryOffspring (3 / 4)) = 1 / 3 := by
  let : IsProbabilityMeasure (binaryOffspring (1 / 4)) :=
    binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
  let : IsProbabilityMeasure (binaryOffspring (3 / 4)) :=
    binaryOffspring_isProbabilityMeasure (by norm_num) (by norm_num)
  refine ⟨fun k n ↦ sizeConditioned_of_tilt _ _ _ _
     (a := 3) (b := 1 / 3) (by norm_num) (by norm_num) ?_,
    extinctionProb_binaryOffspring_of_le (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · intro j _; rcases eq_or_ne j 0 with rfl | h0
    · norm_num [measureReal_def, binaryOffspring_apply_zero]
    rcases eq_or_ne j 2 with rfl | h2
    · norm_num [measureReal_def, binaryOffspring_apply_two]
    · simp [measureReal_def, binaryOffspring_apply_of_ne j h0 h2]
  · rw [extinctionProb_binaryOffspring_of_gt (by norm_num) (by norm_num) (by norm_num)]; norm_num

private def four (r s : ℝ≥0) : Measure ℕ :=
  r • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2) + s • Measure.dirac 3
private abbrev P := four (1 / 4) (1 / 4)
private abbrev Q := four (1 / 8) (5 / 8)
private instance finiteFour (r s : ℝ≥0) : IsFiniteMeasure (four r s) :=
  inferInstanceAs (IsFiniteMeasure (_ • _ + _ • _ : Measure ℕ))
private lemma at_low (r s : ℝ≥0) (j : ℕ) (hj : j ≤ 2) : (four r s).real {j} = r := by
  interval_cases j <;> simp [four, measureReal_def, add_apply, smul_apply]
private lemma at_three (r s : ℝ≥0) : (four r s).real {3} = s := by
  simp [four, measureReal_def, add_apply, smul_apply]

-- An observable cutoff is sharp: sizes up to three cannot see degree three. At size four
-- the star-to-chain odds are one under P but five under Q.
example : (∀ n ≤ 3, sizeConditioned Q 1 n = sizeConditioned P 1 n) ∧
    sizeConditioned Q 1 4 ≠ sizeConditioned P 1 4 := by
  have p0 : 0 < P.real {0} := by rw [at_low _ _ _ (by decide)]; norm_num
  have p1 : 0 < P.real {1} := by rw [at_low _ _ _ (by decide)]; norm_num
  have q0 : 0 < Q.real {0} := by rw [at_low _ _ _ (by decide)]; norm_num
  have q1 : 0 < Q.real {1} := by rw [at_low _ _ _ (by decide)]; norm_num
  constructor
  · intro n hn
    apply sizeConditioned_of_tilt _ _ _ _ (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    intro j hj; have le : j ≤ 2 := by omega
    rw [at_low _ _ _ le, at_low _ _ _ le]; norm_num
  · intro same; have a := (star_chain_odds P p0 p1 3).2; have b := (star_chain_odds Q q0 q1 3).2
    rw [show sizeConditioned Q 1 (3 + 1) = sizeConditioned P 1 (3 + 1) from same] at b
    have contra := a.symm.trans b
    norm_num [P, Q, at_three, at_low _ _ 0 (by decide), at_low _ _ 1 (by decide)] at contra

-- Atoms at one and two have incompatible supports, yet both forbid leaves.
example : (∀ n, sizeConditioned (Measure.dirac 1) 1 n = sizeConditioned (Measure.dirac 2) 1 n) ∧
    ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ j : ℕ,
      (Measure.dirac 1).real {j} = a * b ^ j * (Measure.dirac 2).real {j} := by
  refine ⟨fun n ↦ (sizeConditioned_no_leaves _ (by simp) n).trans
    (sizeConditioned_no_leaves _ (by simp) n).symm, ?_⟩
  rintro ⟨a, b, _, _, h⟩; simpa using h 1

private def evenLaw (r s : ℝ≥0) : Measure ℕ :=
  r • (Measure.dirac 0 + Measure.dirac 4) + s • Measure.dirac 2
private instance (r s : ℝ≥0) : IsFiniteMeasure (evenLaw r s) :=
  inferInstanceAs (IsFiniteMeasure (_ • _ + _ • _ : Measure ℕ))

-- A gap at degree one does not invalidate the converse: doubling the relative weight
-- of degree two while keeping the ratio of the masses at zero and four cannot be a tilt.
example : ¬ ∀ n,
    sizeConditioned (evenLaw (1 / 4) (1 / 2)) 1 n =
      sizeConditioned (evenLaw (1 / 3) (1 / 3)) 1 n := by
  let P := evenLaw (1 / 3) (1 / 3); let Q := evenLaw (1 / 4) (1 / 2)
  have z (r s : ℝ≥0) : (evenLaw r s).real {0} = r := by
    simp [evenLaw, measureReal_def, add_apply, smul_apply]
  have two (r s : ℝ≥0) : (evenLaw r s).real {2} = s := by
    simp [evenLaw, measureReal_def, add_apply, smul_apply]
  have four (r s : ℝ≥0) : (evenLaw r s).real {4} = r := by
    simp [evenLaw, measureReal_def, add_apply, smul_apply]
  intro H
  obtain ⟨a, b, ha, hb, h⟩ :=
    (sizeConditioned_iff P Q (by norm_num [P, z]) (by norm_num [Q, z])).1.mp H
  have h0 := h 0; have h2 := h 2; have h4 := h 4
  norm_num [P, Q, z, two, four] at h0 h2 h4
  have A : a = 3 / 4 := by linarith
  rw [A] at h2 h4; have B : b ^ 2 = 2 := by linarith
  nlinarith only [h4, congrArg (fun x : ℝ ↦ x ^ 2) B]

-- Without unary vertices the three-vertex chain has zero mass, yet the star is possible.
-- Thus the positive reference in the finite-window stars-versus-chains argument matters.
example :
    let p := evenLaw (1 / 3) (1 / 3)
    (Measure.pi fun _ : Fin 3 ↦ p) {chainDegrees 2} = 0 ∧
      0 < (Measure.pi fun _ : Fin 3 ↦ p) {starDegrees 2} := by
  let p := evenLaw (1 / 3) (1 / 3)
  have one : p {1} = 0 := by simp [p, evenLaw, add_apply, smul_apply]
  have zero : 0 < p {0} := by norm_num [p, evenLaw, add_apply, smul_apply]
  have two : 0 < p {2} := by norm_num [p, evenLaw, add_apply, smul_apply]
  change (Measure.pi fun _ : Fin 3 ↦ p) _ = 0 ∧ 0 < (Measure.pi fun _ : Fin 3 ↦ p) _
  rw [Measure.pi_singleton, Measure.pi_singleton]
  constructor
  · apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)); exact one
  · apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      by_cases h : i = 0 <;> simp [starDegrees, h, zero.ne', two.ne']

end MathlibExtTest.SizeConditionedTilt
