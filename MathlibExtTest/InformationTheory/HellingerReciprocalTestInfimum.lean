/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HellingerReciprocalTestInfimum

open Set
open scoped BigOperators ENNReal
open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf (bhattacharyyaCoeff)

example :
    let S := {z : ℝ | ∃ h : Bool → ℝ, (∀ i, 0 < h i) ∧
      h false + 1/h true = z}
    IsGLB S 0 ∧ 0 ∉ S := by
  classical
  let p : PMF Bool := PMF.pure false
  let q : PMF Bool := PMF.pure true
  have ha : 2 * bhattacharyyaCoeff (fun i => (p i).toReal)
      (fun i => (q i).toReal) = 0 := by
    simp [bhattacharyyaCoeff, p, q, PMF.pure_apply]
  have hc (h : Bool → ℝ) :
      (∑ i, ((p i).toReal*h i + (q i).toReal/h i)) = h false + 1/h true := by
    simp [p, q, PMF.pure_apply, add_comm]
  have hne : p.support ≠ q.support := by
    intro e
    have ht : false ∈ p.support := by simp [p]
    rw [e] at ht
    simp [q] at ht
  obtain ⟨hglb, hatt⟩ := InformationTheory.hellinger_reciprocal_test_infimum p q
  dsimp only at hglb hatt ⊢
  rw [ha] at hglb hatt
  simp only [hc] at hglb hatt
  exact ⟨hglb, fun h => hne (hatt.mp h)⟩
