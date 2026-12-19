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

-- Probability mass functions with prescribed real masses.
private noncomputable def pmfOf {α : Type*} [Fintype α] (v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) : PMF α :=
  PMF.ofFintype (fun i => ENNReal.ofReal (v i))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hv i, hs, ENNReal.ofReal_one])

private lemma pmfOf_apply {α : Type*} [Fintype α] (v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) (i : α) : pmfOf v hv hs i = ENNReal.ofReal (v i) := by
  simp [pmfOf]

private lemma pmfOf_toReal {α : Type*} [Fintype α] (v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) (i : α) : (pmfOf v hv hs i).toReal = v i := by
  rw [pmfOf_apply, ENNReal.toReal_ofReal (hv i)]

-- A positive infimum that is attained: `P = (1/5, 4/5, 0)` and `Q = (4/5, 1/5, 0)`. The
-- minimum cost `8/5` is reached by `(2, 1/2, c)` for every `c > 0`, but not by the constant
-- test `1`, whose cost is `2`.
private noncomputable def P₁ : Fin 3 → ℝ := ![1/5, 4/5, 0]
private noncomputable def Q₁ : Fin 3 → ℝ := ![4/5, 1/5, 0]

private lemma P₁_nonneg : ∀ i, 0 ≤ P₁ i := by
  intro i; fin_cases i <;> norm_num [P₁]

private lemma Q₁_nonneg : ∀ i, 0 ≤ Q₁ i := by
  intro i; fin_cases i <;> norm_num [Q₁]

private lemma P₁_sum : ∑ i, P₁ i = 1 := by norm_num [P₁, Fin.sum_univ_three]

private lemma Q₁_sum : ∑ i, Q₁ i = 1 := by norm_num [Q₁, Fin.sum_univ_three]

private noncomputable def cost₁ (h : Fin 3 → ℝ) : ℝ := ∑ i, (P₁ i * h i + Q₁ i / h i)

example :
    IsLeast {z : ℝ | ∃ h : Fin 3 → ℝ, (∀ i, 0 < h i) ∧ cost₁ h = z} (8/5) ∧
      (∀ c : ℝ, 0 < c → cost₁ ![2, 1/2, c] = 8/5) ∧ cost₁ (fun _ => 1) = 2 := by
  classical
  let p := pmfOf P₁ P₁_nonneg P₁_sum
  let q := pmfOf Q₁ Q₁_nonneg Q₁_sum
  have hp (i : Fin 3) : (p i).toReal = P₁ i := pmfOf_toReal _ _ _ i
  have hq (i : Fin 3) : (q i).toReal = Q₁ i := pmfOf_toReal _ _ _ i
  have hsupp : p.support = q.support := by
    ext i
    simp only [PMF.mem_support_iff, p, q, pmfOf_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    fin_cases i <;> norm_num [P₁, Q₁]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB : 2 * bhattacharyyaCoeff (fun i => P₁ i) (fun i => Q₁ i) = 8 / 5 := by
    simp only [bhattacharyyaCoeff, Fin.sum_univ_three, P₁, Q₁]
    norm_num [h4, h25]
  obtain ⟨hglb, hatt⟩ := InformationTheory.hellinger_reciprocal_test_infimum p q
  simp only [hp, hq] at hglb hatt
  rw [hB] at hglb hatt
  refine ⟨⟨hatt.mpr hsupp, fun z hz => hglb.1 hz⟩, fun c hc => ?_, ?_⟩
  · simp only [cost₁, Fin.sum_univ_three, P₁, Q₁]
    norm_num
  · simp only [cost₁, Fin.sum_univ_three, P₁, Q₁]
    norm_num

-- A positive infimum that is not attained: `P = (1, 0)` and `Q = (1/4, 3/4)`. The infimum is
-- `1`, and the test `(1/2, 1/η)` costs `1 + 3η/4` for every `η > 0`.
private noncomputable def Q₂ (b : Bool) : ℝ := cond b (3/4) (1/4)

private lemma Q₂_nonneg : ∀ b, 0 ≤ Q₂ b := by
  intro b; cases b <;> norm_num [Q₂]

private lemma Q₂_sum : ∑ b, Q₂ b = 1 := by norm_num [Q₂]

example :
    let S := {z : ℝ | ∃ h : Bool → ℝ, (∀ i, 0 < h i) ∧
      h false + (1/4) / h false + (3/4) / h true = z}
    IsGLB S 1 ∧ 1 ∉ S ∧
      ∀ η : ℝ, 0 < η → (1/2 : ℝ) + (1/4) / (1/2) + (3/4) / (1/η) = 1 + 3 * η / 4 := by
  classical
  let p : PMF Bool := PMF.pure false
  let q : PMF Bool := pmfOf Q₂ Q₂_nonneg Q₂_sum
  have hq (b : Bool) : (q b).toReal = Q₂ b := pmfOf_toReal _ _ _ b
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hB : 2 * bhattacharyyaCoeff (fun i => (p i).toReal) (fun i => (q i).toReal) = 1 := by
    simp only [bhattacharyyaCoeff, hq]
    simp [p, Q₂, PMF.pure_apply, h4]
  have hc (h : Bool → ℝ) : (∑ i, ((p i).toReal * h i + (q i).toReal / h i)) =
      h false + (1/4) / h false + (3/4) / h true := by
    simp only [hq]
    simp [p, Q₂, PMF.pure_apply]
    ring
  have hne : p.support ≠ q.support := by
    intro e
    have ht : true ∈ q.support := by
      simp only [PMF.mem_support_iff, q, pmfOf_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      norm_num [Q₂]
    rw [← e] at ht
    simp [p] at ht
  obtain ⟨hglb, hatt⟩ := InformationTheory.hellinger_reciprocal_test_infimum p q
  dsimp only at hglb hatt ⊢
  rw [hB] at hglb hatt
  simp only [hc] at hglb hatt
  refine ⟨hglb, fun h => hne (hatt.mp h), fun η hη => ?_⟩
  field_simp
  ring
