/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.LinearHebbian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for linear Hebbian correlation plasticity

Concrete diagonal systems exercise the forward solution, its uniqueness and both formulas,
positive and negative leading alignment, non-leading growth, repeated eigenvalues, a kernel
initial condition and dimension one.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2,
Eqs. (8.5)–(8.11), https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/;
W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*, Cambridge University
Press, 2014, Ch. 19, §19.3.2, https://doi.org/10.1017/CBO9781107447615.
-/

namespace DomainsTest.Biology.LinearHebbian

open Matrix Filter Topology
open scoped InnerProductSpace
open Domains.Biology.LinearHebbian

private abbrev V := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev b := EuclideanSpace.basisFun (Fin 2) ℝ

private lemma diagonal_eigen (n : ℕ) (lam : Fin n → ℝ) (k : Fin n) :
    diagonal lam *ᵥ ⇑(EuclideanSpace.basisFun (Fin n) ℝ k) =
      lam k • ⇑(EuclideanSpace.basisFun (Fin n) ℝ k) := by
  ext j
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply]

private lemma two_order (a b : ℝ) (hab : b ≤ a) : Antitone (![a, b] : Fin 2 → ℝ) := by
  rw [Fin.antitone_iff_succ_le]
  intro i
  fin_cases i
  exact hab

private lemma two_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ k : Fin 2, 0 ≤ (![a, b] : Fin 2 → ℝ) k := by
  intro k
  fin_cases k
  · exact ha
  · exact hb

/-- Two distinct positive eigenvalues, both initial projections present and `τ = 2`. -/
example : ∃ w : ℝ → V,
    w 0 = b 0 + b 1 ∧
    IsIntegralCurveOn w (fun _ x => (2 : ℝ)⁻¹ •
      WithLp.toLp 2 (diagonal (![2, 1] : Fin 2 → ℝ) *ᵥ ⇑x)) (Set.Ici 0) ∧
    (∀ z : ℝ → V, z 0 = b 0 + b 1 →
      IsIntegralCurveOn z (fun _ x => (2 : ℝ)⁻¹ •
        WithLp.toLp 2 (diagonal (![2, 1] : Fin 2 → ℝ) *ᵥ ⇑x)) (Set.Ici 0) →
      Set.EqOn z w (Set.Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t →
      w t = WithLp.toLp 2 (NormedSpace.exp ((t / 2) •
        diagonal (![2, 1] : Fin 2 → ℝ)) *ᵥ ⇑(b 0 + b 1)) ∧
      w t = Real.exp t • b 0 + Real.exp (t / 2) • b 1) ∧
    (∀ t : ℝ, 0 ≤ t → Real.exp t ≤ ‖w t‖) ∧
    Tendsto (fun t => ‖w t‖) atTop atTop ∧
    Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop (𝓝 (b 0)) := by
  have hp := two_nonneg 2 1 (by norm_num) (by norm_num)
  obtain ⟨w, h0, hw, hu, hf, hg, ha⟩ := linear_hebbian_solution_growth_and_alignment
    2 (by decide) (diagonal (![2, 1] : Fin 2 → ℝ)) (.diagonal hp)
    ![2, 1] (two_order 2 1 (by norm_num)) hp b (diagonal_eigen 2 _)
    2 (by norm_num) (b 0 + b 1)
  have hc : ⟪b 0, b 0 + b 1⟫_ℝ = 1 := by
    simp only [inner_add_right, OrthonormalBasis.inner_eq_ite]
    norm_num
  have hg0 := hg 0 (by norm_num) (by rw [hc]; norm_num)
  change (∀ k : Fin 2, k ≠ 0 → ![2, 1] k < ![2, 1] 0) →
    ⟪b 0, b 0 + b 1⟫_ℝ ≠ 0 →
    Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop
      (𝓝 ((SignType.sign ⟪b 0, b 0 + b 1⟫_ℝ : ℝ) • b 0)) at ha
  have hal := ha (by intro k hk; fin_cases k <;> norm_num at *) (by rw [hc]; norm_num)
  refine ⟨w, h0, hw, hu, ?_, ?_, hg0.2, ?_⟩
  · intro t ht
    refine ⟨(hf t ht).1, ?_⟩
    have h := (hf t ht).2
    simp only [Fin.sum_univ_two, inner_add_right, OrthonormalBasis.inner_eq_ite] at h
    simpa using h
  · have h := hg0.1
    rw [hc] at h
    simpa using h
  · rw [hc] at hal
    simpa using hal

/-- A negative leading projection selects the negative principal eigenvector. -/
example : ∃ w : ℝ → V,
    w 0 = -b 0 + b 1 ∧
    Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop (𝓝 (-b 0)) := by
  have hp := two_nonneg 2 1 (by norm_num) (by norm_num)
  obtain ⟨w, h0, _, _, _, _, ha⟩ := linear_hebbian_solution_growth_and_alignment
    2 (by decide) (diagonal (![2, 1] : Fin 2 → ℝ)) (.diagonal hp)
    ![2, 1] (two_order 2 1 (by norm_num)) hp b (diagonal_eigen 2 _)
    2 (by norm_num) (-b 0 + b 1)
  have hc : ⟪b 0, -b 0 + b 1⟫_ℝ = -1 := by
    simp only [inner_add_right, inner_neg_right, OrthonormalBasis.inner_eq_ite]
    norm_num
  change (∀ k : Fin 2, k ≠ 0 → ![2, 1] k < ![2, 1] 0) →
    ⟪b 0, -b 0 + b 1⟫_ℝ ≠ 0 →
    Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop
      (𝓝 ((SignType.sign ⟪b 0, -b 0 + b 1⟫_ℝ : ℝ) • b 0)) at ha
  refine ⟨w, h0, ?_⟩
  have hal := ha (by intro k hk; fin_cases k <;> norm_num at *) (by rw [hc]; norm_num)
  rw [hc] at hal
  simpa using hal

/-- The second positive eigenspace still grows when the leading projection is zero. -/
example : ∃ w : ℝ → V,
    w 0 = b 1 ∧
    (∀ t : ℝ, 0 ≤ t → w t = Real.exp (t / 2) • b 1) ∧
    (∀ t : ℝ, 0 ≤ t → Real.exp (t / 2) ≤ ‖w t‖) ∧
    Tendsto (fun t => ‖w t‖) atTop atTop := by
  have hp := two_nonneg 2 1 (by norm_num) (by norm_num)
  obtain ⟨w, h0, _, _, hf, hg, _⟩ := linear_hebbian_solution_growth_and_alignment
    2 (by decide) (diagonal (![2, 1] : Fin 2 → ℝ)) (.diagonal hp)
    ![2, 1] (two_order 2 1 (by norm_num)) hp b (diagonal_eigen 2 _)
    2 (by norm_num) (b 1)
  have hg1 := hg 1 (by norm_num) (by simp)
  refine ⟨w, h0, ?_, ?_, hg1.2⟩
  · intro t ht
    have h := (hf t ht).2
    simp only [Fin.sum_univ_two, OrthonormalBasis.inner_eq_ite] at h
    simpa using h
  · simpa using hg1.1

/-- Repeated positive eigenvalues grow along the entire initial direction. -/
example : ∃ w : ℝ → V,
    w 0 = b 0 + b 1 ∧
    (∀ t : ℝ, 0 ≤ t → w t = Real.exp t • (b 0 + b 1)) ∧
    Tendsto (fun t => ‖w t‖) atTop atTop := by
  have hp := two_nonneg 2 2 (by norm_num) (by norm_num)
  obtain ⟨w, h0, _, _, hf, hg, _⟩ := linear_hebbian_solution_growth_and_alignment
    2 (by decide) (diagonal (![2, 2] : Fin 2 → ℝ)) (.diagonal hp)
    ![2, 2] (two_order 2 2 le_rfl) hp b (diagonal_eigen 2 _)
    2 (by norm_num) (b 0 + b 1)
  refine ⟨w, h0, ?_, (hg 0 (by norm_num) (by
    simp only [inner_add_right, OrthonormalBasis.inner_eq_ite]
    norm_num)).2⟩
  intro t ht
  have h := (hf t ht).2
  simp only [Fin.sum_univ_two, inner_add_right, OrthonormalBasis.inner_eq_ite] at h
  simpa [smul_add] using h

/-- A nonzero kernel initial state stays constant despite a positive leading eigenvalue. -/
example : ∃ w : ℝ → V,
    w 0 = b 1 ∧ (∀ t : ℝ, 0 ≤ t → w t = b 1) ∧
    (∀ t : ℝ, 0 ≤ t → ‖w t‖ = 1) := by
  have hp := two_nonneg 2 0 (by norm_num) le_rfl
  obtain ⟨w, h0, _, _, hf, _, _⟩ := linear_hebbian_solution_growth_and_alignment
    2 (by decide) (diagonal (![2, 0] : Fin 2 → ℝ)) (.diagonal hp)
    ![2, 0] (two_order 2 0 (by norm_num)) hp b (diagonal_eigen 2 _)
    2 (by norm_num) (b 1)
  have heq (t : ℝ) (ht : 0 ≤ t) : w t = b 1 := by
    have h := (hf t ht).2
    simp only [Fin.sum_univ_two, OrthonormalBasis.inner_eq_ite] at h
    simpa using h
  exact ⟨w, h0, heq, fun t ht => by rw [heq t ht]; exact b.norm_eq_one 1⟩

/-- In dimension one, strict dominance is vacuous even at eigenvalue zero. -/
example : ∃ w : ℝ → EuclideanSpace ℝ (Fin 1),
    w 0 = -(EuclideanSpace.basisFun (Fin 1) ℝ 0) ∧
    Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop
      (𝓝 (-(EuclideanSpace.basisFun (Fin 1) ℝ 0))) := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ
  have hp : ∀ k : Fin 1, 0 ≤ (fun _ : Fin 1 => (0 : ℝ)) k := fun _ => le_rfl
  obtain ⟨w, h0, _, _, _, _, ha⟩ := linear_hebbian_solution_growth_and_alignment
    1 (by decide) (diagonal (fun _ : Fin 1 => (0 : ℝ))) (.diagonal hp)
    (fun _ => 0) antitone_const hp e (diagonal_eigen 1 _) 2 (by norm_num) (-e 0)
  refine ⟨w, h0, ?_⟩
  have hal := ha (by intro k hk; fin_cases k; exact (hk rfl).elim)
    (by simp only [inner_neg_right, OrthonormalBasis.inner_eq_ite]; norm_num)
  simp only [inner_neg_right, OrthonormalBasis.inner_eq_ite] at hal
  simpa [e] using hal

end DomainsTest.Biology.LinearHebbian
