/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultispeciesCHKS
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Tests for the multi-species Cahn–Hilliard–Keller–Segel tumour model.

* Non-vacuity. The structure `m = 1`, `χ_φ = χ_a = 1/2`, `c_φ = c_n = c_σ = c₀ = 0`, `h = 0`,
  `D(F) = ℝ`, `F₁(r) = r⁴`, `F₂ = 0` is admissible; the unit disc is a smooth bounded domain;
  `u_max = 1` is a control bound and `u = 0` an admissible control; `r₀ = 0` satisfies
  `F₁'(r₀) = 0`; the constant initial data `φ₀ = 0`, `a₀ = 1`, `n₀ = 0`, `σ₀ = 3/4` are admissible;
  and the constant state `(φ, μ, a, n, σ) = (0, 0, 1, 0, 3/4)` is a solution in `𝒴` for these data
  and `u = 0`. So all hypotheses of the wanted well-posedness theorem hold together, and its
  solution notion is inhabited. This joint witness is degenerate: the data, the control and the
  solution are constant in space and time (a stationary state with zero control).
* Junk witnesses. `g(t, x) = (t - 1/2)⁻¹` is not locally integrable on the cylinder over the unit
  disc, so `IsWeakSpaceDerivOn` rejects it as a weak derivative of any function, although the
  integral identity alone could hold for it with Lebesgue integrals taken to be `0` off
  integrable integrands.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MultispeciesCHKS

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.MultispeciesCHKS

/-- The test structure: `m = 1`, `χ_φ = χ_a = 1/2`, `c_φ = c_n = c_σ = c₀ = 0`, `h = 0`,
`D(F) = ℝ`, `F₁(r) = r⁴` and `F₂ = 0`. -/
noncomputable def testParams : Params where
  m := 1
  χφ := 1 / 2
  χa := 1 / 2
  cφ := 0
  cn := 0
  cσ := 0
  c₀ := 0
  h := fun _ => 0
  domF := univ
  F₁ := fun r => r ^ 4
  F₂ := fun _ => 0

/-- The test domain: the open unit disc in `ℝ²`. -/
noncomputable def disc : Set (E 2) := Metric.ball 0 1

/-- The constant initial data `φ₀ = 0`, `a₀ = 1`, `n₀ = 0`, `σ₀ = 3/4`. -/
noncomputable def testData : InitialData where
  φ₀ := fun _ => 0
  a₀ := fun _ => 1
  n₀ := fun _ => 0
  σ₀ := fun _ => 3 / 4

/-- The constant state `(φ, μ, a, n, σ) = (0, 0, 1, 0, 3/4)`. -/
noncomputable def testState : State where
  φ := CylField.const 0
  μ := CylField.const 0
  a := CylField.const 1
  n := CylField.const 0
  σ := CylField.const (3 / 4)

theorem univ_ne_Ioo : (univ : Set ℝ) ≠ Ioo 0 1 := fun h => by
  have h2 : (2 : ℝ) ∈ Ioo 0 1 := h ▸ mem_univ 2
  norm_num at h2

theorem deriv_F₁_zero : deriv testParams.F₁ 0 = 0 := by
  change deriv (fun r : ℝ => r ^ 4) 0 = 0
  simp

theorem testParams_dF_zero : testParams.dF 0 = 0 := by
  simp [Params.dF, testParams]

theorem testParams_isAdmissible : testParams.IsAdmissible := by
  refine ⟨by norm_num [testParams], by norm_num [testParams], by norm_num [testParams], ?_, ?_⟩
  · refine ⟨contDiff_const, ⟨0, by simp [testParams]⟩, ⟨0, by simp [testParams]⟩, 0, ?_⟩
    change LipschitzWith 0 (deriv fun _ : ℝ => (0 : ℝ))
    rw [deriv_const']
    exact LipschitzWith.const 0
  · refine ⟨Or.inl rfl, (contDiff_id.pow 4).contDiffOn, contDiffOn_const,
      Even.convexOn_pow ⟨2, rfl⟩, ⟨0, ?_⟩, fun _ => ?_, fun h => absurd h univ_ne_Ioo⟩
    · change LipschitzOnWith 0 (deriv fun _ : ℝ => (0 : ℝ)) univ
      rw [deriv_const']
      exact (LipschitzWith.const 0).lipschitzOnWith
    · have heq : (fun r : ℝ => (r ^ 4 + 0) / r ^ 2) = fun r => ‖r‖ ^ 2 := by
        funext r
        rw [Real.norm_eq_abs, sq_abs, add_zero]
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · field_simp
      change Tendsto (fun r : ℝ => (r ^ 4 + 0) / r ^ 2) (cocompact ℝ) atTop
      rw [heq]
      exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop

theorem disc_isSmoothBoundedDomain : IsSmoothBoundedDomain disc :=
  isSmoothBoundedDomain_ball 0 one_pos

theorem disc_isBounded : Bornology.IsBounded disc := Metric.isBounded_ball

theorem one_isControlBound : IsControlBound disc 1 (fun _ => 1) :=
  ⟨memLp_top_const 1, ae_of_all _ fun _ => zero_le_one⟩

theorem zero_isAdmissibleControl : IsAdmissibleControl disc 1 (fun _ => 1) (fun _ => 0) :=
  ⟨memLp_top_const 0, ae_of_all _ fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem testData_isAdmissible : testData.IsAdmissible testParams disc 0 := by
  have hb := disc_isBounded
  refine ⟨memW_const hb 0, ae_of_all _ fun _ => mem_univ _, fun _ => memSobolev_const hb 3 2 0,
    fun h => absurd h univ_ne_Ioo, mem_univ _, mem_univ _, memSobolev_const hb 1 2 1,
    ae_of_all _ fun _ => one_pos, memW_const hb 0, memW_const hb (3 / 4),
    ae_of_all _ fun _ => ⟨by norm_num [testData], by norm_num [testData]⟩⟩

private theorem vec_ne_zero_left {i j : ℕ} (hi : i ≠ 0) : (![i, j] : Fin 2 → ℕ) ≠ 0 :=
  fun h => hi (by simpa using congrFun h 0)

private theorem vec_ne_zero_right {i j : ℕ} (hj : j ≠ 0) : (![i, j] : Fin 2 → ℕ) ≠ 0 :=
  fun h => hj (by simpa using congrFun h 1)

theorem testState_solvesSystem : SolvesSystem testParams disc 1 (fun _ => 0) testState := by
  intro v Dv _
  refine ae_of_all _ fun t => ?_
  have h10 := vec_ne_zero_left (i := 1) (j := 0) one_ne_zero
  have h01 := vec_ne_zero_right (i := 0) (j := 1) one_ne_zero
  simp only [testState, CylField.gradDot, CylField.const, h10, h01, ↓reduceIte,
    testParams_dF_zero]
  refine ⟨by simp [testParams], by simp, by simp, by simp [testParams], ?_⟩
  norm_num [testParams]

theorem testState_isSolution : IsSolution testParams disc 1 testData (fun _ => 0) ⊤ testState := by
  have hb := disc_isBounded
  exact ⟨CylField.const_inY1 hb 0, ae_of_all _ fun _ => mem_univ _, CylField.const_inY2 hb 0,
    CylField.const_inY3 hb 1, ae_of_all _ fun _ => one_pos, CylField.const_inY4 hb 0,
    CylField.const_inY4 hb (3 / 4), ae_of_all _ fun _ => ⟨by norm_num [testState, CylField.const],
      by norm_num [testState, CylField.const]⟩, testState_solvesSystem⟩

/-- All hypotheses of the wanted well-posedness theorem hold together for the test structure,
the unit disc, `T = 1`, `u_max = 1`, `r₀ = 0` and the constant data, and the constant state is a
solution in `𝒴` for the admissible control `u = 0`. -/
theorem hypotheses_jointly_satisfiable :
    testParams.IsAdmissible ∧ IsSmoothBoundedDomain disc ∧ (0 : ℝ) < 1 ∧
      IsControlBound disc 1 (fun _ => 1) ∧ (0 : ℝ) ∈ testParams.domF ∧
      deriv testParams.F₁ 0 = 0 ∧ testData.IsAdmissible testParams disc 0 ∧
      IsAdmissibleControl disc 1 (fun _ => 1) (fun _ => 0) ∧
      IsSolution testParams disc 1 testData (fun _ => 0) ⊤ testState :=
  ⟨testParams_isAdmissible, disc_isSmoothBoundedDomain, one_pos, one_isControlBound, mem_univ _,
    deriv_F₁_zero, testData_isAdmissible, zero_isAdmissibleControl, testState_isSolution⟩

/-- `g(t, x) = (t - 1/2)⁻¹` is not locally integrable on the cylinder over the unit disc. -/
theorem not_locallyIntegrableOn_inv :
    ¬ LocallyIntegrableOn (fun z : ℝ × E 2 => (z.1 - 1 / 2)⁻¹) (cyl disc 1) := by
  intro h
  have hmem : ((1 / 2 : ℝ), (0 : E 2)) ∈ cyl disc 1 :=
    ⟨⟨by norm_num, by norm_num⟩, Metric.mem_ball_self one_pos⟩
  have hopen : IsOpen (cyl disc 1) := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨s, hs, hint⟩ := h _ hmem
  rw [hopen.nhdsWithin_eq hmem] at hs
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 hs
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨δ, hδ, hδw⟩ := Metric.mem_nhds_iff.1 hw
  have hsub : Ioo (1 / 2 - ε) (1 / 2 + ε) ×ˢ Metric.ball (0 : E 2) δ ⊆ s := by
    refine Subset.trans (prod_mono ?_ hδw) huw
    rw [← Real.ball_eq_Ioo]
    exact hεu
  have hprod : Integrable (fun z : ℝ × E 2 => (z.1 - 1 / 2)⁻¹)
      ((volume.restrict (Ioo (1 / 2 - ε) (1 / 2 + ε))).prod
        (volume.restrict (Metric.ball (0 : E 2) δ))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint.mono_set hsub
  have hne : volume.restrict (Metric.ball (0 : E 2) δ) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume 0 hδ).ne'
  have := ae_neBot.2 hne
  obtain ⟨y, hy⟩ := hprod.prod_left_ae.exists
  have hii : IntervalIntegrable (fun t : ℝ => (t - 1 / 2)⁻¹) volume (1 / 2 - ε) (1 / 2 + ε) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 hy
  rcases intervalIntegrable_sub_inv_iff.1 hii with h1 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le (by linarith)]; constructor <;> linarith)

/-- **Junk witnesses are rejected.** For every function `w` and multi-index `m`,
`g(t, x) = (t - 1/2)⁻¹` is not a weak spatial derivative of `w` on the cylinder over the unit
disc, as it is not locally integrable there. -/
theorem not_isWeakSpaceDerivOn_inv (w : ℝ × E 2 → ℝ) (m : Fin 2 → ℕ) :
    ¬ IsWeakSpaceDerivOn (cyl disc 1) m w (fun z => (z.1 - 1 / 2)⁻¹) :=
  fun h => not_locallyIntegrableOn_inv h.2.1

end DomainsTest.Biology.CancerGenomics.MultispeciesCHKS
