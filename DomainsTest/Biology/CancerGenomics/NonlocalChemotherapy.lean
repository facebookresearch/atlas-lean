/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalChemotherapy
public import MathlibExt.Analysis.SobolevMorrey

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-! Tests for the nonlocal tumour–chemotherapy model.

* **Non-vacuity of the assumptions.** The model `testModel` on `[0, 1] × ℝᴺ` with `Ω = ℝᴺ`,
  `M_tol = 1`, `α = β = γ = 1`, constant diffusion `D ≡ 1` and the remaining data zero satisfies
  (A1)–(A9) (`Model.Assumptions`) and (A10)–(A12) (`Model.OptimalityAssumptions`), with positive
  horizon, tolerance and weights: the hypotheses of the wanted theorem are satisfiable.
* **Non-vacuity of the solution concept.** `(p, d) = (0, 0)` is a weak state of the infusion
  rate `I ≡ 0` for `testModel` (`Model.IsState`), with `‖0‖_{H¹} = 0`.
* **The clipped dose.** `max(0, min(M, -a / (2 β)))` takes the interior value `1/2`, is clipped
  to `M` and to `0` at the ends, and the variational inequality characterizes it: the schedule
  `I ≡ 0` violates it for `a ≡ -1`, `β = 1`, `M_tol = 1`, while `I ≡ 1/2` satisfies it.
* **The cost and `U_ad`.** `J(0, 0) = 0`, the toxicity of `I ≡ 1` on `[0, 1]` with `β = 1` is
  `1`, and a convex combination of admissible schedules is admissible.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (MemSobolevWk)

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.NonlocalChemotherapy

open Domains.Biology.CancerGenomics.NonlocalChemotherapy

private theorem isCb_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (c : F) : IsCb k fun _ : E => c := by
  refine ⟨contDiff_const, fun i _ => ⟨‖c‖, fun x => ?_⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hi.ne' c]
    simp

private theorem isWeakGradient_zero (N : ℕ) :
    IsWeakGradient (0 : Space N → ℝ) (0 : Space N → Space N) := by
  intro ψ _ _
  simp

private theorem weakGradient_zero (N : ℕ) :
    weakGradient (0 : Space N → ℝ) =ᵐ[volume] (0 : Space N → Space N) :=
  weakGradient_ae_eq (isWeakGradient_zero N) locallyIntegrable_zero

private theorem ae_restrict_unitInterval_false
    (h : ∀ᵐ _ ∂volume.restrict (Ioc (0 : ℝ) 1), False) : False := by
  have h0 : volume.restrict (Ioc (0 : ℝ) 1) = 0 :=
    ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h)
  rw [Measure.restrict_eq_zero] at h0
  simp at h0

private theorem memSobolevWk_zero (N k : ℕ) (q : ENNReal) :
    MemSobolevWk k q (0 : Space N → ℝ) :=
  ⟨locallyIntegrable_zero, fun _ _ => ⟨0, fun φ _ _ => by simp, MemLp.zero⟩⟩

private theorem h1Norm_zero (N : ℕ) : h1Norm (0 : Space N → ℝ) = 0 := by
  unfold h1Norm
  rw [eLpNorm_congr_ae (weakGradient_zero N)]
  simp

/-- The test model: `T = 1`, `M_tol = 1`, `Ω = ℝᴺ`, `D ≡ 1`, `α = β = γ = 1`, all other data
zero. -/
noncomputable def testModel (N : ℕ) : Model N where
  T := 1
  Mtol := 1
  Ω := univ
  K := fun _ _ => 0
  V := fun _ => 0
  F := fun _ => 0
  C := fun _ _ => 0
  D := fun _ => 1
  Γ := fun _ _ => 0
  p₀ := 0
  d₀ := 0
  α := 1
  β := 1
  γ := 1

/-- (A1)–(A9) hold for the test model. -/
theorem testModel_assumptions (N : ℕ) : (testModel N).Assumptions := by
  refine ⟨MeasurableSet.univ, ⟨isCb_const 1 (1 : ℝ), 1, 1, one_pos, one_pos,
    fun _ => ⟨le_rfl, le_rfl⟩⟩, ⟨memSobolevWk_zero N 2 2, MemLp.zero⟩,
    ⟨0, fun _ => LipschitzWith.const _⟩, ⟨0, MemLp.zero, MemLp.zero, fun _ _ _ => by
      simp [testModel]⟩, ⟨MemLp.zero, memSobolevWk_zero N 1 1⟩,
    ⟨⟨0, LipschitzWith.const _⟩, 0, fun _ => LipschitzWith.const _⟩,
    ⟨0, integrable_zero _ _ _, MemLp.zero, fun _ _ _ => by simp [testModel]⟩,
    ⟨isCb_const 2 (0 : ℝ), integrable_zero _ _ _⟩, isCb_const 2 (0 : Space N)⟩

/-- (A10)–(A12) hold for the test model. -/
theorem testModel_optimalityAssumptions (N : ℕ) : (testModel N).OptimalityAssumptions :=
  ⟨⟨isCb_const 1 (0 : ℝ), isCb_const 1 (0 : ℝ), isCb_const 1 (0 : ℝ)⟩,
    fun x hx => by simp [testModel] at hx, by simp [testModel], by simp [testModel]⟩

/-- The horizon, the tolerance and the weights of the test model are positive. -/
theorem testModel_pos (N : ℕ) :
    0 < (testModel N).T ∧ 0 < (testModel N).Mtol ∧ 0 < (testModel N).α ∧
      0 < (testModel N).β ∧ 0 < (testModel N).γ := by
  simp [testModel]

/-- The zero state is a weak state of `I ≡ 0` for the test model. -/
theorem testModel_isState_zero (N : ℕ) :
    (testModel N).IsState 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨integrable_zero _ _ _, memSobolevWk_zero N 1 2⟩, fun t _ => ⟨?_, ?_⟩,
    by simp [testModel], by simp [testModel], fun φ _ => ⟨?_, ?_⟩⟩
  · simpa using tendsto_const_nhds
  · simp only [sub_self, h1Norm_zero]
    exact tendsto_const_nhds
  · simp [testModel]
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => ?_).trans
      (by simp)
    simp only
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero]
    filter_upwards [weakGradient_zero N] with x hx
    simp [testModel, hx]

/-- The clipped dose takes the interior value `-a / (2 β)` inside `[0, M]`. -/
example : doseProjection 1 1 (-1) = 1 / 2 := by norm_num [doseProjection]

/-- The clipped dose is clipped to `M` above the dose range. -/
example : doseProjection 1 1 (-4) = 1 := by norm_num [doseProjection]

/-- The clipped dose is clipped to `0` below the dose range. -/
example : doseProjection 1 1 3 = 0 := by norm_num [doseProjection]

/-- `I ≡ 0` violates the variational inequality for `a ≡ -1` on the test model, whose clipped
dose is `1/2`. -/
example (N : ℕ) : ¬ ∀ v ∈ (testModel N).admissibleControls,
    0 ≤ ∫ t in Ioc 0 (testModel N).T,
      (2 * (testModel N).β * (0 : ℝ → ℝ) t + (fun _ => (-1 : ℝ)) t) * (v t - (0 : ℝ → ℝ) t) := by
  intro h
  have hI : (0 : ℝ → ℝ) ∈ (testModel N).admissibleControls :=
    (testModel N).zero_mem_admissibleControls (by simp [testModel])
  have ha : IntegrableOn (fun _ => (-1 : ℝ)) (Ioc 0 (testModel N).T) := by
    simp [testModel]
  have hae := ((testModel N).variationalInequality_iff_doseProjection (by simp [testModel])
    (by simp [testModel]) ha hI).1 h
  refine ae_restrict_unitInterval_false ?_
  filter_upwards [hae] with t ht
  norm_num [doseProjection, testModel] at ht

/-- `I ≡ 1/2` satisfies the variational inequality for `a ≡ -1` on the test model. -/
example (N : ℕ) : ∀ v ∈ (testModel N).admissibleControls,
    0 ≤ ∫ t in Ioc 0 (testModel N).T,
      (2 * (testModel N).β * (fun _ => (1 / 2 : ℝ)) t + (fun _ => (-1 : ℝ)) t) *
        (v t - (fun _ => (1 / 2 : ℝ)) t) := by
  have hI : (fun _ => (1 / 2 : ℝ)) ∈ (testModel N).admissibleControls :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by norm_num [testModel]⟩
  have ha : IntegrableOn (fun _ => (-1 : ℝ)) (Ioc 0 (testModel N).T) := by
    simp [testModel]
  refine ((testModel N).variationalInequality_iff_doseProjection (by simp [testModel])
    (by simp [testModel]) ha hI).2 (ae_of_all _ fun t => ?_)
  norm_num [doseProjection, testModel]

/-- The cost of the zero schedule and the zero density vanishes. -/
example (N : ℕ) : (testModel N).cost 0 (fun _ _ => 0) = 0 := by
  simp [Model.cost]

/-- The toxicity term of `I ≡ 1` with `β = 1` on `[0, 1]` is `1`: the cost of `I ≡ 1` with zero
density. -/
example (N : ℕ) : (testModel N).cost (fun _ => 1) (fun _ _ => 0) = 1 := by
  simp [Model.cost, testModel]

/-- A convex combination of the admissible schedules `0` and `1` is admissible. -/
example (N : ℕ) : ((1 / 2 : ℝ) • (0 : ℝ → ℝ) + (1 / 2 : ℝ) • fun _ => (1 : ℝ)) ∈
    (testModel N).admissibleControls :=
  (testModel N).convex_admissibleControls ((testModel N).zero_mem_admissibleControls
    (by simp [testModel])) ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by
      simp [testModel]⟩ (by norm_num) (by norm_num) (by norm_num)

/-- The schedule `I ≡ 2` is not admissible for `M_tol = 1`. -/
example (N : ℕ) : (fun _ => (2 : ℝ)) ∉ (testModel N).admissibleControls := by
  rintro ⟨-, h⟩
  refine ae_restrict_unitInterval_false ?_
  filter_upwards [h] with t ht
  norm_num [testModel] at ht

/-- The nonlocal field of the test model vanishes, and the toxicity derivative of `I ≡ 1` in the
direction `h ≡ 1` on `(0, 1]` is `2 β = 2`. -/
example : HasDerivAt (fun ε => ∫ t in Ioc (0 : ℝ) 1, (1 : ℝ) * ((fun _ => (1 : ℝ)) t +
    ε * (fun _ => (1 : ℝ)) t) ^ 2) 2 0 := by
  have := hasDerivAt_toxicity (T := 1) (β := 1) (I := fun _ => (1 : ℝ)) (h := fun _ => (1 : ℝ))
    (by simp) (by simp) (by simp)
  simpa using this

example (N : ℕ) (p : Space N → ℝ) (x : Space N) : (testModel N).nonlocalField p x = 0 := by
  simp [Model.nonlocalField, testModel]

end DomainsTest.Biology.CancerGenomics.NonlocalChemotherapy
