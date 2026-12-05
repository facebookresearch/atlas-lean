/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PseudobulkGammaPoisson

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction
open Domains.Biology.Omics.PseudobulkGammaPoisson

namespace DomainsTest.Biology.Omics.PseudobulkGammaPoisson

/-! ### The definitions at concrete parameters -/

/-- Dispersion `1` and mean `2`: shape `1` and scale `2`, that is rate `1 / 2`. -/
example : subjectLaw 1 2 = gammaMeasure 1 (1 / 2) := by
  norm_num [subjectLaw]

example : IsProbabilityMeasure (subjectLaw 1 2) :=
  isProbabilityMeasure_subjectLaw one_pos two_pos

example : ∫ θ, θ ∂subjectLaw 1 2 = 2 :=
  integral_id_subjectLaw one_pos two_pos

example : Var[id; subjectLaw 1 2] = 4 := by
  rw [variance_id_subjectLaw one_pos two_pos]
  norm_num

/-- Cell-level dispersion `1` at `θ = 3`: two independent gamma laws with shape `1` and scale `3`
(rate `1 / 3`), each with mean `3` and variance `9`. -/
example : cellKernel 1 2 3 = Measure.pi fun _ : Fin 2 => gammaMeasure 1 (1 / 3) := by
  rw [cellKernel_apply_of_pos one_ne_zero (by norm_num : (0 : ℝ) < 3)]
  norm_num

example : ∫ v, v 0 ∂cellKernel 1 2 3 = 3 :=
  integral_cellKernel one_ne_zero (by norm_num) 0

example : Var[fun v : Fin 2 → ℝ => v 1; cellKernel 1 2 3] = 9 := by
  rw [variance_cellKernel one_ne_zero (by norm_num) 1]
  norm_num

/-- Size factors `2` and expressions `3` in two cells: the total count is `Poisson(12)`. -/
example : (countKernel (fun _ : Fin 2 => (2 : ℝ)) fun _ => 3).map (fun k => ∑ c, k c) =
    poissonMeasure 12 := by
  rw [countKernel_map_sum]
  congr 1
  norm_num [Fin.sum_univ_two, Real.toNNReal_ofNat]

/-- A negative expression is read as mean `0`. -/
example : countKernel (fun _ : Fin 1 => (1 : ℝ)) (fun _ => -1) =
    Measure.pi fun _ : Fin 1 => poissonMeasure 0 := by
  rw [countKernel, Kernel.comap_apply, piPoissonKernel_apply]
  congr 1
  funext _
  rw [Real.toNNReal_of_nonpos (by norm_num)]

/-- The mean-one cell factors: a probability law with coordinate mean `1` and variance `σ² = 4`. -/
example : IsProbabilityMeasure (cellFactorLaw 2 3) :=
  isProbabilityMeasure_cellFactorLaw two_ne_zero

example : ∫ g, g 0 ∂cellFactorLaw 2 3 = 1 :=
  integral_eval_cellFactorLaw two_ne_zero 0

example : Var[fun g : Fin 3 → ℝ => g 2; cellFactorLaw 2 3] = 4 := by
  rw [variance_eval_cellFactorLaw two_ne_zero 2]
  norm_num

/-- The two-stage kernel `θ ↦ Poisson(S * θ)` at `S = 2`, `θ = 3`, and the two-stage identity: the
negative binomial law with size `1` and mean `2` is its mixture over `θ ~ subjectLaw 1 1`. -/
example : subjectPoissonKernel 2 3 = poissonMeasure 6 := by
  simp only [subjectPoissonKernel, Kernel.comap_apply, poissonMeasureKernel_apply]
  congr 1
  norm_num [Real.toNNReal_ofNat]

example : negBinomialMeasure 1 2 = subjectPoissonKernel 2 ∘ₘ subjectLaw 1 1 := by
  have h := negBinomialMeasure_eq_comp (α := 1) (q := 1) one_pos one_pos (S := 2) zero_le_two
  norm_num at h
  exact h

example : IsProbabilityMeasure (threeStageLaw 1 2 1 fun _ : Fin 3 => (1 : ℝ)) :=
  isProbabilityMeasure_threeStageLaw one_pos two_pos one_ne_zero _

/-! ### Non-vacuity of the theorem

The coordinates of the joint law realize the model, so each clause of `threeStageLaw_pseudobulk`
applies to them. With no covariates `q = exp 0 = 1`. -/

/-- The coordinates of `threeStageLaw` follow the model. -/
example {C : ℕ} (α q σ : ℝ) (s : Fin C → ℝ) :
    HasLaw (fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => ((x.1.1, x.1.2), x.2))
      (threeStageLaw α q σ s) (threeStageLaw α q σ s) :=
  HasLaw.id

/-- Two cells with size factors `1`, `α = σ = 1`, `q = 1`: the pseudobulk count has mean `2` and
variance `2 + (1 + 1 * 2 * 2 / 4) * 2² = 10`. -/
example :
    ∫ x, ∑ c, (x.2 c : ℝ) ∂threeStageLaw 1 1 1 (fun _ : Fin 2 => (1 : ℝ)) = 2 ∧
      Var[fun x => ∑ c, (x.2 c : ℝ); threeStageLaw 1 1 1 fun _ : Fin 2 => (1 : ℝ)] = 10 := by
  have h := (threeStageLaw_pseudobulk.{0} (α := 1) (q := 1) one_pos (Fin.elim0 : Fin 0 → ℝ)
    Fin.elim0 (by simp)).1 (C := 2) (σ := 1) (s := fun _ => 1) one_pos (fun _ => one_pos)
    (Ω := (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℕ)) (θ := fun x => x.1.1) (l := fun x => x.1.2)
    (K := fun x => x.2) HasLaw.id
  obtain ⟨-, -, -, hmean, hvar⟩ := h
  refine ⟨?_, ?_⟩
  · simp only at hmean
    rw [hmean]
    norm_num [Fin.sum_univ_two]
  · rw [hvar]
    norm_num [Fin.sum_univ_two]

-- Equal size factors `s C c = 1` satisfy the many-cell hypotheses with `k₁ = k₂ = 1`.
private lemma tendsto_equal_size_factors :
    Tendsto (fun C : ℕ => (C : ℝ)⁻¹ * ∑ _c : Fin C, (1 : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with C hC
  have : (C : ℝ) ≠ 0 := by positivity
  simp [this]

private lemma tendsto_equal_size_factors_sq :
    Tendsto (fun C : ℕ => (C : ℝ)⁻¹ * ∑ _c : Fin C, (1 : ℝ) ^ 2) atTop (𝓝 1) := by
  simpa using tendsto_equal_size_factors

/-- The many-cell clause for equal size factors (`k₁ = k₂ = 1`): `C * C / C² → 1`. -/
example : Tendsto (fun C : ℕ => C * ((∑ _c : Fin C, (1 : ℝ) ^ 2) / (∑ _c : Fin C, (1 : ℝ)) ^ 2))
    atTop (𝓝 1) := by
  have h := ((threeStageLaw_pseudobulk.{0} (α := 1) (q := 1) one_pos (Fin.elim0 : Fin 0 → ℝ)
    Fin.elim0 (by simp)).2.1 (s := fun _ _ => 1) (fun _ _ => one_pos) one_pos
    tendsto_equal_size_factors tendsto_equal_size_factors_sq).2.1
  simpa using h

/-- The rest of the many-cell clause for equal size factors and the coordinates of the joint law
with `C` cells, `α = σ = q = 1`: the ratio `C / C²` is `O(1 / C)`, and
`(Var (∑ c, K_c) - μ_C) / μ_C² - 1 → 0` with `μ_C = C`. -/
example :
    (fun C : ℕ => (∑ _c : Fin C, (1 : ℝ) ^ 2) / (∑ _c : Fin C, (1 : ℝ)) ^ 2) =O[atTop]
        (fun C : ℕ => (C : ℝ)⁻¹) ∧
      Tendsto (fun C : ℕ =>
        (Var[fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => ∑ c, (x.2 c : ℝ);
            threeStageLaw 1 1 1 fun _ : Fin C => (1 : ℝ)] - (∑ _c : Fin C, (1 : ℝ)) * 1) /
          ((∑ _c : Fin C, (1 : ℝ)) * 1) ^ 2 - 1) atTop (𝓝 0) := by
  have h := (threeStageLaw_pseudobulk.{0} (α := 1) (q := 1) one_pos (Fin.elim0 : Fin 0 → ℝ)
    Fin.elim0 (by simp)).2.1 (s := fun _ _ => 1) (fun _ _ => one_pos) one_pos
    tendsto_equal_size_factors tendsto_equal_size_factors_sq
  exact ⟨h.1, h.2.2 one_pos (Ω := fun C => (ℝ × (Fin C → ℝ)) × (Fin C → ℕ))
    (P := fun C => threeStageLaw 1 1 1 fun _ : Fin C => (1 : ℝ))
    (θ := fun _ x => x.1.1) (l := fun _ x => x.1.2) (K := fun _ x => x.2) fun _ => HasLaw.id⟩

/-- The negative binomial limit for the coordinates of the joint law, with two cells of size
factor `1` and `α = q = 1`: the limit has size `1` and mean `2`. -/
example (f : ℕ →ᵇ ℝ) :
    Tendsto (fun σ => ∫ x, f (∑ c, x.2 c) ∂threeStageLaw 1 1 σ fun _ : Fin 2 => (1 : ℝ))
      (𝓝[>] 0) (𝓝 (∫ n, f n ∂negBinomialMeasure 1 2)) := by
  have h := (threeStageLaw_pseudobulk.{0} (α := 1) (q := 1) one_pos (Fin.elim0 : Fin 0 → ℝ)
    Fin.elim0 (by simp)).2.2 (C := 2) (s := fun _ => 1) (fun _ => one_pos)
    (Ω := fun _ => (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℕ))
    (P := fun σ => threeStageLaw 1 1 σ fun _ : Fin 2 => (1 : ℝ))
    (θ := fun _ x => x.1.1) (l := fun _ x => x.1.2) (K := fun _ x => x.2)
    (fun _ _ => HasLaw.id) f
  norm_num [Fin.sum_univ_two] at h
  exact h

end DomainsTest.Biology.Omics.PseudobulkGammaPoisson
