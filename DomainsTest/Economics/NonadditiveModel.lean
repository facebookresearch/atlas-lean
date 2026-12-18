/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NonadditiveModel

/-!
# Tests of the nonadditive model

The inverse of the location model `m(x, e) = x₀ + e`, a model for which no function satisfies the
inverse characterization for every `y ∈ m(A, E)`, two observationally equivalent location models
of which neither pair is identified, the transformation model with `Λ = log`, and a degenerate
instance of `Model` with no covariates.
-/

open MeasureTheory ProbabilityTheory Set Domains.Economics.NonadditiveModel
open scoped ENNReal

-- In the location model `m(x, e) = x₀ + e` on `E = ℝ`, the inverse is `v(x, y) = y - x₀`.
example (x : Fin 1 → ℝ) (y : ℝ) : inverse (fun x e => x 0 + e) univ x y = y - x 0 := by
  rw [inverse_eq_iff (add_right_injective (x 0)).injOn (mem_univ _)
    ⟨y - x 0, mem_univ _, by ring⟩]
  ring

-- With `E = ℝ`, no function `v` satisfies `v(x, y) = e ↔ y = m(x, e)` for every `y ∈ m(A, E)`:
-- for `m(x, e) = x₀ + exp e` and `A = {x | x₀ ∈ [0, 1]}`, the value `1/2 = m(0, log (1/2))` is
-- not a value of `m(1, ·)`.
example : ¬ ∃ v : (Fin 1 → ℝ) → ℝ → ℝ, ∀ x ∈ {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1}, ∀ e : ℝ,
    ∀ y ∈ (fun p : (Fin 1 → ℝ) × ℝ => p.1 0 + Real.exp p.2) ''
      ({x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} ×ˢ univ), (v x y = e ↔ y = x 0 + Real.exp e) := by
  rintro ⟨v, hv⟩
  have hy : (1 / 2 : ℝ) ∈ (fun p : (Fin 1 → ℝ) × ℝ => p.1 0 + Real.exp p.2) ''
      ({x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} ×ˢ univ) :=
    ⟨(0, Real.log (1 / 2)), ⟨by simp, mem_univ _⟩, by
      simp only [Pi.zero_apply, zero_add]
      exact Real.exp_log (by norm_num)⟩
  have h := (hv (fun _ => 1) (by simp) (v (fun _ => 1) (1 / 2)) _ hy).1 rfl
  have hpos := Real.exp_pos (v (fun _ => 1) (1 / 2))
  linarith

-- The location models `m(x, e) = x₀ + e` with `ε = 0` and `m'(x, e) = x₀ + e - 1` with `ε = 1`
-- generate the same distribution of the observables.
private theorem nonadditiveTest_observablesLaw_eq (μ : Measure (Fin 1 → ℝ)) [SFinite μ] :
    observablesLaw μ (fun x e => x 0 + e) (Measure.dirac 0) =
      observablesLaw μ (fun x e => x 0 + e - 1) (Measure.dirac 1) := by
  simp only [observablesLaw, Measure.prod_dirac]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

-- So the two structural functions are observationally equivalent.
example (μ : Measure (Fin 1 → ℝ)) [SFinite μ] :
    ObservationallyEquivalent μ {Measure.dirac 0, Measure.dirac 1} (fun x e => x 0 + e)
      (fun x e => x 0 + e - 1) :=
  ⟨_, by simp, _, by simp, nonadditiveTest_observablesLaw_eq μ⟩

-- And `(m, δ₀)` is not identified in `{m, m'} × {δ₀, δ₁}` once `A` is nonempty.
example (μ : Measure (Fin 1 → ℝ)) [SFinite μ] {A : Set (Fin 1 → ℝ)} (hA : A.Nonempty) :
    ¬ IsIdentifiedIn μ A univ {fun x e => x 0 + e, fun x e => x 0 + e - 1}
      {Measure.dirac 0, Measure.dirac 1} (fun x e => x 0 + e) (Measure.dirac 0) := by
  rintro ⟨-, -, h⟩
  obtain ⟨x, hx⟩ := hA
  have h0 := (h _ (by simp) _ (by simp) (nonadditiveTest_observablesLaw_eq μ).symm).1 x hx 0
    (mem_univ _)
  simp only at h0
  linarith

-- Their inverse functions on `D = ℝ` are observationally equivalent as well.
example (μ : Measure (Fin 1 → ℝ)) [SFinite μ] :
    InverseObservationallyEquivalent μ {Measure.dirac 0, Measure.dirac 1} univ
      (inverse (fun x e => x 0 + e) univ) (inverse (fun x e => x 0 + e - 1) univ) := by
  rw [inverseObservationallyEquivalent_inverse_iff (A := univ) (by simp)]
  · exact ⟨_, by simp, _, by simp, nonadditiveTest_observablesLaw_eq μ⟩
  · rintro F (rfl | rfl) <;> exact ⟨inferInstance, by simp⟩
  · intro x _
    refine ⟨(add_right_injective (x 0)).injOn, eq_univ_of_forall fun y => ?_⟩
    exact ⟨y - x 0, mem_univ _, by ring⟩
  · intro x _
    refine ⟨fun a _ b _ hab => by simpa using hab, eq_univ_of_forall fun y => ?_⟩
    exact ⟨y + 1 - x 0, mem_univ _, by ring⟩

-- The transformation model with `Λ = log`, that is `g = exp`.
example (β : Fin 2 → ℝ) (A : Set (Fin 2 → ℝ)) (E : Set ℝ) :
    ContinuousOn (fun p : (Fin 2 → ℝ) × ℝ => Real.exp (β ⬝ᵥ p.1 + p.2)) (A ×ˢ E) ∧
      ∀ x ∈ A, StrictMonoOn (fun e => Real.exp (β ⬝ᵥ x + e)) E :=
  transformation_continuousOn_strictMonoOn β Real.continuous_exp Real.exp_strictMono A E

-- The support of the point mass at `0` on `ℝ` is `{0}`.
private theorem nonadditiveTest_support_dirac_zero : (Measure.dirac (0 : ℝ)).support = {0} := by
  ext x
  rw [Measure.mem_support_iff_forall, mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    have := h {0}ᶜ (isOpen_compl_singleton.mem_nhds hx)
    simp at this
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_pos

-- A degenerate nonadditive model: no covariates (`L = 0`), `Ω = ℝ` with the point mass at `0`,
-- `ε` the identity, so that `E = {0}`, and `m(x, e) = e`.
noncomputable def nonadditiveTestModel : Model ℝ 0 where
  P := Measure.dirac 0
  isProbabilityMeasure := inferInstance
  X := fun _ => 0
  ε := id
  m := fun _ e => e
  A := univ
  E := {0}
  fX := 1
  measurable_X := measurable_const
  measurable_ε := measurable_id
  indepFun_X_ε := indepFun_const_left _ _
  support_map_X := by
    rw [Measure.map_const, measure_univ, one_smul]
    refine eq_univ_of_forall fun x => (Measure.mem_support_iff_forall x).2 fun U hU => ?_
    rw [Subsingleton.elim x 0] at hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact one_pos
  map_X_eq := by
    rw [Measure.map_const, measure_univ, one_smul, volume_pi, Measure.pi_of_empty]
    simp only [Pi.one_apply, ENNReal.coe_one]
    rw [show (fun _ : Fin 0 → ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
    congr 1
    exact Subsingleton.elim _ _
  continuous_fX := continuous_const
  support_map_ε := by
    rw [Measure.map_id]
    exact nonadditiveTest_support_dirac_zero
  continuousOn_m := continuous_snd.continuousOn
  strictMonoOn_m := fun _ _ => strictMono_id.strictMonoOn _

-- In that model, `m(x, ·)` is the identity, so the inverse at a value of `m(x, E)` is that value.
example (x : Fin 0 → ℝ) : inverse nonadditiveTestModel.m nonadditiveTestModel.E x 0 = 0 :=
  (inverse_eq_iff (nonadditiveTestModel.strictMonoOn_m x (mem_univ x)).injOn rfl
    ⟨0, rfl, rfl⟩).2 rfl
