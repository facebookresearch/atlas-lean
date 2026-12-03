/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ERPositiveCombinedTherapy
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for the five-compartment ER-positive breast cancer model

A concrete parameter set and the main theorem under a constant dosing schedule; an explicit
tumor-free solution whose immune, estrogen and agent compartments relax exponentially; the
one-sided convention at `t = 0`; and a parameter set with `ξ = 0` from whose initial state
`(0, 0, 0, 0, 1) ∈ ℝ⁵₊` no solution starts. -/

open Set Filter Topology Domains.Biology.CancerGenomics.ERPositiveCombinedTherapy
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount hasDerivAt_amount amount_zero)

namespace DomainsTest.Biology.CancerGenomics.ERPositiveCombinedTherapy

/-! ### A concrete parameter set and the main theorem -/

-- Every parameter `1`, except the endocrine-therapy efficacy `k = 1 / 2`.
private noncomputable def unitParams : Params where
  a₁ := 1
  b₁ := 1
  d₁ := 1
  ε := 1
  l₁ := 1
  k := 1 / 2
  a₂ := 1
  d := 1
  b₂ := 1
  g₁ := 1
  md := 1
  s := 1
  r := 1
  o := 1
  g₂ := 1
  m := 1
  l₃ := 1
  g := 1
  pM := 1
  jM := 1
  p := 1
  θ := 1
  nM := 1
  χ := 1
  ξ := 1
  a₁_nonneg := zero_le_one
  b₁_nonneg := zero_le_one
  d₁_nonneg := zero_le_one
  ε_nonneg := zero_le_one
  l₁_nonneg := zero_le_one
  k_nonneg := by norm_num
  k_le_one := by norm_num
  a₂_nonneg := zero_le_one
  d_nonneg := zero_le_one
  b₂_nonneg := zero_le_one
  g₁_nonneg := zero_le_one
  md_nonneg := zero_le_one
  s_nonneg := zero_le_one
  r_nonneg := zero_le_one
  o_nonneg := zero_le_one
  g₂_nonneg := zero_le_one
  m_nonneg := zero_le_one
  l₃_nonneg := zero_le_one
  g_nonneg := zero_le_one
  pM_nonneg := zero_le_one
  jM_nonneg := zero_le_one
  p_nonneg := zero_le_one
  θ_pos := zero_lt_one
  nM_nonneg := zero_le_one
  χ_nonneg := zero_le_one
  ξ_nonneg := zero_le_one

/-- With unit parameters and constant dosing, a solution starts from `(1, 1, 1, 1, 1)`, and it
stays in `ℝ⁵₊`. -/
example : ∃ N T I E M : ℝ → ℝ, IsSolution unitParams (fun _ => 1) N T I E M ∧
    N 0 = 1 ∧ T 0 = 1 ∧ I 0 = 1 ∧ E 0 = 1 ∧ M 0 = 1 ∧
    ∀ t, 0 ≤ t → 0 ≤ N t ∧ 0 ≤ T t ∧ 0 ≤ I t ∧ 0 ≤ E t ∧ 0 ≤ M t := by
  have hw := (wellPosed_and_estrogen_relaxation unitParams).1 zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (fun _ => 1) continuousOn_const fun _ _ => zero_le_one
  obtain ⟨N, T, I, E, M, h, hN, hT, hI, hE, hM⟩ :=
    hw.1 1 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
  refine ⟨N, T, I, E, M, h, hN, hT, hI, hE, hM, fun t ht => ?_⟩
  exact hw.2.2 N T I E M h 0 le_rfl (by rw [hN]; exact zero_le_one)
    (by rw [hT]; exact zero_le_one) (by rw [hI]; exact zero_le_one)
    (by rw [hE]; exact zero_le_one) (by rw [hM]; exact zero_le_one) t ht

/-- With unit parameters, `E* = p (1 - k) / θ = 1 / 2`, and for every dosing schedule the estrogen
of every solution is `E(t) = 1/2 + (E(0) - 1/2) e^{-t}` for `t ≥ 0`. -/
example {vM N T I E M : ℝ → ℝ} (h : IsSolution unitParams vM N T I E M) {t : ℝ} (ht : 0 ≤ t) :
    E t = 1 / 2 + (E 0 - 1 / 2) * Real.exp (-t) := by
  have := ((wellPosed_and_estrogen_relaxation unitParams).2.1 vM N T I E M h).1 t ht
  norm_num [unitParams] at this
  exact this

/-- The transformation flux at `E* = 1 / 2` with unit parameters, `l₁ N E* (1 - k) = N / 4`. -/
example (n : ℝ) : unitParams.l₁ * n * (unitParams.p * (1 - unitParams.k) / unitParams.θ) *
    (1 - unitParams.k) = n / 4 := by
  rw [(wellPosed_and_estrogen_relaxation unitParams).2.2 n]
  norm_num [unitParams]
  ring

/-! ### An explicit tumor-free solution -/

-- `unitParams` without estrogen suppression of immune cells (`l₃ = 0`), immune activation by the
-- agent (`p_M = 0`) or production of the agent (`χ = 0`).
private noncomputable def tumorFreeParams : Params :=
  { unitParams with
    l₃ := 0
    pM := 0
    χ := 0
    l₃_nonneg := le_rfl
    pM_nonneg := le_rfl
    χ_nonneg := le_rfl }

/-- Without normal or tumor cells, the immune cells, estrogen and agent relax exponentially:
`I = amount 1 1 2`, `E = amount 1 (1/2) 3` and `M = amount 1 1 4` solve the model with constant
dosing `1`, where `amount k R A₀` solves `A' = R - k A`, `A(0) = A₀`. -/
example : IsSolution tumorFreeParams (fun _ => 1) (fun _ => 0) (fun _ => 0) (amount 1 1 2)
    (amount 1 (1 / 2) 3) (amount 1 1 4) where
  deriv_normal t _ := by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  deriv_tumor t _ := by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  deriv_immune t _ := by
    simpa [tumorFreeParams, unitParams] using (hasDerivAt_amount 1 1 2 t).hasDerivWithinAt
  deriv_estrogen t _ := by
    convert (hasDerivAt_amount 1 (1 / 2) 3 t).hasDerivWithinAt (s := Ici 0) using 1
    norm_num [tumorFreeParams, unitParams]
  deriv_drug t _ := by
    simpa [tumorFreeParams, unitParams] using (hasDerivAt_amount 1 1 4 t).hasDerivWithinAt

/-- The derivatives are taken within `[0, ∞)`, so values at `t < 0` are not constrained: the normal
cells `N(t) = min t 0`, which is `t` for `t < 0`, still give a solution. -/
example : IsSolution tumorFreeParams (fun _ => 1) (fun t => min t 0) (fun _ => 0) (amount 1 1 2)
    (amount 1 (1 / 2) 3) (amount 1 1 4) where
  deriv_normal t ht := by
    have h : HasDerivWithinAt (fun t : ℝ => min t 0) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr (fun s hs => min_eq_right hs)
        (min_eq_right ht)
    simpa [min_eq_right ht] using h
  deriv_tumor t ht := by
    simpa [min_eq_right ht] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  deriv_immune t _ := by
    simpa [tumorFreeParams, unitParams] using (hasDerivAt_amount 1 1 2 t).hasDerivWithinAt
  deriv_estrogen t _ := by
    convert (hasDerivAt_amount 1 (1 / 2) 3 t).hasDerivWithinAt (s := Ici 0) using 1
    norm_num [tumorFreeParams, unitParams]
  deriv_drug t _ := by
    simpa [tumorFreeParams, unitParams] using (hasDerivAt_amount 1 1 4 t).hasDerivWithinAt

/-! ### A zero half-saturation constant -/

-- `ξ = 0`, with immune source `s = 1`, agent production `χ = 1`, estrogen clearance `θ = 1`,
-- half-saturation constants `o = g = j_M = 1`, and every other parameter `0`.
private noncomputable def xiZeroParams : Params where
  a₁ := 0
  b₁ := 0
  d₁ := 0
  ε := 0
  l₁ := 0
  k := 0
  a₂ := 0
  d := 0
  b₂ := 0
  g₁ := 0
  md := 0
  s := 1
  r := 0
  o := 1
  g₂ := 0
  m := 0
  l₃ := 0
  g := 1
  pM := 0
  jM := 1
  p := 0
  θ := 1
  nM := 0
  χ := 1
  ξ := 0
  a₁_nonneg := le_rfl
  b₁_nonneg := le_rfl
  d₁_nonneg := le_rfl
  ε_nonneg := le_rfl
  l₁_nonneg := le_rfl
  k_nonneg := le_rfl
  k_le_one := zero_le_one
  a₂_nonneg := le_rfl
  d_nonneg := le_rfl
  b₂_nonneg := le_rfl
  g₁_nonneg := le_rfl
  md_nonneg := le_rfl
  s_nonneg := zero_le_one
  r_nonneg := le_rfl
  o_nonneg := zero_le_one
  g₂_nonneg := le_rfl
  m_nonneg := le_rfl
  l₃_nonneg := le_rfl
  g_nonneg := zero_le_one
  pM_nonneg := le_rfl
  jM_nonneg := zero_le_one
  p_nonneg := le_rfl
  θ_pos := zero_lt_one
  nM_nonneg := le_rfl
  χ_nonneg := zero_le_one
  ξ_nonneg := le_rfl

/-- With `ξ = 0` and the dosing schedule `0`, no solution has `I(0) = 0` and `M(0) = 1`, so none
starts from `(0, 0, 0, 0, 1) ∈ ℝ⁵₊`, although `o`, `g` and `j_M` are positive and the dosing is
continuous and non-negative: the hypothesis `0 < ξ` of the well-posedness part of
`wellPosed_and_estrogen_relaxation` cannot be dropped. Here `I(t) = t`, so `M' = M` for `t > 0`,
while at `t = 0` the term `χ M I / (ξ + I)` is `M(0) · 0 / 0 = 0` and `M'(0) = 0`. -/
example {N T I E M : ℝ → ℝ} (h : IsSolution xiZeroParams (fun _ => 0) N T I E M)
    (hI : I 0 = 0) (hM : M 0 = 1) : False := by
  have hId : ∀ t, 0 ≤ t → HasDerivWithinAt I 1 (Ici 0) t := fun t ht => by
    simpa [xiZeroParams] using h.deriv_immune t ht
  have hIt : ∀ t, 0 ≤ t → I t = t := by
    intro t ht
    have hc : ContinuousOn (fun s => I s - s) (Icc 0 t) := fun s hs =>
      ((hId s hs.1).continuousWithinAt.mono Icc_subset_Ici_self).sub continuousWithinAt_id
    have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s => I s - s) 0 (Ici s) s := fun s hs => by
      have := ((hId s hs.1).mono (Ici_subset_Ici.2 hs.1)).sub (hasDerivWithinAt_id s (Ici s))
      rw [sub_self] at this
      exact this
    have := constant_of_has_deriv_right_zero hc hd t ⟨ht, le_rfl⟩
    simp only [hI, sub_zero] at this
    linarith
  have hMd : ∀ t, 0 < t → HasDerivAt M (M t) t := fun t ht => by
    have := (h.deriv_drug t ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [hIt t ht.le] at this
    convert this using 1
    simp [xiZeroParams]
    field_simp
  have hM0 : HasDerivWithinAt M 0 (Ici 0) 0 := by
    simpa [xiZeroParams, hI] using h.deriv_drug 0 le_rfl
  -- Backward uniqueness on `[0, 1]` for `x' = x`: `M` is `g(t) = M(1) e^{t - 1}` there.
  set g : ℝ → ℝ := fun t => M 1 * Real.exp (t - 1) with hg_def
  have hg : ∀ t, HasDerivAt g (g t) t := fun t => by
    simpa [hg_def] using ((hasDerivAt_id' t).sub_const 1).exp.const_mul (M 1)
  have heq : EqOn M g (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ x => x) (s := fun _ => univ) (K := 1)
      (fun _ _ => LipschitzWith.id.lipschitzOnWith)
      (fun t ht => (h.deriv_drug t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hMd t ht.1).hasDerivWithinAt) (fun _ _ => trivial)
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
      (fun _ _ => trivial) (by simp [hg_def])
  have hMg : HasDerivWithinAt M (g 0) (Ici 0) 0 := by
    refine (hg 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq ⟨le_rfl, zero_le_one⟩)
    filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht using heq ht
  have h1 : g 0 = 1 := by rw [← heq ⟨le_rfl, zero_le_one⟩, hM]
  have := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hMg hM0
  rw [h1] at this
  exact one_ne_zero this

end DomainsTest.Biology.CancerGenomics.ERPositiveCombinedTherapy
