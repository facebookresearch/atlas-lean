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
one-sided convention at `t = 0`; and, for each of the half-saturation constants `o`, `g`, `j_M`
and `ξ`, parameters with that constant `0` and the other three positive, a continuous
non-negative dosing schedule and an initial state in `ℝ⁵₊` from which no solution starts. It also
checks positive invariance with `ξ = 0`, with an explicit solution showing that this case is not
vacuous, and uniqueness and invariance for the discontinuous step schedule `1_{[1, ∞)}`. -/

open Set Filter Topology Domains.Biology.CancerGenomics.ERPositiveCombinedTherapy
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount hasDerivAt_amount)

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
  have hw := wellPosed_and_estrogen_relaxation unitParams
  obtain ⟨N, T, I, E, M, h, hN, hT, hI, hE, hM⟩ := hw.1 zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (fun _ => 1) continuousOn_const (fun _ _ => zero_le_one) 1 1 1 1 1 zero_le_one
    zero_le_one zero_le_one zero_le_one zero_le_one
  refine ⟨N, T, I, E, M, h, hN, hT, hI, hE, hM, fun t ht => ?_⟩
  exact hw.2.2.1 (fun _ => 1) (fun _ _ => zero_le_one) N T I E M h 0 le_rfl
    (by rw [hN]; exact zero_le_one) (by rw [hT]; exact zero_le_one)
    (by rw [hI]; exact zero_le_one) (by rw [hE]; exact zero_le_one)
    (by rw [hM]; exact zero_le_one) t ht

/-- With unit parameters, `E* = p (1 - k) / θ = 1 / 2`, and for every dosing schedule the estrogen
of every solution is `E(t) = 1/2 + (E(0) - 1/2) e^{-t}` for `t ≥ 0`. -/
example {vM N T I E M : ℝ → ℝ} (h : IsSolution unitParams vM N T I E M) {t : ℝ} (ht : 0 ≤ t) :
    E t = 1 / 2 + (E 0 - 1 / 2) * Real.exp (-t) := by
  have := ((wellPosed_and_estrogen_relaxation unitParams).2.2.2.1 vM N T I E M h).1 t ht
  norm_num [unitParams] at this
  exact this

/-- The transformation flux at `E* = 1 / 2` with unit parameters, `l₁ N E* (1 - k) = N / 4`. -/
example (n : ℝ) : unitParams.l₁ * n * (unitParams.p * (1 - unitParams.k) / unitParams.θ) *
    (1 - unitParams.k) = n / 4 := by
  rw [(wellPosed_and_estrogen_relaxation unitParams).2.2.2.2 n]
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

/-! ### Zero half-saturation constants -/

-- No function has right derivative `0` and value `1` at `0` and derivative `c u` with `c ≠ 0` at
-- every `t > 0`: on `[0, 1]` it would be `u(1) e^{c (t - 1)}`, with right derivative `c` at `0`.
private theorem false_of_deriv_jump {u : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hu : u 0 = 1)
    (h0 : HasDerivWithinAt u 0 (Ici 0) 0) (hd : ∀ t, 0 < t → HasDerivAt u (c * u t) t) :
    False := by
  set g : ℝ → ℝ := fun t => u 1 * Real.exp (c * (t - 1)) with hg_def
  have hg : ∀ t, HasDerivAt g (c * g t) t := fun t => by
    have := (((hasDerivAt_id' t).sub_const 1).const_mul c).exp.const_mul (u 1)
    convert this using 1
    simp only [hg_def]
    ring
  have hlip : LipschitzWith ⟨|c|, abs_nonneg c⟩ fun x : ℝ => c * x :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      rfl
  have hcont : ContinuousOn u (Icc 0 1) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | htpos
    · exact h0.continuousWithinAt.mono Icc_subset_Ici_self
    · exact (hd t htpos).continuousAt.continuousWithinAt
  have heq : EqOn u g (Icc 0 1) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ x => c * x) (s := fun _ => univ)
      (fun _ _ => hlip.lipschitzOnWith) hcont (fun t ht => (hd t ht.1).hasDerivWithinAt)
      (fun _ _ => trivial) (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt) (fun _ _ => trivial) (by simp [hg_def])
  have hug : HasDerivWithinAt u (c * g 0) (Ici 0) 0 := by
    refine (hg 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (heq ⟨le_rfl, zero_le_one⟩)
    filter_upwards [Icc_mem_nhdsGE zero_lt_one] with t ht using heq ht
  have h1 : g 0 = 1 := by rw [← heq ⟨le_rfl, zero_le_one⟩, hu]
  have := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hug h0
  rw [h1, mul_one] at this
  exact hc this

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
starts from `(0, 0, 0, 0, 1) ∈ ℝ⁵₊`, although `o`, `g` and `j_M` are positive: `I(t) = t`, so
`M' = M` for `t > 0`, while at `t = 0` the term `χ M I / (ξ + I)` is `M(0) · 0 / 0 = 0`, so
`M'(0) = 0`. -/
example {N T I E M : ℝ → ℝ} (h : IsSolution xiZeroParams (fun _ => 0) N T I E M)
    (hI : I 0 = 0) (hM : M 0 = 1) : False := by
  have hIt : ∀ t, 0 ≤ t → I t = t := fun t ht =>
    eq_of_has_deriv_right_eq (f' := fun _ => 1) (g := id)
      (fun s hs => by
        simpa [xiZeroParams] using (h.deriv_immune s hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s _ => hasDerivWithinAt_id s (Ici s))
      (fun s hs => (h.deriv_immune s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      continuous_id.continuousOn hI t ⟨ht, le_rfl⟩
  refine false_of_deriv_jump one_ne_zero hM ?_ fun t ht => ?_
  · simpa [xiZeroParams, hI] using h.deriv_drug 0 le_rfl
  · have := (h.deriv_drug t ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [hIt t ht.le] at this
    convert this using 1
    simp [xiZeroParams]
    field_simp

-- `o = 0`, with `a₁ = l₁ = r = p = θ = 1`, `g = j_M = ξ = 1`, and every other parameter `0`.
private noncomputable def oZeroParams : Params :=
  { xiZeroParams with
    a₁ := 1, l₁ := 1, s := 0, r := 1, o := 0, p := 1, χ := 0, ξ := 1
    a₁_nonneg := zero_le_one, l₁_nonneg := zero_le_one, s_nonneg := le_rfl
    r_nonneg := zero_le_one, o_nonneg := le_rfl, p_nonneg := zero_le_one, χ_nonneg := le_rfl
    ξ_nonneg := zero_le_one }

/-- With `o = 0` and the dosing schedule `0`, no solution has `N(0) = 1`, `T(0) = 0`, `I(0) = 1` and
`E(0) = 1`, so none starts from `(1, 0, 1, 1, 0) ∈ ℝ⁵₊`, although `g`, `j_M` and `ξ` are positive:
`E = N = 1` and `T(t) = t`, so `I' = I` for `t > 0`, while at `t = 0` the term `r I T / (o + T)` is
`I(0) · 0 / 0 = 0`, so `I'(0) = 0`. -/
example {N T I E M : ℝ → ℝ} (h : IsSolution oZeroParams (fun _ => 0) N T I E M)
    (hN : N 0 = 1) (hT : T 0 = 0) (hI : I 0 = 1) (hE : E 0 = 1) : False := by
  have hEt : ∀ t, 0 ≤ t → E t = 1 := fun t ht => by
    have := ((wellPosed_and_estrogen_relaxation oZeroParams).2.2.2.1 _ N T I E M h).1 t ht
    rw [this, hE]
    norm_num [oZeroParams, xiZeroParams]
  have hNt : ∀ t, 0 ≤ t → N t = 1 := fun t ht =>
    eq_of_has_deriv_right_eq (f' := fun _ => 0) (g := fun _ => 1)
      (fun s hs => by simpa [oZeroParams, xiZeroParams, hEt s hs.1] using
        (h.deriv_normal s hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s _ => hasDerivWithinAt_const s (Ici s) 1)
      (fun s hs => (h.deriv_normal s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      continuousOn_const hN t ⟨ht, le_rfl⟩
  have hTt : ∀ t, 0 ≤ t → T t = t := fun t ht =>
    eq_of_has_deriv_right_eq (f' := fun _ => 1) (g := id)
      (fun s hs => by simpa [oZeroParams, xiZeroParams, hEt s hs.1, hNt s hs.1] using
        (h.deriv_tumor s hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s _ => hasDerivWithinAt_id s (Ici s))
      (fun s hs => (h.deriv_tumor s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      continuous_id.continuousOn hT t ⟨ht, le_rfl⟩
  refine false_of_deriv_jump one_ne_zero hI ?_ fun t ht => ?_
  · simpa [oZeroParams, xiZeroParams, hT] using h.deriv_immune 0 le_rfl
  · have := (h.deriv_immune t ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [hTt t ht.le] at this
    convert this using 1
    simp [oZeroParams, xiZeroParams]
    field_simp

-- `g = 0`, with `l₃ = p = θ = 1`, `o = j_M = ξ = 1`, and every other parameter `0`.
private noncomputable def gZeroParams : Params :=
  { xiZeroParams with
    s := 0, l₃ := 1, g := 0, p := 1, χ := 0, ξ := 1
    s_nonneg := le_rfl, l₃_nonneg := zero_le_one, g_nonneg := le_rfl, p_nonneg := zero_le_one
    χ_nonneg := le_rfl, ξ_nonneg := zero_le_one }

/-- With `g = 0` and the dosing schedule `0`, no solution has `I(0) = 1` and `E(0) = 0`, so none
starts from `(0, 0, 1, 0, 0) ∈ ℝ⁵₊`, although `o`, `j_M` and `ξ` are positive:
`E(t) = 1 - e^{-t} > 0` for `t > 0`, so `I' = -I` there, while at `t = 0` the term
`l₃ I E / (g + E)` is `I(0) · 0 / 0 = 0`, so `I'(0) = 0`. -/
example {N T I E M : ℝ → ℝ} (h : IsSolution gZeroParams (fun _ => 0) N T I E M)
    (hI : I 0 = 1) (hE : E 0 = 0) : False := by
  have hEt : ∀ t, 0 < t → E t ≠ 0 := fun t ht => by
    have h1 := ((wellPosed_and_estrogen_relaxation gZeroParams).2.2.2.1 _ N T I E M h).1 t ht.le
    have h2 : Real.exp (-gZeroParams.θ * t) < 1 :=
      Real.exp_lt_one_iff.2 (by simp only [gZeroParams, xiZeroParams]; linarith)
    have h3 : gZeroParams.p * (1 - gZeroParams.k) / gZeroParams.θ = 1 := by
      norm_num [gZeroParams, xiZeroParams]
    rw [h1, hE, h3]
    apply ne_of_gt
    linarith
  refine false_of_deriv_jump (c := -1) (by norm_num) hI ?_ fun t ht => ?_
  · simpa [gZeroParams, xiZeroParams, hE] using h.deriv_immune 0 le_rfl
  · have := (h.deriv_immune t ht.le).hasDerivAt (Ici_mem_nhds ht)
    convert this using 1
    simp [gZeroParams, xiZeroParams, hEt t ht]

-- `j_M = 0`, with `p_M = θ = 1`, `o = g = ξ = 1`, and every other parameter `0`.
private noncomputable def jMZeroParams : Params :=
  { xiZeroParams with
    s := 0, pM := 1, jM := 0, χ := 0, ξ := 1
    s_nonneg := le_rfl, pM_nonneg := zero_le_one, jM_nonneg := le_rfl, χ_nonneg := le_rfl
    ξ_nonneg := zero_le_one }

/-- With `j_M = 0` and the dosing schedule `1`, no solution has `I(0) = 1` and `M(0) = 0`, so none
starts from `(0, 0, 1, 0, 0) ∈ ℝ⁵₊`, although `o`, `g` and `ξ` are positive: `M(t) = t`, so
`I' = I` for `t > 0`, while at `t = 0` the term `p_M I M / (j_M + M)` is `I(0) · 0 / 0 = 0`, so
`I'(0) = 0`. -/
example {N T I E M : ℝ → ℝ} (h : IsSolution jMZeroParams (fun _ => 1) N T I E M)
    (hI : I 0 = 1) (hM : M 0 = 0) : False := by
  have hMt : ∀ t, 0 ≤ t → M t = t := fun t ht =>
    eq_of_has_deriv_right_eq (f' := fun _ => 1) (g := id)
      (fun s hs => by
        simpa [jMZeroParams, xiZeroParams] using (h.deriv_drug s hs.1).mono (Ici_subset_Ici.2 hs.1))
      (fun s _ => hasDerivWithinAt_id s (Ici s))
      (fun s hs => (h.deriv_drug s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      continuous_id.continuousOn hM t ⟨ht, le_rfl⟩
  refine false_of_deriv_jump one_ne_zero hI ?_ fun t ht => ?_
  · simpa [jMZeroParams, xiZeroParams, hM] using h.deriv_immune 0 le_rfl
  · have := (h.deriv_immune t ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [hMt t ht.le] at this
    convert this using 1
    simp [jMZeroParams, xiZeroParams]
    field_simp

/-! ### Invariance without positivity, and uniqueness and invariance without continuity -/

/-- Positive invariance needs no positive half-saturation constants: with `ξ = 0` and the dosing
schedule `0`, `(N, T, I, E, M)(t) = (0, 0, 1 + t, 0, e^t)` is a solution, and every solution whose
state lies in `ℝ⁵₊` at a time `t₀ ≥ 0` stays in `ℝ⁵₊` at every later time. -/
example : IsSolution xiZeroParams (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun t => 1 + t)
      (fun _ => 0) Real.exp ∧
    ∀ N T I E M : ℝ → ℝ, IsSolution xiZeroParams (fun _ => 0) N T I E M → ∀ t₀, 0 ≤ t₀ →
      0 ≤ N t₀ → 0 ≤ T t₀ → 0 ≤ I t₀ → 0 ≤ E t₀ → 0 ≤ M t₀ →
      ∀ t, t₀ ≤ t → 0 ≤ N t ∧ 0 ≤ T t ∧ 0 ≤ I t ∧ 0 ≤ E t ∧ 0 ≤ M t := by
  refine ⟨⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t ht => ?_⟩,
    (wellPosed_and_estrogen_relaxation xiZeroParams).2.2.1 _ fun _ _ => le_rfl⟩
  · simpa [xiZeroParams] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · simpa [xiZeroParams] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · convert ((hasDerivAt_id' t).const_add (1 : ℝ)).hasDerivWithinAt (s := Ici 0) using 1
    simp [xiZeroParams]
  · simpa [xiZeroParams] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · have h1 : (1 : ℝ) + t ≠ 0 := by positivity
    convert (Real.hasDerivAt_exp t).hasDerivWithinAt (s := Ici 0) using 1
    simp [xiZeroParams]
    field_simp

/-- Uniqueness and positive invariance assume no continuity of the dosing schedule: they apply to
the step schedule `1_{[1, ∞)}`, which is not continuous on `[0, ∞)`. -/
example : ¬ ContinuousOn (Set.indicator (Ici (1 : ℝ)) fun _ => (1 : ℝ)) (Ici 0) ∧
    (∀ N T I E M N' T' I' E' M' : ℝ → ℝ,
      IsSolution unitParams (Set.indicator (Ici 1) fun _ => 1) N T I E M →
      IsSolution unitParams (Set.indicator (Ici 1) fun _ => 1) N' T' I' E' M' →
      0 ≤ N 0 → 0 ≤ T 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ M 0 →
      N' 0 = N 0 → T' 0 = T 0 → I' 0 = I 0 → E' 0 = E 0 → M' 0 = M 0 →
      ∀ t, 0 ≤ t → N' t = N t ∧ T' t = T t ∧ I' t = I t ∧ E' t = E t ∧ M' t = M t) ∧
    ∀ N T I E M : ℝ → ℝ, IsSolution unitParams (Set.indicator (Ici 1) fun _ => 1) N T I E M →
      ∀ t₀, 0 ≤ t₀ → 0 ≤ N t₀ → 0 ≤ T t₀ → 0 ≤ I t₀ → 0 ≤ E t₀ → 0 ≤ M t₀ →
      ∀ t, t₀ ≤ t → 0 ≤ N t ∧ 0 ≤ T t ∧ 0 ≤ I t ∧ 0 ≤ E t ∧ 0 ≤ M t := by
  have hstep : ∀ t : ℝ, 0 ≤ t → 0 ≤ Set.indicator (Ici (1 : ℝ)) (fun _ => (1 : ℝ)) t :=
    fun t _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t
  refine ⟨fun hc => ?_, (wellPosed_and_estrogen_relaxation unitParams).2.1 zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one _ hstep,
    (wellPosed_and_estrogen_relaxation unitParams).2.2.1 _ hstep⟩
  -- By the intermediate value theorem on `[0, 1]`, the schedule would take the value `1 / 2`.
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one (hc.mono Icc_subset_Ici_self)
    (show (1 / 2 : ℝ) ∈ Icc (Set.indicator (Ici (1 : ℝ)) (fun _ => (1 : ℝ)) 0)
      (Set.indicator (Ici (1 : ℝ)) (fun _ => (1 : ℝ)) 1) by norm_num)
  by_cases h1 : x ∈ Ici (1 : ℝ)
  · rw [Set.indicator_of_mem h1] at hx
    norm_num at hx
  · rw [Set.indicator_of_notMem h1] at hx
    norm_num at hx

end DomainsTest.Biology.CancerGenomics.ERPositiveCombinedTherapy
