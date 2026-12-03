/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TumorEstrogenFat
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Tests for the tumor–estrogen–fat model of ER-positive breast cancer
-/

open Filter Set Topology Real Domains.Biology.CancerGenomics.TumorEstrogenFat

namespace DomainsTest.Biology.CancerGenomics.TumorEstrogenFat

-- The parameter set with `k₁ = a₁ = m₁ = r = μ = α = 1`.
noncomputable def unitParams : Params :=
  ⟨1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩

/-- Without estrogen and fat, a constant tumor volume `T₀` is a solution, for any parameters. -/
example (p : Params) (T₀ : ℝ) : IsSolution p (fun _ => T₀) (fun _ => 0) (fun _ => 0) where
  deriv_tumor t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) T₀
  deriv_estrogen t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  deriv_fat t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)

/-- Only times `t ≥ 0` count and the derivative at `0` is one-sided: the curve with tumor volume
`T₀ + |t| - t`, which has a corner at `0`, is a solution. -/
example (p : Params) (T₀ : ℝ) :
    IsSolution p (fun t => T₀ + |t| - t) (fun _ => 0) (fun _ => 0) where
  deriv_tumor t ht := by
    have h : HasDerivWithinAt (fun t : ℝ => T₀ + |t| - t) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici (0 : ℝ)) T₀).congr
        (fun s hs => by simp [abs_of_nonneg (mem_Ici.1 hs)]) (by simp [abs_of_nonneg ht])
    simpa using h
  deriv_estrogen t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  deriv_fat t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)

-- Without tumor, the fat volume stays at `F₀` and the estrogen concentration relaxes to
-- `r F₀ / μ`: `E(t) = r F₀ / μ + (E₀ - r F₀ / μ) e^{-μ t}`.
noncomputable def relaxedEstrogen (p : Params) (E₀ F₀ t : ℝ) : ℝ :=
  p.r * F₀ / p.μ + (E₀ - p.r * F₀ / p.μ) * exp (-p.μ * t)

-- The tumor-free solution.
theorem isSolution_tumorFree (p : Params) (E₀ F₀ : ℝ) :
    IsSolution p (fun _ => 0) (relaxedEstrogen p E₀ F₀) (fun _ => F₀) where
  deriv_tumor t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  deriv_estrogen t _ := by
    have h := (((hasDerivAt_id t).const_mul (-p.μ)).exp.const_mul
      (E₀ - p.r * F₀ / p.μ)).const_add (p.r * F₀ / p.μ)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [relaxedEstrogen, id_eq, mul_one]
    field_simp [p.μ_pos.ne']
    ring
  deriv_fat t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) F₀

/-- The bound `limsup E ≤ r F₀ / μ` is attained: for the tumor-free solution
(`isSolution_tumorFree`), `E(t) → r F₀ / μ`, so the upper limit of `E` equals `r F₀ / μ`. -/
example (p : Params) (E₀ F₀ : ℝ) :
    limsup (relaxedEstrogen p E₀ F₀) atTop = p.r * F₀ / p.μ := by
  have h : Tendsto (fun t => exp (-p.μ * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 p.μ_pos))
  have h' := (h.const_mul (E₀ - p.r * F₀ / p.μ)).const_add (p.r * F₀ / p.μ)
  rw [mul_zero, add_zero] at h'
  exact h'.limsup_eq

/-- With no fat, estrogen washes out and the tumor stalls below its carrying capacity: for
`k₁ = a₁ = m₁ = r = μ = α = 1`, `T(t) = 2 / (3 + e^{-t})`, `E(t) = e^{-t}`, `F(t) = 0` is a
solution, with initial values `(1/2, 1, 0)`, and `T(t) → 2/3`, below `1/m₁ = 1`. -/
example : IsSolution unitParams (fun t => 2 / (3 + exp (-t))) (fun t => exp (-t)) (fun _ => 0) ∧
    Tendsto (fun t => 2 / (3 + exp (-t))) atTop (𝓝 (2 / 3)) := by
  refine ⟨⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩, ?_⟩
  · have hd : 3 + exp (-t) ≠ 0 := by positivity
    have h := (hasDerivAt_const t (2 : ℝ)).div ((hasDerivAt_neg t).exp.const_add 3) hd
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [unitParams]
    field_simp
    ring
  · refine ((hasDerivAt_neg t).exp.congr_deriv ?_).hasDerivWithinAt
    simp [unitParams]
  · simpa [unitParams] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  · have h : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have h' := (tendsto_const_nhds (x := (2 : ℝ))).div (h.const_add 3) (by norm_num)
    rwa [add_zero] at h'

/-- The parameter set of the remark on the source's proof: `k₁ = a₁ = m₁ = r = μ = α = 1` and
`(T₀, E₀, F₀) = (2, 0, 1)`. There is a solution; for every solution the tumor volume converges to
a limit `L` with `1/m₁ = 1 < L ≤ 2`, so `limsup T > 1/m₁`, and `T'(0) > k₁ T₀ (1 - m₁ T₀)`. -/
example : (∃ T E F : ℝ → ℝ, IsSolution unitParams T E F ∧ T 0 = 2 ∧ E 0 = 0 ∧ F 0 = 1) ∧
    ∀ T E F : ℝ → ℝ, IsSolution unitParams T E F → T 0 = 2 → E 0 = 0 → F 0 = 1 →
      (∃ L, 1 < L ∧ L ≤ 2 ∧ Tendsto T atTop (𝓝 L)) ∧ 1 < limsup T atTop ∧
        1 * T 0 * (1 - 1 * T 0) < derivWithin T (Ici 0) 0 := by
  obtain ⟨hex, -, hall⟩ := isSolution_spec unitParams (T₀ := 2) (E₀ := 0) (F₀ := 1)
    (by norm_num) le_rfl zero_le_one
  refine ⟨hex, fun T E F h hT hE hF => ?_⟩
  obtain ⟨-, -, -, hTle, -, h25, hlim⟩ := hall T E F h hT hE hF
  have hm : (1 : ℝ) / unitParams.m₁ = 1 := by simp [unitParams]
  obtain ⟨⟨L, hL, hTL⟩, hsup⟩ := hlim (by rw [hm]; norm_num)
  refine ⟨⟨L, by rwa [hm] at hL, ?_, hTL⟩, by rwa [hm] at hsup, ?_⟩
  · refine le_of_tendsto hTL (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    have := hTle t ht
    rwa [hm, show max (2 : ℝ) 1 = 2 by norm_num] at this
  · have := h25 0 le_rfl (by rw [hm, hT]; norm_num)
    simpa [unitParams] using this

end DomainsTest.Biology.CancerGenomics.TumorEstrogenFat
