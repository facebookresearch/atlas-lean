/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.RussellCoordinates

/-! # Passing from a period transformation on a cusp branch to the canonical degree-29 map -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103.Selector
open Set Filter Legendre14 Real
open scoped Topology
noncomputable section

def L : ℝ := 1 / (Real.sqrt 2 * Real.pi)

/- A transformation of `F` and the multiplier equation force equality of the derivatives of
the two period ratios. An integration constant still has to be fixed at the cusp. -/
private theorem diffPeriod_zero {A : ℝ → ℝ} {N p x : ℝ}
    (hx : x ∈ Ioo 0 1) (ha : A x ∈ Ioo 0 1) (da : HasDerivAt A p x)
    (ff : F x = N * F (A x)) (hm : N ^ 2 * (x * (1 - x) * p) = 29 * (A x * (1 - A x))) :
    HasDerivAt (fun t => ratio (A t) - 29*ratio t) 0 x := by
  have h := ((ratio_hasDerivAt ha).comp x da).sub ((ratio_hasDerivAt hx).const_mul 29)
  let X := x*(1-x)
  let Y := A x*(1-A x)
  have hn : N ≠ 0 := by intro he; rw [he,zero_mul] at ff; linarith [one_le_period hx]
  have h1 : 0 < F (A x) := by linarith [one_le_period ha]
  have h2 : 0 < F x := by linarith [one_le_period hx]
  have X0 : X ≠ 0 := mul_ne_zero hx.1.ne' (by linarith [hx.2])
  have Y0 : Y ≠ 0 := mul_ne_zero ha.1.ne' (by linarith [ha.2])
  change HasDerivAt (fun t => ratio (A t) - 29*ratio t)
    (-L / (Y * F (A x)^2) * p - 29 * (-L / (X*F x^2))) x at h
  have hh : p * (X*F x^2) = 29*(Y*F (A x)^2) := by
    change N^2 * (X*p) = 29*Y at hm
    rw [ff]; linear_combination (F (A x))^2 * hm
  apply h.congr_deriv
  apply sub_eq_zero.mpr
  calc _ = ((-L)* (p*(X*F x^2))) / ((Y*F (A x)^2)*(X*F x^2)) := by field_simp
    _ = _ := by rw [hh]; field_simp

/- A convergent cusp relation for the multiplier fixes the actual degree-29 period branch,
not merely a solution of the same differential equation. -/
theorem period_relation_from_cusp {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (A Ad N : ℝ → ℝ)
    (ha : ∀ x ∈ Ioo (0 : ℝ) b, A x ∈ Ioo 0 1)
    (da : ∀ x ∈ Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (ff : ∀ x ∈ Ioo (0 : ℝ) b, F x = N x * F (A x))
    (hm : ∀ x ∈ Ioo (0 : ℝ) b, N x ^ 2 * (x * (1 - x) * Ad x) = 29 * (A x * (1 - A x)))
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝[>] 0))
    (hcusp : Tendsto (fun t => ratio t - L * (Real.log 64 - Real.log t)) (𝓝[>] 0) (𝓝 0))
    (hnorm : Tendsto (fun t => A t / t ^ 29) (𝓝[>] 0) (𝓝 ((64 : ℝ) ^ 28)⁻¹)) :
    ∀ x ∈ Ioo (0:ℝ) b, degree29Map (A x) = x := by
  have ev := Ioo_mem_nhdsGT hb
  have hn0 : (0:ℝ) < ((64:ℝ)^28)⁻¹ := by positivity
  have hl := (Real.continuousAt_log hn0.ne').tendsto.comp hnorm
  have hlim := ((hcusp.comp hA0).sub (hcusp.const_mul 29)).sub (hl.const_mul L)
  have hval : 0-29*0-L*Real.log (((64:ℝ)^28)⁻¹) = 28*L*Real.log 64 := by
    rw [Real.log_inv,Real.log_pow]; push_cast; ring
  rw [hval] at hlim
  let D := fun t => ratio (A t) - 29*ratio t
  have htend : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have hlim' := hlim.sub_const (28*L*Real.log 64)
    rw [sub_self] at hlim'
    apply hlim'.congr'
    filter_upwards [ev] with t ht
    change (ratio (A t)-L*(Real.log 64 - Real.log (A t))) -
      29*(ratio t-L*(Real.log 64-Real.log t)) - L*Real.log (A t/t^29) - 28*L*Real.log 64 = _
    rw [Real.log_div (ha t ht).1.ne' (pow_ne_zero _ ht.1.ne'), Real.log_pow]
    dsimp [D]; ring
  have hder : ∀ x ∈ Ioo (0:ℝ) b, HasDerivAt D 0 x := fun x hx =>
    diffPeriod_zero ⟨hx.1,hx.2.trans_le hb1⟩ (ha x hx) (da x hx) (ff x hx) (hm x hx)
  intro x hx
  have he : D x = 0 := by
    have hev : (fun _ : ℝ => D x) =ᶠ[𝓝[>] 0] D := by
      filter_upwards [ev] with y hy
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
            (fun t ht => (hder t ht).deriv) hx hy
    exact tendsto_nhds_unique tendsto_const_nhds (htend.congr' hev.symm)
  apply ratio_strictAnti.injOn (degree29Map_spec (ha x hx)).1 ⟨hx.1,hx.2.trans_le hb1⟩
  rw [(degree29Map_spec (ha x hx)).2]; dsimp [D] at he; linarith

/- Knowing the Russell equation on a positive interval of the inverse branch suffices on the
whole canonical real branch; no continuation of a chosen algebraic root is needed. -/
theorem transfer_inverse_cusp_equation {P : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hP : ∀ z : ℝ × ℝ, AnalyticAt ℝ (fun w : ℝ × ℝ => P w.1 w.2) z)
    (A : ℝ → ℝ) (ha : ∀ x ∈ Ioo (0:ℝ) b, A x ∈ Ioo 0 1)
    (hen : ∀ x ∈ Ioo (0:ℝ) b, degree29Map (A x) = x)
    (hpoly : ∀ x ∈ Ioo (0:ℝ) b, P (Real.sqrt (A x*x)) (Real.sqrt ((1-A x)*(1-x))) = 0) :
    ∀ x ∈ Ioo (0:ℝ) 1, P (coordU x) (coordV x) = 0 := by
  let t₀ := b/2
  have ht₀ : t₀ ∈ Ioo (0:ℝ) b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let x₀ := A t₀
  have hx₀ : x₀ ∈ Ioo (0:ℝ) 1 := ha t₀ ht₀
  have germ := (degree29Map_analytic hx₀).continuousAt.eventually_mem
    (isOpen_Ioo.mem_nhds (show degree29Map x₀ ∈ Ioo (0:ℝ) b from (hen t₀ ht₀) ▸ ht₀))
  apply continue_modular_equation hx₀ hP
  filter_upwards [germ,isOpen_Ioo.mem_nhds hx₀] with x hg hx
  let y := degree29Map x
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hg.1,hg.2.trans_le hb1⟩
  have hA : A y = x := by
    apply ratio_strictAnti.injOn (ha y hg) hx
    have h1 := (degree29Map_spec (ha y hg)).2
    rw [hen y hg] at h1
    linarith [(degree29Map_spec hx).2]
  simpa only [hA] using hpoly y hg

end
end Ramanujan1103.Selector

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
