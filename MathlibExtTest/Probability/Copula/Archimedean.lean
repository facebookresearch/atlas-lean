/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Copula.Archimedean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set MathlibExt.Probability

namespace MathlibExtTest.Probability.Copula.Archimedean

-- The Clayton generator with parameter `1` is continuous and strictly decreasing on `(0, 1]`.
private theorem clayton_cont : ContinuousOn (fun t : ℝ => t⁻¹ - 1) (Ioc 0 1) :=
  (continuousOn_inv₀.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) => ne_of_gt hx.1).sub continuousOn_const

private theorem clayton_anti : StrictAntiOn (fun t : ℝ => t⁻¹ - 1) (Ioc 0 1) := fun _ ha _ hb hab =>
  sub_lt_sub_right (inv_strictAntiOn ha.1 hb.1 hab) 1

-- `ψ(u) + ψ(v) < ψ(0) = ∞` for the Clayton generator: a witness `w`.
private theorem clayton_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∃ w ∈ Ioc (0 : ℝ) 1, (u⁻¹ - 1) + (v⁻¹ - 1) < w⁻¹ - 1 := by
  have hs : 0 < u⁻¹ + v⁻¹ := by positivity
  refine ⟨(u⁻¹ + v⁻¹ + 1)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  rw [inv_inv]
  linarith

/-- **Clayton copula with parameter `1`.** For the generator `ψ(t) = t⁻¹ - 1` and
`u, v ∈ (0, 1)`, the Archimedean copula is `C(u, v) = u v / (u + v - u v)`. -/
example {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v = u * v / (u + v - u * v) := by
  obtain ⟨hC, hψ⟩ := generator_archimedeanCopula clayton_cont clayton_anti (by norm_num)
    ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ (clayton_lt hu.1 hv.1)
  have hC0 := hC.1
  have hd : 0 < u + v - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  set C := archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v
  have h : C⁻¹ = u⁻¹ + v⁻¹ - 1 := by linarith
  have hu0 : u ≠ 0 := hu.1.ne'
  have hv0 : v ≠ 0 := hv.1.ne'
  have h2 : C⁻¹ = (u + v - u * v) / (u * v) := by
    rw [h]
    field_simp
    ring
  rw [← inv_inv C, h2, inv_div]

/-- **The Clayton conditional distribution function.** For `ψ(t) = t⁻¹ - 1` and `u, v ∈ (0, 1)`,
`h_{C|T}(v | u) = ψ'(u) / ψ'(C(u, v)) = C(u, v)² / u²`, which is `v² / (u + v - u v)²`. -/
example {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u' => archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u' v)
      (archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v ^ 2 / u ^ 2) u := by
  obtain ⟨hC, -⟩ := generator_archimedeanCopula clayton_cont clayton_anti (by norm_num)
    ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ (clayton_lt hu.1 hv.1)
  set C := archimedeanCopula (fun t : ℝ => t⁻¹ - 1) u v
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t : ℝ => t⁻¹ - 1) (-(x ^ 2)⁻¹) x := fun x hx =>
    (hasDerivAt_inv hx).sub_const 1
  have h := (hasDerivAt_archimedeanCopula clayton_cont clayton_anti (by norm_num) hu hv
    (clayton_lt hu.1 hv.1)).1 (hderiv u hu.1.ne').differentiableAt
    (hderiv C hC.1.ne').differentiableAt (by rw [(hderiv C hC.1.ne').deriv]; simp [hC.1.ne'])
  rw [(hderiv u hu.1.ne').deriv, (hderiv C hC.1.ne').deriv] at h
  convert h using 1
  field_simp

/-- **The independence copula is Archimedean.** For the generator `ψ(t) = -log t` and
`u, v ∈ (0, 1]`, the Archimedean copula is `u v`. -/
example {u v : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    archimedeanCopula (fun t : ℝ => -Real.log t) u v = u * v := by
  have hcont : ContinuousOn (fun t : ℝ => -Real.log t) (Ioc 0 1) :=
    (Real.continuousOn_log.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) =>
      (ne_of_gt hx.1 : x ≠ 0)).neg
  have hanti : StrictAntiOn (fun t : ℝ => -Real.log t) (Ioc 0 1) := fun a ha b hb hab =>
    neg_lt_neg (Real.log_lt_log ha.1 hab)
  have hlt : ∃ w ∈ Ioc (0 : ℝ) 1, -Real.log u + -Real.log v < -Real.log w := by
    have huv : 0 < u * v := mul_pos hu.1 hv.1
    refine ⟨u * v / 2, ⟨div_pos huv two_pos, ?_⟩, ?_⟩
    · nlinarith [hu.1, hu.2, hv.1, hv.2]
    · rw [Real.log_div huv.ne' (by norm_num), Real.log_mul hu.1.ne' hv.1.ne']
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨hC, hψ⟩ := generator_archimedeanCopula hcont hanti (by simp) hu hv hlt
  have huv : u * v ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hu.1 hv.1, by nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
  refine hanti.injOn hC huv ?_
  show -Real.log _ = -Real.log (u * v)
  rw [hψ, Real.log_mul hu.1.ne' hv.1.ne']
  ring

end MathlibExtTest.Probability.Copula.Archimedean
