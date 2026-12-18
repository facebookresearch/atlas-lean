/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.NormalForm.Criteria

/-!
# Dividing an odd periodic curve by `sin` and lifting a nonvanishing curve through `exp`

* `NormalForm.divSin Z` is `Z t / sin t`, extended by `Z' t / cos t` where `sin t = 0`; it is `C¹`
  when `Z` is `C²` and vanishes where `sin` does (Hadamard's lemma).
* `NormalForm.exists_log_lift`: an even, `2π`-periodic, nowhere vanishing `C¹` curve `W` in `ℂ` is
  `exp ∘ L` for an even, `2π`-periodic `C¹` curve `L`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped Real

namespace MathlibExt.Geometry.FaryMilnor.NormalForm

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Hadamard's lemma.** A `C²` function `f` with `f a = 0` is `f x = (x - a) • g x` for a `C¹`
function `g` with `g a = f' a`. -/
private theorem exists_contDiff_eq_sub_smul [CompleteSpace F] {f : ℝ → F} (hf : ContDiff ℝ 2 f)
    {a : ℝ}
    (ha : f a = 0) :
    ∃ g : ℝ → F, ContDiff ℝ 1 g ∧ g a = deriv f a ∧ ∀ x, f x = (x - a) • g x := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  refine ⟨fun x => ∫ u in (0 : ℝ)..1, deriv f (a + u * (x - a)), ?_, ?_, ?_⟩
  · exact (hd.comp (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ => a + p.2 * (p.1 - a))
      ).parametric_intervalIntegral
  · simp
  · intro x
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u => f (a + u * (x - a)))
        ((x - a) • deriv f (a + u * (x - a))) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => a + u * (x - a)) (x - a) u := by
        simpa using ((hasDerivAt_id u).mul_const (x - a)).const_add a
      exact (hdiff _).hasDerivAt.scomp u h1
    have hint : IntervalIntegrable (fun u => (x - a) • deriv f (a + u * (x - a)))
        MeasureTheory.volume 0 1 :=
      (continuous_const.smul (hd.continuous.comp (by fun_prop))).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_smul, show a + 1 * (x - a) = x by ring,
      show a + 0 * (x - a) = a by ring, ha, sub_zero] at h
    exact h.symm

/-- **Division by the sine.** For a curve $Z$ and $t \in \mathbb{R}$, the vector
$Z(t) / \sin t$ when $\sin t \ne 0$, and $Z'(t) / \cos t$ when $\sin t = 0$. -/
def divSin (Z : ℝ → F) (t : ℝ) : F :=
  if Real.sin t = 0 then (Real.cos t)⁻¹ • deriv Z t else (Real.sin t)⁻¹ • Z t

/-- **Multiplying back by the sine.** If $Z(t) = 0$ whenever $\sin t = 0$, then $\sin t$ times
the quotient of $Z$ by the sine at $t$ (extended by $Z'(t) / \cos t$ where $\sin t = 0$) is
$Z(t)$. -/
theorem sin_smul_divSin {Z : ℝ → F} (h0 : ∀ t, Real.sin t = 0 → Z t = 0) (t : ℝ) :
    Real.sin t • divSin Z t = Z t := by
  unfold divSin
  split_ifs with h
  · rw [h, zero_smul, h0 t h]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

/-- **Smoothness of the quotient by the sine.** If $Z$ is of class $C^2$ and $Z(t) = 0$ whenever
$\sin t = 0$, then the quotient $Z(t) / \sin t$, extended by $Z'(t) / \cos t$ where $\sin t = 0$,
is of class $C^1$. -/
theorem contDiff_divSin [CompleteSpace F] {Z : ℝ → F} (hZ : ContDiff ℝ 2 Z)
    (h0 : ∀ t, Real.sin t = 0 → Z t = 0) : ContDiff ℝ 1 (divSin Z) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : Real.sin t = 0
  · obtain ⟨G, hG, hGt, hZG⟩ := exists_contDiff_eq_sub_smul hZ (h0 t ht)
    obtain ⟨S, hS, hSt, hsinS⟩ :=
      exists_contDiff_eq_sub_smul (f := Real.sin) (Real.contDiff_sin.of_le le_top) ht
    rw [Real.deriv_sin] at hSt
    have hSt0 : S t ≠ 0 := hSt ▸ cos_ne_zero_of_sin_eq_zero ht
    have hev : ∀ᶠ y in 𝓝 t, S y ≠ 0 := hS.continuous.continuousAt.eventually_ne hSt0
    have heq : divSin Z =ᶠ[𝓝 t] fun y => (S y)⁻¹ • G y := by
      filter_upwards [hev] with y hy
      by_cases hyt : y = t
      · subst hyt
        simp [divSin, ht, hSt, hGt]
      · have hsy : Real.sin y = (y - t) * S y := by rw [hsinS y, smul_eq_mul]
        have hsy0 : Real.sin y ≠ 0 := by
          rw [hsy]
          exact mul_ne_zero (sub_ne_zero.2 hyt) hy
        simp only [divSin, hsy0, ite_false]
        rw [hZG y, hsy, smul_smul, mul_inv_rev, mul_assoc,
          inv_mul_cancel₀ (sub_ne_zero.2 hyt), mul_one]
    exact ((hS.contDiffAt.inv hSt0).smul hG.contDiffAt).congr_of_eventuallyEq heq
  · have hev : ∀ᶠ y in 𝓝 t, Real.sin y ≠ 0 :=
      Real.continuous_sin.continuousAt.eventually_ne ht
    have heq : divSin Z =ᶠ[𝓝 t] fun y => (Real.sin y)⁻¹ • Z y := by
      filter_upwards [hev] with y hy
      simp [divSin, hy]
    exact ((Real.contDiff_sin.contDiffAt.inv ht).smul
      (hZ.contDiffAt.of_le (by norm_num))).congr_of_eventuallyEq heq

/-- **The quotient by the sine vanishes nowhere.** If $Z(t) \ne 0$ whenever $\sin t \ne 0$ and
$Z'(t) \ne 0$ whenever $\sin t = 0$, then the quotient $Z(t) / \sin t$, extended by
$Z'(t) / \cos t$ where $\sin t = 0$, vanishes nowhere. -/
theorem divSin_ne_zero {Z : ℝ → F} (h1 : ∀ t, Real.sin t ≠ 0 → Z t ≠ 0)
    (h2 : ∀ t, Real.sin t = 0 → deriv Z t ≠ 0) (t : ℝ) : divSin Z t ≠ 0 := by
  unfold divSin
  split_ifs with h
  · exact smul_ne_zero (inv_ne_zero (cos_ne_zero_of_sin_eq_zero h)) (h2 t h)
  · exact smul_ne_zero (inv_ne_zero h) (h1 t h)

/-- **The quotient of an odd curve by the sine is even.** If $Z(-t) = -Z(t)$ for every $t$, then
the quotient $Z(t) / \sin t$, extended by $Z'(t) / \cos t$ where $\sin t = 0$, takes the same value
at $-t$ and at $t$. -/
theorem divSin_neg {Z : ℝ → F} (hodd : ∀ t, Z (-t) = -Z t) (t : ℝ) :
    divSin Z (-t) = divSin Z t := by
  simp only [divSin, Real.sin_neg, Real.cos_neg, neg_eq_zero, deriv_neg_of_odd hodd, hodd]
  split_ifs with h
  · rfl
  · rw [inv_neg, neg_smul_neg]

/-- **Periodicity of the quotient by the sine.** If $Z$ is $2\pi$-periodic, so is the quotient
$Z(t) / \sin t$, extended by $Z'(t) / \cos t$ where $\sin t = 0$. -/
theorem divSin_periodic {Z : ℝ → F} (hper : Periodic Z period) : Periodic (divSin Z) period := by
  intro t
  have hd := hper.deriv t
  unfold divSin
  rw [hd, hper t, show period = 2 * π from rfl, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- **Lifting through the exponential.** If $W \colon \mathbb{R} \to \mathbb{C}$ is of class $C^1$,
vanishes nowhere, is even and $2\pi$-periodic, then $W = \exp \circ L$ for a curve
$L \colon \mathbb{R} \to \mathbb{C}$ of class $C^1$ that is even and $2\pi$-periodic. -/
theorem exists_log_lift {W : ℝ → ℂ} (hW : ContDiff ℝ 1 W) (hW0 : ∀ t, W t ≠ 0)
    (heven : ∀ t, W (-t) = W t) (hper : Periodic W period) :
    ∃ L : ℝ → ℂ, ContDiff ℝ 1 L ∧ (∀ t, Complex.exp (L t) = W t) ∧ (∀ t, L (-t) = L t) ∧
      Periodic L period := by
  set q : ℝ → ℂ := fun t => deriv W t / W t with hq
  have hqc : Continuous q := (hW.continuous_deriv le_rfl).div hW.continuous hW0
  set L : ℝ → ℂ := fun t => Complex.log (W 0) + ∫ u in (0 : ℝ)..t, q u with hL
  have hLd : ∀ t, HasDerivAt L (q t) t := fun t =>
    ((hqc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hLdiff : Differentiable ℝ L := fun t => (hLd t).differentiableAt
  have hLderiv : deriv L = q := funext fun t => (hLd t).deriv
  have hLc : ContDiff ℝ 1 L := contDiff_one_iff_deriv.2 ⟨hLdiff, hLderiv ▸ hqc⟩
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  have hLeven : ∀ t, L (-t) = L t := by
    have hqodd : ∀ t, q (-t) = -q t := by
      intro t
      simp only [hq, deriv_neg_of_even heven, heven, neg_div]
    have hψ : ∀ t, HasDerivAt (fun t => L (-t) - L t) 0 t := by
      intro t
      have h1 : HasDerivAt (fun t => L (-t) - L t) ((-1 : ℝ) • q (-t) - q t) t :=
        ((hLd (-t)).scomp t (hasDerivAt_neg t)).sub (hLd t)
      convert h1 using 1
      rw [hqodd]
      simp
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hψ t).differentiableAt)
      (fun t => (hψ t).deriv) t 0
    simp only [neg_zero, sub_self] at this
    exact sub_eq_zero.1 this
  refine ⟨L, hLc, ?_, hLeven, ?_⟩
  · have hφ : ∀ t, HasDerivAt (fun t => W t * Complex.exp (-L t)) 0 t := by
      intro t
      have h1 : HasDerivAt (fun t => W t * Complex.exp (-L t))
          (deriv W t * Complex.exp (-L t) + W t * (Complex.exp (-L t) * -q t)) t :=
        (hWd t).hasDerivAt.mul ((hLd t).neg.cexp)
      convert h1 using 1
      simp only [hq]
      field_simp [hW0 t]
      ring
    intro t
    have hconst := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
      (fun t => (hφ t).deriv) t 0
    have h0 : W 0 * Complex.exp (-L 0) = 1 := by
      simp [hL, Complex.exp_neg, Complex.exp_log (hW0 0), hW0 0]
    rw [h0, Complex.exp_neg] at hconst
    exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero (L t))).1 hconst).symm
  · have hqper : Periodic q period := fun t => by
      simp only [hq, hper.deriv t, hper t]
    have hψ : ∀ t, HasDerivAt (fun t => L (t + period) - L t) 0 t := by
      intro t
      have h1 : HasDerivAt (fun t => L (t + period) - L t) (q (t + period) - q t) t :=
        ((hLd (t + period)).comp_add_const t period).sub (hLd t)
      convert h1 using 1
      rw [hqper, sub_self]
    intro t
    have h := is_const_of_deriv_eq_zero (fun t => (hψ t).differentiableAt)
      (fun t => (hψ t).deriv) t (-π)
    have e : -π + period = π := by
      simp only [period]
      ring
    simp only [e, hLeven π, sub_self] at h
    exact sub_eq_zero.1 h

end MathlibExt.Geometry.FaryMilnor.NormalForm
