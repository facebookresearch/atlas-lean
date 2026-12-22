/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistepOrderConditions
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Positivity

/-! # Uniform consistency conditions for linear multistep methods -/

@[expose] public section

open Finset Set

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

variable {k : ℕ}

private theorem exists_first_window_step (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ h ≤ 1 ∧ (k : ℝ) * h ≤ 1 := by
  let h := min (δ / 2) (1 / ((k : ℝ) + 1))
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have hp : 0 < h := lt_min (half_pos hδ) (div_pos zero_lt_one hd)
  have hsmall : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hfit := (le_div_iff₀ hd).mp (min_le_right (δ / 2) (1 / ((k : ℝ) + 1)))
  change h * ((k : ℝ) + 1) ≤ 1 at hfit
  refine ⟨h, hp, hsmall, ?_, ?_⟩
  · nlinarith [mul_nonneg hp.le (Nat.cast_nonneg k)]
  · nlinarith

private theorem monomial_curve (q : ℕ) :
    IsIntegralCurveOn (fun t : ℝ => t ^ q) (fun t _ => (q : ℝ) * t ^ (q - 1)) (Icc 0 1) := by
  intro t _
  exact (hasDerivAt_pow q t).hasDerivWithinAt

/-- Consistency on all problems forces `C₀ = C₁ = 0`. The two problems needed are the constant
unit solution of `y′=0` and the affine solution `y(t)=t` of `y′=1`, both on `[0,1]`.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, necessity of the two conditions after Eq. (47).

Derived here from the two exact polynomial tests, without assuming a Taylor expansion. -/
theorem errorCoefficients_zero_one_of_isConsistent (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) (hc : m.IsConsistent hs) :
    m.errorCoefficient 0 = 0 ∧ m.errorCoefficient 1 = 0 := by
  have hconst : IsIntegralCurveOn (fun _ : ℝ => (1 : ℝ)) (fun _ _ => 0) (Icc 0 1) := by
    simpa using monomial_curve 0
  have hlinear : IsIntegralCurveOn (fun t : ℝ => t) (fun _ _ => 1) (Icc 0 1) := by
    simpa using monomial_curve 1
  constructor
  · by_contra hz
    let ε := |m.errorCoefficient 0 / m.stencilWeightSum|
    have hε : 0 < ε := abs_pos.mpr (div_ne_zero hz hs)
    obtain ⟨δ, hδ, hbound⟩ := hc (fun _ _ => 0) 0 1 1 zero_lt_one continuousOn_const
      ⟨0, fun _ _ => LipschitzWith.const _⟩ _ rfl hconst ε hε
    obtain ⟨h, hh, hδ', h₁, hfit⟩ := exists_first_window_step k hδ
    have hw := hbound h hh hδ' 0 (by simpa using hfit)
    rw [truncationError_eq_rawDefect hs zero_lt_one hh hconst 0 (by simpa using hfit)] at hw
    have hv : m.rawDefect (fun _ => 1) (fun _ => 0) 0 h = m.errorCoefficient 0 := by
      simpa using rawDefect_monomial m 0 h
    simp only [Nat.cast_zero, zero_mul, add_zero] at hw
    rw [hv, abs_div, abs_mul, abs_of_pos hh] at hw
    have hσ : 0 < |m.stencilWeightSum| := abs_pos.mpr hs
    have hlo : ε ≤ |m.errorCoefficient 0| / (h * |m.stencilWeightSum|) := by
      unfold ε
      rw [abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hh hσ)
        (mul_le_of_le_one_left hσ.le h₁)
    exact (not_lt_of_ge hlo) hw
  · by_contra hz
    let ε := |m.errorCoefficient 1 / m.stencilWeightSum|
    have hε : 0 < ε := abs_pos.mpr (div_ne_zero hz hs)
    obtain ⟨δ, hδ, hbound⟩ := hc (fun _ _ => 1) 0 1 0 zero_lt_one continuousOn_const
      ⟨0, fun _ _ => LipschitzWith.const _⟩ _ rfl hlinear ε hε
    obtain ⟨h, hh, hδ', _, hfit⟩ := exists_first_window_step k hδ
    have hw := hbound h hh hδ' 0 (by simpa using hfit)
    rw [truncationError_eq_rawDefect hs zero_lt_one hh hlinear 0 (by simpa using hfit)] at hw
    have hv : m.rawDefect (fun t => t) (fun _ => 1) 0 h = h * m.errorCoefficient 1 := by
      simpa using rawDefect_monomial m 1 h
    simp only [Nat.cast_zero, zero_mul, add_zero] at hw
    rw [hv, mul_div_mul_left _ _ hh.ne'] at hw
    exact (lt_irrefl ε) hw

private theorem field_slope {a b u v : ℝ} {y d : ℝ → ℝ} (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (d t) (Icc a b) t)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ∃ c ∈ Icc u v, y v - y u = (v - u) * d c := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact ⟨u, by simp, by simp⟩
  have hc : ContinuousOn y (Icc u v) := hy.mono (Icc_subset_Icc hau hvb)
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope y d hlt hc fun t ht => by
    have hleft := hau.trans_lt ht.1
    have hright := ht.2.trans_le hvb
    exact (hd t ⟨hleft.le, hright.le⟩).hasDerivAt (Icc_mem_nhds hleft hright)
  refine ⟨c, Ioo_subset_Icc_self hc', ?_⟩
  calc
    y v - y u = d c * (v - u) := ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he).symm
    _ = (v - u) * d c := mul_comm _ _

/-- If `C₀ = C₁ = 0`, the method is consistent along any integral curve on the closed interval
whose field is continuous along that curve. The proof bounds every full window by the same
modulus of continuity, without imposing a second derivative or an extension past the endpoints.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, Definition 5, and the proof of Theorem 9, estimate (73). -/
theorem isConsistentAlong_of_errorCoefficients_zero_one (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) (hc₀ : m.errorCoefficient 0 = 0)
    (hc₁ : m.errorCoefficient 1 = 0) {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hy : IsIntegralCurveOn y f (Icc a b))
    (hf : ContinuousOn (fun t => f t (y t)) (Icc a b)) : m.IsConsistentAlong hs y a b := by
  classical
  let A (j : Fin (k + 1)) := m.rho.coeff j.val
  let B (j : Fin (k + 1)) := m.sigma.coeff j.val
  let d (t : ℝ) := f t (y t)
  let K j := |A j| * (j.val : ℝ) + |B j|
  let L := ∑ j, K j
  have hL : 0 ≤ L := sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg j.val)) (abs_nonneg _)
  have hA : (∑ j, A j) = 0 := (errorCoefficient_zero m).symm.trans hc₀
  have hB : (∑ j, (A j * (j.val : ℝ) - B j)) = 0 := by
    rw [sum_sub_distrib]
    rw [errorCoefficient_one] at hc₁
    simpa only [stencilMoment, stencilWeightSum, pow_one] using hc₁
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  intro ε hε
  let η := ε * |m.stencilWeightSum| / (L + 1)
  have hLp : 0 < L + 1 := by linarith
  have hη : 0 < η := div_pos (mul_pos hε (abs_pos.mpr hs)) hLp
  obtain ⟨δ, hδ, hmod⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)) η hη
  have hk : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨δ / ((k : ℝ) + 1), div_pos hδ hk, fun h hh hsmall n hn => ?_⟩
  have hkh : (k : ℝ) * h < δ := by
    have H := (lt_div_iff₀ hk).mp hsmall
    nlinarith
  let x := a + (n : ℝ) * h
  let t (j : Fin (k + 1)) := x + (j.val : ℝ) * h
  have hxₐ : a ≤ x := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have hxk : x + (k : ℝ) * h ≤ b := by
    simpa only [x, Nat.cast_add, add_mul, add_assoc] using hn
  have hspan (j : Fin (k + 1)) : x ≤ t j ∧ t j ≤ x + (k : ℝ) * h := by
    have hj : (j.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le),
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hj hh.le)⟩
  have hx : x ∈ Icc a b := ⟨hxₐ, (hspan 0).1.trans ((hspan 0).2.trans hxk)⟩
  have hnear {z : ℝ} (hzx : x ≤ z) (hzk : z ≤ x + (k : ℝ) * h) : |d z - d x| ≤ η := by
    have hz : z ∈ Icc a b := ⟨hxₐ.trans hzx, hzk.trans hxk⟩
    have hdist : dist z x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hzx)]
      linarith
    exact le_of_lt (by simpa only [Real.dist_eq] using hmod z hz x hx hdist)
  choose c hct hcs using fun j : Fin (k + 1) =>
    field_slope hyc hy hxₐ (hspan j).1 ((hspan j).2.trans hxk)
  let r j := A j * (j.val : ℝ) * (d (c j) - d x) - B j * (d (t j) - d x)
  have hraw : m.rawDefect y d x h = h * ∑ j, r j := by
    calc
      _ = ∑ j, (A j * y x + (h * d x) * (A j * (j.val : ℝ) - B j) + h * r j) := by
        refine sum_congr rfl fun j _ => ?_
        have hj : y (t j) = y x + (j.val : ℝ) * h * d (c j) := by
          have H := hcs j
          dsimp only [t] at H
          linarith only [H]
        change A j * y (t j) - h * B j * d (t j) = _
        rw [hj]
        dsimp only [r]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hA, hB]
        ring
  have hterm (j : Fin (k + 1)) : |r j| ≤ K j * η := by
    have hcd := hnear (hct j).1 ((hct j).2.trans (hspan j).2)
    have htd := hnear (hspan j).1 (hspan j).2
    calc
      |r j| ≤ |A j * (j.val : ℝ) * (d (c j) - d x)| + |B j * (d (t j) - d x)| :=
        abs_sub _ _
      _ = (|A j| * (j.val : ℝ)) * |d (c j) - d x| + |B j| * |d (t j) - d x| := by
        simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ (j.val : ℝ))]
      _ ≤ K j * η := by
        rw [show K j = |A j| * (j.val : ℝ) + |B j| from rfl, add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hcd
          (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
          (mul_le_mul_of_nonneg_left htd (abs_nonneg _))
  have hr : |∑ j, r j| ≤ L * η := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show L = ∑ j, K j from rfl, sum_mul]
    exact sum_le_sum fun j _ => hterm j
  rw [truncationError_eq_rawDefect hs hab hh hy n hn]
  change |m.rawDefect y d x h / (h * m.stencilWeightSum)| < ε
  rw [hraw, mul_div_mul_left _ _ hh.ne', abs_div]
  refine (div_lt_iff₀ (abs_pos.mpr hs)).mpr (hr.trans_lt ?_)
  have hscale : (L + 1) * η = ε * |m.stencilWeightSum| := by
    dsimp [η]
    rw [mul_comm, div_mul_cancel₀ _ hLp.ne']
  nlinarith only [hscale, hη]

/-- Uniform consistency on every continuous Lipschitz IVP is equivalent to vanishing of
`C₀` and `C₁`. This statement also works on the finite stencil of an arbitrary data record.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, after Eq. (47), and the proof of Theorem 9, estimate (73). -/
theorem isConsistent_iff_errorCoefficients_zero_one (m : LinearMultistepData k)
    (hs : m.stencilWeightSum ≠ 0) :
    m.IsConsistent hs ↔ m.errorCoefficient 0 = 0 ∧ m.errorCoefficient 1 = 0 := by
  refine ⟨errorCoefficients_zero_one_of_isConsistent m hs, ?_⟩
  rintro ⟨h₀, h₁⟩ f a b _ hab hf _ y _ hy
  apply isConsistentAlong_of_errorCoefficients_zero_one m hs h₀ h₁ hab hy
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  exact hf.comp (continuous_id.continuousOn.prodMk hyc) (fun t ht => ⟨ht, mem_univ _⟩)

variable {hk : 0 < k} {α β : Fin (k + 1) → ℝ}
  {hα : α (Fin.last k) ≠ 0} {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}

/-- For the characteristic polynomials of a linear multistep method with `σ(1) ≠ 0`, consistency
is equivalent to `ρ(1) = 0` and `ρ′(1) = σ(1)`. At `1` the derivative of `ρ` is then nonzero.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, characteristic consistency conditions after Eq. (47). -/
theorem isConsistent_iff_characteristic
    (hs : (linearMultistepMethod k hk α β hα h₀).stencilWeightSum ≠ 0) :
    let m := linearMultistepMethod k hk α β hα h₀
    m.IsConsistent hs ↔ m.rho.eval 1 = 0 ∧ m.rho.derivative.eval 1 = m.sigma.eval 1 := by
  dsimp only
  rw [isConsistent_iff_errorCoefficients_zero_one _ hs, errorCoefficient_zero_eq_rho,
    errorCoefficient_one_eq_derivative_rho_sub_sigma, sub_eq_zero]

/-- In a consistent linear multistep method with nonzero normalizer, `1` is a simple root
of the first characteristic polynomial. This does not assert the root condition at other zeros.

Source: E. Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
2 March 2022, §3.3, the paragraph after the characteristic consistency equations, p. 27. -/
theorem rootMultiplicity_one_of_isConsistent
    (hs : (linearMultistepMethod k hk α β hα h₀).stencilWeightSum ≠ 0)
    (hc : (linearMultistepMethod k hk α β hα h₀).IsConsistent hs) :
    (linearMultistepMethod k hk α β hα h₀).rho.rootMultiplicity 1 = 1 := by
  let m := linearMultistepMethod k hk α β hα h₀
  obtain ⟨hρ, hder⟩ := (isConsistent_iff_characteristic hs).mp hc
  change m.rho.IsRoot 1 at hρ
  have hs' : m.sigma.eval 1 ≠ 0 := by
    rwa [← stencilWeightSum_eq_sigma_eval_one]
  have hder' : ¬m.rho.derivative.IsRoot 1 := fun h => hs' (hder.symm.trans h)
  have hn : m.rho ≠ 0 := by
    intro h
    apply hder'
    simp [h, Polynomial.IsRoot]
  have hlow := (Polynomial.rootMultiplicity_pos hn).mpr hρ
  have hhigh : ¬1 < m.rho.rootMultiplicity 1 := fun h =>
    hder' ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hn).mp h).2
  exact le_antisymm (le_of_not_gt hhigh) (Nat.succ_le_of_lt hlow)

end MathlibExt.Analysis.Numerical.LinearMultistepData
