/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Epstein
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convergence of the Eisenstein series of `Γ₀(N)`

For `N ≥ 1`, `z = x + iy` in the upper half-plane and `Re s > 1`, the Eisenstein series
`E_N(z, s) = y^s + ∑_{c > 0, N ∣ c} ∑_{(c, d) = 1} y^s / |cz + d|^{2s}` of `Γ₀(N)`
(`MetaMathlibExt.eisensteinSeriesGamma0`):

* `MetaMathlibExt.summable_norm_eisensteinSeriesGamma0_term`: it converges absolutely;
* `MetaMathlibExt.norm_eisensteinSeriesGamma0_le`: `|E_N(z, s)| ≤ E_N(z, σ) ≤ Z(z, σ)`, with
  `σ = Re s` and `Z` the Epstein series `MetaMathlibExt.epsteinSeries`;
* `MetaMathlibExt.tendstoUniformlyOn_eisensteinSeriesGamma0`: it converges uniformly for `z` in a
  compact set and `σ₀ ≤ Re s ≤ σ₁`, `σ₀ > 1`;
* `MetaMathlibExt.continuousOn_eisensteinSeriesGamma0`: it is continuous in `z`;
* `MetaMathlibExt.differentiableOn_eisensteinSeriesGamma0`: it is holomorphic in `s`;
* `MetaMathlibExt.eisensteinSeriesGamma0_convergence`: the five together.

## References

* H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 22
  (notes by B. Mirza).
-/

@[expose] public section

set_option autoImplicit false

open Complex

namespace MetaMathlibExt

/-- The pairs $(c, d)$ indexing the terms of the Eisenstein series $E_N(z, s)$ of $\Gamma_0(N)$:
$(0, 1)$, and the $(c, d)$ with $c > 0$, $N \mid c$ and $\gcd(c, d) = 1$
(`MetaMathlibExt.posCoprimePairs`). -/
def eisensteinPairs (N : ℕ) : Set (ℤ × ℤ) := insert (0, 1) (posCoprimePairs N)

/-- The pairs indexing $E_N(z, s)$ are nonzero. -/
theorem ne_zero_of_mem_eisensteinPairs {N : ℕ} {p : ℤ × ℤ} (hp : p ∈ eisensteinPairs N) :
    p ≠ (0, 0) := by
  rcases hp with rfl | hp
  · simp
  · rintro rfl; exact lt_irrefl _ hp.1

private theorem quot_pos {z : ℂ} (hz : 0 < z.im) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    0 < Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im := by
  refine div_pos ?_ hz
  have hcd : (![(p.1 : ℝ), (p.2 : ℝ)] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    apply hp
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    exact Prod.ext h0 h1
  have := UpperHalfPlane.linear_ne_zero_of_im hz.ne' hcd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_intCast] at this
  exact Complex.normSq_pos.2 this

private theorem quot_nonneg {z : ℂ} (hz : 0 < z.im) (p : ℤ × ℤ) :
    0 ≤ Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im :=
  div_nonneg (Complex.normSq_nonneg _) hz.le

/-- For $\operatorname{Im} z > 0$ and $\operatorname{Re} s \neq 0$,
$|(|cz + d|^2 / \operatorname{Im} z)^{-s}| =
(|cz + d|^2 / \operatorname{Im} z)^{-\operatorname{Re} s}$. -/
theorem norm_oggTerm {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : s.re ≠ 0) (p : ℤ × ℤ) :
    ‖oggTerm z s p‖ = (Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im) ^ (-s.re) := by
  rw [oggTerm, Complex.norm_cpow_eq_rpow_re_of_nonneg (quot_nonneg hz p) (by simpa using hs),
    Complex.neg_re]

/-- For $\operatorname{Im} z > 0$ and real $\sigma$, the complex term
$(|cz + d|^2 / \operatorname{Im} z)^{-\sigma}$ equals the corresponding real power. -/
theorem oggTerm_ofReal {z : ℂ} (hz : 0 < z.im) (σ : ℝ) (p : ℤ × ℤ) :
    oggTerm z σ p = (((Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im) ^ (-σ) : ℝ) : ℂ) := by
  rw [oggTerm, Complex.ofReal_cpow (quot_nonneg hz p)]
  push_cast
  rfl

/-- For $\operatorname{Im} z > 0$ and $\operatorname{Re} s > 1$, $E_N(z, s)$ is the sum of the
terms $(|cz + d|^2 / \operatorname{Im} z)^{-s}$ over the pairs
`MetaMathlibExt.eisensteinPairs N`. -/
theorem eisensteinSeriesGamma0_eq_tsum_indicator (N : ℕ) {z : ℂ} (hz : 0 < z.im) {s : ℂ}
    (hs : 1 < s.re) :
    eisensteinSeriesGamma0 N z s = ∑' p, (eisensteinPairs N).indicator (oggTerm z s) p := by
  have h01 : ((0 : ℤ), (1 : ℤ)) ∉ posCoprimePairs N := fun h => lt_irrefl _ h.1
  have hsplit : (eisensteinPairs N).indicator (oggTerm z s) =
      (fun p => if p = (0, 1) then oggTerm z s p else 0) +
        (posCoprimePairs N).indicator (oggTerm z s) := by
    funext p
    by_cases hp : p = (0, 1)
    · subst hp; simp [eisensteinPairs, h01]
    · have hne : p ∉ ({(0, 1)} : Set (ℤ × ℤ)) := hp
      by_cases h2 : p ∈ posCoprimePairs N
      · have h3 : p ∈ eisensteinPairs N := Set.mem_insert_of_mem _ h2
        rw [Pi.add_apply, Set.indicator_of_mem h3, Set.indicator_of_mem h2]
        simp [hp]
      · have h3 : p ∉ eisensteinPairs N := by
          rintro (h | h)
          · exact hp h
          · exact h2 h
        rw [Pi.add_apply, Set.indicator_of_notMem h3, Set.indicator_of_notMem h2]
        simp [hp]
  have h1 : Summable fun p => if p = ((0 : ℤ), (1 : ℤ)) then oggTerm z s p else 0 :=
    (hasSum_single (0, 1) fun b hb => by simp [hb]).summable
  rw [hsplit, Pi.add_def, Summable.tsum_add h1 ((summable_oggTerm hz hs).indicator _), tsum_ite_eq,
    eisensteinSeriesGamma0_eq hz]

/-- For $\operatorname{Im} z > 0$ and $\operatorname{Re} s > 1$, the terms of $E_N(z, s)$, indexed
by all pairs of integers, are absolutely summable. -/
theorem summable_norm_indicator_oggTerm (N : ℕ) {z : ℂ} (hz : 0 < z.im) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p => ‖(eisensteinPairs N).indicator (oggTerm z s) p‖ := by
  refine ((summable_norm_oggTerm hz hs).indicator (eisensteinPairs N)).congr fun p => ?_
  by_cases hp : p ∈ eisensteinPairs N <;> simp [Set.indicator, hp]

/-- **Absolute convergence of $E_N(z, s)$.** For $\operatorname{Im} z > 0$ and
$\operatorname{Re} s > 1$, the series $\sum_{c > 0,\ N \mid c,\ (c, d) = 1} y^s / |cz + d|^{2s}$
in the definition of `MetaMathlibExt.eisensteinSeriesGamma0` converges absolutely. -/
theorem summable_norm_eisensteinSeriesGamma0_term (N : ℕ) {z : ℂ} (hz : 0 < z.im) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun p : {p : ℤ × ℤ // 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2} =>
      ‖(z.im : ℂ) ^ s / ((Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) : ℝ) : ℂ) ^ s‖ := by
  refine ((summable_norm_oggTerm hz hs).comp_injective Subtype.val_injective).congr fun p => ?_
  have hp : p.1 ≠ (0, 0) := fun h => by have := p.2.1; rw [h] at this; exact lt_irrefl _ this
  simp only [Function.comp_apply]
  rw [oggTerm_eq_div hz s hp]

/-- **Comparison with the Epstein series.** For $z = x + iy$ with $y > 0$ and
$\sigma = \operatorname{Re} s > 1$, $|E_N(z, s)| \le |E_N(z, \sigma)|$ and
$|E_N(z, \sigma)| \le |Z(z, \sigma)|$, where
$Z(z, \sigma) = \sum_{(m, n) \neq 0} y^\sigma |m + n z|^{-2\sigma}$
is `MetaMathlibExt.epsteinSeries`;
$E_N(z, \sigma)$ and $Z(z, \sigma)$ are nonnegative reals, so
these are the bounds $|E_N(z, s)| \le E_N(z, \sigma) \le Z(z, \sigma)$. The terms of $E_N$ are
terms of $Z$ at distinct nonzero pairs. -/
theorem norm_eisensteinSeriesGamma0_le (N : ℕ) {z : ℂ} (hz : 0 < z.im) {s : ℂ}
    (hs : 1 < s.re) :
    ‖eisensteinSeriesGamma0 N z s‖ ≤ ‖eisensteinSeriesGamma0 N z s.re‖ ∧
      ‖eisensteinSeriesGamma0 N z s.re‖ ≤ ‖epsteinSeries z s.re‖ := by
  set σ := s.re with hσdef
  have hσ : 1 < (σ : ℂ).re := by simpa using hs
  have hσ0 : σ ≠ 0 := by linarith
  set T : ℤ × ℤ → ℝ := fun p => (Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im) ^ (-σ) with hT
  have hT0 : ∀ p, 0 ≤ T p := fun p => Real.rpow_nonneg (quot_nonneg hz p) _
  have hnorm : ∀ p, ‖oggTerm z s p‖ = T p := fun p => norm_oggTerm hz hσ0 p
  have hreal : ∀ p, oggTerm z σ p = (T p : ℂ) := fun p => oggTerm_ofReal hz σ p
  have hTs : Summable T := (summable_norm_oggTerm hz hs).congr hnorm
  have hindT : Summable ((eisensteinPairs N).indicator T) := hTs.indicator _
  have hEσ :
      eisensteinSeriesGamma0 N z σ = ((∑' p, (eisensteinPairs N).indicator T p : ℝ) : ℂ) := by
    rw [eisensteinSeriesGamma0_eq_tsum_indicator N hz hσ, Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ eisensteinPairs N <;> simp [Set.indicator, hp, hreal p]
  have hZ : epsteinSeries z σ = ((∑' p, T p : ℝ) : ℂ) := by
    rw [epsteinSeries_eq_tsum z (by exact_mod_cast hσ0), Complex.ofReal_tsum]
    rw [← (Equiv.prodComm ℤ ℤ).tsum_eq (fun p => (T p : ℂ))]
    refine tsum_congr fun p => ?_
    simp only [epsteinTerm, Equiv.prodComm_apply]
    exact hreal _
  have hnn : 0 ≤ ∑' p, (eisensteinPairs N).indicator T p :=
    tsum_nonneg fun p => Set.indicator_nonneg (fun q _ => hT0 q) p
  refine ⟨?_, ?_⟩
  · rw [hEσ, Complex.norm_real, Real.norm_of_nonneg hnn,
      eisensteinSeriesGamma0_eq_tsum_indicator N hz hs]
    refine (norm_tsum_le_tsum_norm (summable_norm_indicator_oggTerm N hz hs)).trans (le_of_eq ?_)
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ eisensteinPairs N <;> simp [Set.indicator, hp, hnorm p]
  · rw [hEσ, hZ, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (tsum_nonneg hT0)]
    exact Summable.tsum_le_tsum (fun p => Set.indicator_le_self' (fun q _ => hT0 q) p) hindT hTs

/-- **Holomorphy in $s$.** For $\operatorname{Im} z > 0$, $s \mapsto E_N(z, s)$ is holomorphic on
$\operatorname{Re} s > 1$: on each strip $\sigma_0 < \operatorname{Re} s < \sigma_1$ with
$\sigma_0 > 1$ the terms are bounded by $Q^{-\sigma_0} + Q^{-\sigma_1}$, $Q = |cz + d|^2 / y$. -/
theorem differentiableOn_eisensteinSeriesGamma0 (N : ℕ) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableOn ℂ (eisensteinSeriesGamma0 N z) {s | 1 < s.re} := by
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  set σ₀ := (1 + s.re) / 2
  set σ₁ := s.re + 1
  have h0 : 1 < σ₀ := by simp only [σ₀]; linarith
  set U : Set ℂ := {w | σ₀ < w.re ∧ w.re < σ₁}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ U := ⟨by simp only [σ₀]; linarith, by simp only [σ₁]; linarith⟩
  set S := eisensteinPairs N
  set x : ℤ × ℤ → ℝ := fun p => Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im
  set u : ℤ × ℤ → ℝ := fun p => x p ^ (-σ₀) + x p ^ (-σ₁)
  have hu : Summable u := by
    have hA : Summable fun p => x p ^ (-σ₀) :=
      (summable_norm_oggTerm hz (s := σ₀) (by simpa using h0)).congr fun p =>
        norm_oggTerm hz (by simp; linarith) p
    have hB : Summable fun p => x p ^ (-σ₁) :=
      (summable_norm_oggTerm hz (s := σ₁) (by simp [σ₁]; linarith)).congr fun p =>
        norm_oggTerm hz (by simp [σ₁]; linarith) p
    exact hA.add hB
  have hf : ∀ p, DifferentiableOn ℂ (fun w => S.indicator (oggTerm z w) p) U := by
    intro p
    by_cases hp : p ∈ S
    · have hx : (x p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (quot_pos hz
        (ne_zero_of_mem_eisensteinPairs hp)).ne'
      have : (fun w => S.indicator (oggTerm z w) p) = fun w => (x p : ℂ) ^ (-w) := by
        funext w; simp [Set.indicator, hp, oggTerm, x]
      rw [this]
      exact (differentiable_id.neg.const_cpow (Or.inl hx)).differentiableOn
    · have : (fun w => S.indicator (oggTerm z w) p) = fun _ => (0 : ℂ) := by
        funext w; simp [Set.indicator, hp]
      rw [this]
      exact differentiableOn_const _
  have hle : ∀ p, ∀ w ∈ U, ‖S.indicator (oggTerm z w) p‖ ≤ u p := by
    intro p w hw
    obtain ⟨hw0, hw1⟩ := hw
    have hwre : w.re ≠ 0 := by linarith
    have h1 : ‖S.indicator (oggTerm z w) p‖ ≤ ‖oggTerm z w p‖ := by
      by_cases hp : p ∈ S <;> simp [Set.indicator, hp]
    refine h1.trans ?_
    rw [norm_oggTerm hz hwre]
    have hx0 : 0 ≤ x p := quot_nonneg hz p
    have ha : 0 ≤ x p ^ (-σ₀) := Real.rpow_nonneg hx0 _
    have hb : 0 ≤ x p ^ (-σ₁) := Real.rpow_nonneg hx0 _
    change x p ^ (-w.re) ≤ x p ^ (-σ₀) + x p ^ (-σ₁)
    rcases eq_or_lt_of_le hx0 with hx | hx
    · rw [← hx, Real.zero_rpow (by simpa using hwre)]; positivity
    rcases le_or_gt 1 (x p) with h1x | h1x
    · have := Real.rpow_le_rpow_of_exponent_le h1x (show -w.re ≤ -σ₀ by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge hx h1x.le (show -σ₁ ≤ -w.re by linarith)
      linarith
  have hD := Complex.differentiableOn_tsum_of_summable_norm hu hf hU hle
  have hEq : Set.EqOn (eisensteinSeriesGamma0 N z) (fun w => ∑' p, S.indicator (oggTerm z w) p) U :=
    fun w hw => eisensteinSeriesGamma0_eq_tsum_indicator N hz (by linarith [hw.1])
  exact ((hD.congr hEq).differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- On the box $|x| \le A$, $B \le y \le Y$ with $B > 0$, and for $\sigma > 0$,
$(|cz + d|^2 / y)^{-\sigma} \le Y^\sigma r^{-2\sigma} \|(c, d)\|^{-2\sigma}$, with $r$ Mathlib's
`EisensteinSeries.r` at $A + iB$, by `EisensteinSeries.summand_bound_of_mem_verticalStrip`. -/
theorem norm_oggTerm_le_of_mem_box {A B Y : ℝ} (hB : 0 < B) {z : ℂ}
    (hz : |z.re| ≤ A ∧ B ≤ z.im ∧ z.im ≤ Y) {σ : ℝ} (hσ : 0 < σ) (p : ℤ × ℤ) :
    ‖oggTerm z σ p‖ ≤ Y ^ σ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) *
      ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * σ))) := by
  have hzim : 0 < z.im := hB.trans_le hz.2.1
  have hY0 : 0 ≤ Y := hzim.le.trans hz.2.2
  have hr0 : 0 ≤ EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ := (EisensteinSeries.r_pos _).le
  have hu0 : 0 ≤ Y ^ σ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) *
      ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * σ))) := mul_nonneg (Real.rpow_nonneg hY0 _)
    (mul_nonneg (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hσ0 : (σ : ℂ).re ≠ 0 := by simpa using hσ.ne'
  rw [norm_oggTerm hzim hσ0, Complex.ofReal_re]
  by_cases hp : p = (0, 0)
  · subst hp
    simp only [Int.cast_zero, zero_mul, add_zero, map_zero, zero_div]
    rw [Real.zero_rpow (by simpa using hσ.ne')]
    exact hu0
  have hns : 0 < Complex.normSq ((p.1 : ℂ) * z + p.2) :=
    (div_pos_iff_of_pos_right hzim).1 (quot_pos hzim hp)
  rw [Real.div_rpow hns.le hzim.le, Real.rpow_neg hzim.le, div_eq_mul_inv, inv_inv]
  have hY : z.im ^ σ ≤ Y ^ σ := Real.rpow_le_rpow hzim.le hz.2.2 hσ.le
  have hstrip : (⟨z, hzim⟩ : UpperHalfPlane) ∈ UpperHalfPlane.verticalStrip A B :=
    ⟨hz.1, hz.2.1⟩
  have hb := EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 2 * σ) (by linarith)
    ((finTwoArrowEquiv ℤ).symm p) hB hstrip
  have hnorm : Complex.normSq ((p.1 : ℂ) * z + p.2) ^ (-σ) =
      ‖(((finTwoArrowEquiv ℤ).symm p 0 : ℤ) : ℂ) * ((⟨z, hzim⟩ : UpperHalfPlane) : ℂ) +
        (((finTwoArrowEquiv ℤ).symm p 1 : ℤ) : ℂ)‖ ^ (-(2 * σ)) := by
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [hnorm, mul_comm]
  exact mul_le_mul hY hb (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hY0 _)

/-- **Continuity in $z$.** For $\operatorname{Re} s > 1$, $z \mapsto E_N(z, s)$ is continuous on
the upper half-plane. -/
theorem continuousOn_eisensteinSeriesGamma0 (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ContinuousOn (fun z => eisensteinSeriesGamma0 N z s) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  simp only [Set.mem_ofPred_eq] at hz₀
  set σ := s.re
  set A := |z₀.re| + 1
  set B := z₀.im / 2
  set Y := 2 * z₀.im
  have hB : 0 < B := by simp only [B]; linarith
  set V : Set ℂ := {z | |z.re| < A ∧ B < z.im ∧ z.im < Y}
  have hV : IsOpen V :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have hz₀V : z₀ ∈ V := ⟨by simp only [A]; linarith, by simp only [B]; linarith,
    by simp only [Y]; linarith⟩
  have hVim : ∀ z ∈ V, 0 < z.im := fun z hz => hB.trans hz.2.1
  set u : ℤ × ℤ → ℝ := fun p => Y ^ σ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ)) *
    ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * σ)))
  have hu : Summable u :=
    (((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)).comp_injective
      (finTwoArrowEquiv ℤ).symm.injective).mul_left _).mul_left _
  have hf : ∀ p, ContinuousOn (fun z => (eisensteinPairs N).indicator (oggTerm z s) p) V := by
    intro p
    by_cases hp : p ∈ eisensteinPairs N
    · have hp0 := ne_zero_of_mem_eisensteinPairs hp
      have : (fun z => (eisensteinPairs N).indicator (oggTerm z s) p) = fun z =>
          (((Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im : ℝ) : ℂ)) ^ (-s) := by
        funext z; simp [Set.indicator, hp, oggTerm]
      rw [this]
      refine ContinuousOn.cpow_const ?_ fun z hz => ?_
      · refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div ?_ ?_ ?_)
        · exact (Complex.continuous_normSq.comp (by fun_prop)).continuousOn
        · exact Complex.continuous_im.continuousOn
        · exact fun z hz => (hVim z hz).ne'
      · exact Complex.ofReal_mem_slitPlane.2 (quot_pos (hVim z hz) hp0)
    · have : (fun z => (eisensteinPairs N).indicator (oggTerm z s) p) = fun _ => (0 : ℂ) := by
        funext z; simp [Set.indicator, hp]
      rw [this]
      exact continuousOn_const
  have hle : ∀ p, ∀ z ∈ V, ‖(eisensteinPairs N).indicator (oggTerm z s) p‖ ≤ u p := by
    intro p z hz
    have hzim := hVim z hz
    have h1 : ‖(eisensteinPairs N).indicator (oggTerm z s) p‖ ≤ ‖oggTerm z s p‖ := by
      by_cases hp : p ∈ eisensteinPairs N <;> simp [Set.indicator, hp]
    have hb := norm_oggTerm_le_of_mem_box hB ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
      (show 0 < σ by linarith) p
    have hσ' : (σ : ℂ).re ≠ 0 := by rw [Complex.ofReal_re]; linarith
    rw [norm_oggTerm hzim hσ', Complex.ofReal_re] at hb
    refine h1.trans ?_
    rw [norm_oggTerm hzim (show s.re ≠ 0 by linarith)]
    exact hb
  have hc := continuousOn_tsum hf hu hle
  have hEq : Set.EqOn (fun z => eisensteinSeriesGamma0 N z s)
      (fun z => ∑' p, (eisensteinPairs N).indicator (oggTerm z s) p) V :=
    fun z hz => eisensteinSeriesGamma0_eq_tsum_indicator N (hVim z hz) hs
  exact ((hc.congr hEq).continuousAt (hV.mem_nhds hz₀V)).continuousWithinAt

/-- **Uniform convergence.** For a compact set $K$ of the upper half-plane and
$1 < \sigma_0$, the partial sums of $E_N(z, s)$ over finite sets of pairs converge to
$E_N(z, s)$ uniformly for $z \in K$ and $\sigma_0 \le \operatorname{Re} s \le \sigma_1$. -/
theorem tendstoUniformlyOn_eisensteinSeriesGamma0 (N : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hKim : ∀ z ∈ K, 0 < z.im) {σ₀ σ₁ : ℝ} (hσ₀ : 1 < σ₀) :
    TendstoUniformlyOn
      (fun t : Finset (ℤ × ℤ) => fun q : ℂ × ℂ =>
        ∑ p ∈ t, (eisensteinPairs N).indicator (oggTerm q.1 q.2) p)
      (fun q => eisensteinSeriesGamma0 N q.1 q.2) Filter.atTop
      {q | q.1 ∈ K ∧ σ₀ ≤ q.2.re ∧ q.2.re ≤ σ₁} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.mem_empty_iff_false, false_and, Set.ofPred_false]
    exact tendstoUniformlyOn_empty
  obtain ⟨zm, hzmK, hzm⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
  obtain ⟨Y, hY⟩ := hK.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  set B := zm.im
  have hB : 0 < B := hKim zm hzmK
  have hbox : ∀ z ∈ K, |z.re| ≤ A ∧ B ≤ z.im ∧ z.im ≤ Y := fun z hz =>
    ⟨hA z hz, hzm hz, (le_abs_self _).trans (hY z hz)⟩
  set u : ℤ × ℤ → ℝ := fun p =>
    Y ^ σ₀ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * σ₀)) *
      ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * σ₀))) +
    Y ^ max σ₀ σ₁ * (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * max σ₀ σ₁)) *
      ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-(2 * max σ₀ σ₁)))
  have hmax : 1 < max σ₀ σ₁ := hσ₀.trans_le (le_max_left _ _)
  have hu : Summable u :=
    ((((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ₀) (by linarith)).comp_injective
      (finTwoArrowEquiv ℤ).symm.injective).mul_left _).mul_left _).add
    ((((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * max σ₀ σ₁)
      (by linarith)).comp_injective (finTwoArrowEquiv ℤ).symm.injective).mul_left _).mul_left _)
  have hle : ∀ p, ∀ q ∈ {q : ℂ × ℂ | q.1 ∈ K ∧ σ₀ ≤ q.2.re ∧ q.2.re ≤ σ₁},
      ‖(eisensteinPairs N).indicator (oggTerm q.1 q.2) p‖ ≤ u p := by
    rintro p ⟨z, w⟩ ⟨hzK, hw0, hw1⟩
    simp only at hzK hw0 hw1 ⊢
    have hzim := hKim z hzK
    have h1 : ‖(eisensteinPairs N).indicator (oggTerm z w) p‖ ≤ ‖oggTerm z w p‖ := by
      by_cases hp : p ∈ eisensteinPairs N <;> simp [Set.indicator, hp]
    refine h1.trans ?_
    have hA' := norm_oggTerm_le_of_mem_box hB (hbox z hzK) (by linarith : 0 < σ₀) p
    have hB' := norm_oggTerm_le_of_mem_box hB (hbox z hzK) (by linarith : 0 < max σ₀ σ₁) p
    rw [norm_oggTerm hzim (by simp; linarith)] at hA' hB'
    rw [norm_oggTerm hzim (by linarith)]
    simp only [Complex.ofReal_re] at hA' hB'
    refine le_trans ?_ (add_le_add hA' hB')
    have hx0 : 0 ≤ Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im := quot_nonneg hzim p
    have ha : 0 ≤ (Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im) ^ (-σ₀) := Real.rpow_nonneg hx0 _
    have hb : 0 ≤ (Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im) ^ (-max σ₀ σ₁) :=
      Real.rpow_nonneg hx0 _
    rcases eq_or_lt_of_le hx0 with hx | hx
    · rw [← hx, Real.zero_rpow (by linarith)]; positivity
    rcases le_or_gt 1 (Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im) with h1x | h1x
    · have := Real.rpow_le_rpow_of_exponent_le h1x (show -w.re ≤ -σ₀ by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge hx h1x.le
        (show -max σ₀ σ₁ ≤ -w.re by linarith [le_max_right σ₀ σ₁])
      linarith
  have hT := tendstoUniformlyOn_tsum hu hle
  refine hT.congr_right fun q hq => ?_
  exact (eisensteinSeriesGamma0_eq_tsum_indicator N (hKim _ hq.1) (by linarith [hq.2.1])).symm


/-- **Absolute convergence of the Eisenstein series of $\Gamma_0(N)$.** Let $N \ge 1$. For
$z = x + iy$ in the upper half-plane and $s \in \mathbb{C}$ with
$\sigma = \operatorname{Re}(s) > 1$, the series
$$E_N(z, s) = y^s + \sum_{c > 0,\ N \mid c} \ \sum_{d \in \mathbb{Z},\ (c, d) = 1}
\frac{y^s}{|cz + d|^{2s}}$$
(`MetaMathlibExt.eisensteinSeriesGamma0`)
* converges absolutely;
* converges uniformly for $z$ in a compact subset $K$ of the upper half-plane and
  $\sigma_0 \le \operatorname{Re}(s) \le \sigma_1$, $\sigma_0 > 1$;
* satisfies $|E_N(z, s)| \le E_N(z, \sigma) \le Z(z, \sigma)$ with
  $Z(z, \sigma) = \sum_{(m, n) \ne (0, 0)} y^\sigma |m + n z|^{-2\sigma}$
  (`MetaMathlibExt.epsteinSeries`), stated through absolute values as these are nonnegative reals;
* is continuous in $z$ and holomorphic in $s$ on $\operatorname{Re}(s) > 1$.

Source: H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011,
Lecture 22 (notes by B. Mirza): the series $E_r(z, s)$ "converges absolutely (and uniformly on
compact sets) when $\operatorname{Re}(s) > 1 - r/2$"; the case $r = 0$ is level one, and the series
over the pairs with $N \mid c$ is a part of it. -/
theorem eisensteinSeriesGamma0_convergence (N : ℕ) :
    (∀ z : ℂ, 0 < z.im → ∀ s : ℂ, 1 < s.re →
      Summable (fun p : {p : ℤ × ℤ // 0 < p.1 ∧ (N : ℤ) ∣ p.1 ∧ IsCoprime p.1 p.2} =>
        ‖(z.im : ℂ) ^ s / ((Complex.normSq ((p.1.1 : ℂ) * z + p.1.2) : ℝ) : ℂ) ^ s‖) ∧
      ‖eisensteinSeriesGamma0 N z s‖ ≤ ‖eisensteinSeriesGamma0 N z s.re‖ ∧
      ‖eisensteinSeriesGamma0 N z s.re‖ ≤ ‖epsteinSeries z s.re‖) ∧
    (∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, 0 < z.im) → ∀ σ₀ σ₁ : ℝ, 1 < σ₀ →
      TendstoUniformlyOn
        (fun t : Finset (ℤ × ℤ) => fun q : ℂ × ℂ =>
          ∑ p ∈ t, (eisensteinPairs N).indicator (oggTerm q.1 q.2) p)
        (fun q => eisensteinSeriesGamma0 N q.1 q.2) Filter.atTop
        {q | q.1 ∈ K ∧ σ₀ ≤ q.2.re ∧ q.2.re ≤ σ₁}) ∧
    (∀ s : ℂ, 1 < s.re →
      ContinuousOn (fun z => eisensteinSeriesGamma0 N z s) {z : ℂ | 0 < z.im}) ∧
    (∀ z : ℂ, 0 < z.im → DifferentiableOn ℂ (eisensteinSeriesGamma0 N z) {s | 1 < s.re}) :=
  ⟨fun _ hz _ hs => ⟨summable_norm_eisensteinSeriesGamma0_term N hz hs,
      norm_eisensteinSeriesGamma0_le N hz hs⟩,
    fun _ hK hKim _ _ hσ₀ => tendstoUniformlyOn_eisensteinSeriesGamma0 N hK hKim hσ₀,
    fun _ hs => continuousOn_eisensteinSeriesGamma0 N hs,
    fun _ hz => differentiableOn_eisensteinSeriesGamma0 N hz⟩

end MetaMathlibExt

end
