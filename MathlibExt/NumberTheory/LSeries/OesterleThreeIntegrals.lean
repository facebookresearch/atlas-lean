/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesExpansion
public import MathlibExt.NumberTheory.LSeries.OesterleKernelIntegralComparison
public import MathlibExt.NumberTheory.LSeries.SquaresMeasureComparison
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormMeasuresTransforms
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormValuesMeasureComparison
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient

/-!
# The three integrals bound the dominating integral of `J(U*)`

For a finite set `R` of reduced forms of discriminant `-d`, `M > 0`, `U > 0` and `σ > 1`, the
integral `∫_σ d^{s-1/2} γ(s+1/2) φ(s) (s-1/2)^{-3} ds/2πi` of the expanded dominating series `φ` is
at most `J₁ + J₂ + J₃` (Oesterlé's (3.4.3)–(3.4.6)), with `h = |R|`.

## Proof

Each term of `MetaMathlibExt.LSeries_oesterleDominatingSeries_eq` is a kernel integral of transforms
of positive measures; `MetaMathlibExt.kernelIntegral_le_of_integrated_le` compares it with the
replaced measures, and summing over the pairs `(q, q')` gives `J₁ + J₂ + J₃`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set
open scoped LSeries.notation ComplexOrder

namespace OesterleThreeIntegrals

-- The kernel integrand `d^{s-1/2} γ(s+1/2) F(s) (s-1/2)^{-m}` at `s = σ + it`.
private noncomputable def kern (d M σ : ℝ) (m : ℕ) (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
    ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
    F ((σ : ℂ) + t * I) * (((σ : ℂ) + t * I - 1 / 2) ^ m)⁻¹

-- The comparison of kernel integrals, for products of transforms with known values.
private theorem compare {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {r m : ℕ} (hm : 2 ≤ m)
    {σ : ℝ} (hσ : 1 / 2 < σ) (ν ν' : Fin r → Measure ℝ) (F G : ℂ → ℂ)
    (hν : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν j))
    (hν' : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (ν' j))
    (hle : ∀ j, ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, ν j (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, ν' j (Ioc 0 t))
    (hF : ∀ t : ℝ, ∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂ν j = F ((σ : ℂ) + t * I))
    (hG : ∀ t : ℝ, ∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂ν' j = G ((σ : ℂ) + t * I)) :
    Integrable (kern d M σ m F) ∧ Integrable (kern d M σ m G) ∧
      (1 / (2 * Real.pi)) • ∫ t, kern d M σ m F t ≤ (1 / (2 * Real.pi)) • ∫ t, kern d M σ m G t ∧
      0 ≤ (1 / (2 * Real.pi)) • ∫ t, kern d M σ m G t := by
  have h1 := kernelIntegral_le_of_integrated_le hd hM hm hσ ν ν' hν hν' hle
  have h2 := kernelIntegral_le_of_integrated_le hd hM hm hσ ν' ν' hν' hν' (fun _ _ _ => le_rfl)
  unfold kern
  simp only [← hF, ← hG]
  exact ⟨h1.1, h2.1, h1.2.2, h2.2.1⟩

-- `∫_{(0, ∞)} u^{-s} dδ_x = x^{-s}` for `x > 0`.
private theorem tr_dirac {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ∫ u in Ioi 0, (u : ℂ) ^ (-s) ∂Measure.dirac x = (x : ℂ) ^ (-s) := by
  rw [Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ioi).2 hx), integral_dirac]

private theorem int_dirac (x σ : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (Measure.dirac x) :=
  (integrable_dirac eNorm_lt_top).integrableOn

-- `∫_0^x δ_y((0, t]) dt ≤ ∫_0^x δ_U((0, t]) dt` for `0 < U ≤ y`.
private theorem le_dirac {U y : ℝ} (hU : 0 < U) (hUy : U ≤ y) (x : ℝ) :
    ∫⁻ t in Ioc 0 x, Measure.dirac y (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, Measure.dirac U (Ioc 0 t) := by
  refine lintegral_mono fun t => ?_
  rw [Measure.dirac_apply' _ measurableSet_Ioc, Measure.dirac_apply' _ measurableSet_Ioc]
  by_cases hy : y ∈ Ioc 0 t
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show U ∈ Ioc 0 t from ⟨hU, hUy.trans hy.2⟩)]
    rfl
  · rw [Set.indicator_of_notMem hy]; exact zero_le

-- `x^z = exp(log x · z)` for `x > 0`.
private theorem cpow_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ofReal_log hx.le]

end OesterleThreeIntegrals

open OesterleThreeIntegrals

/-- **The three integrals bound the dominating integral of `J(U*)`.** Let `d > 0`, let `R` be a
finite set of integral forms `q = (a, b, c) ∈ ℤ³` with `|b| ≤ a ≤ c`, `a > 0` and `b² - 4ac = -d`,
let `h = |R|`, let `φ` be the dominating series of
`MetaMathlibExt.LSeries_oesterleDominatingSeries_eq` for `R` and `U > 0`, let `M > 0`, put
`γ(s) = M^s Γ(s)²`, and let `σ > 1`. Then
$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \varphi(s)
  (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le J_1 + J_2 + J_3,$$
where (Oesterlé's (3.4.4)–(3.4.6))
$$J_1 = h^2 \int d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2 (s - \tfrac12)^{-5}
  \frac{ds}{2\pi i}, \qquad
  J_2 = \pi h \int 2^s d^{(s - 1)/2} \gamma(s + \tfrac12) \frac{s}{s - 1}
  \Bigl(\sum_{q \in R} a(q)^{-s}\Bigr) \zeta(2s) (s - \tfrac12)^{-3} \frac{ds}{2\pi i},$$
$$J_3 = \frac{\pi^2}{4} \frac{h^2}{\sqrt d} \int 2^{2s} \gamma(s + \tfrac12)
  \Bigl(\frac{s}{s - 1}\Bigr)^2 (s - \tfrac12)^{-3} \frac{ds}{2\pi i},$$
all integrals being on `Re s = σ`.

Here `φ(s) = Σ φ_n n^{-s}` is the `LSeries` of the cast coefficients, the line integrals are
`(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, `ζ` is Mathlib's `riemannZeta`, and `≤` is the order of
`ComplexOrder`.

Source: recomputed; it is the argument of Oesterlé's (3.4.3), J. Oesterlé, *Nombres de classes des
corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985),
309–323, §3.4, (3.4.3)–(3.4.6) (p. 317). -/
theorem dominatingIntegral_le_threeIntegrals (R : Finset (ℤ × ℤ × ℤ)) {d : ℤ} (hd : 0 < d)
    (hR : ∀ q ∈ R, 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d)
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 0 < U) {σ : ℝ} (hσ : 1 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          L (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟
            reducedFormsCoeffs R) m - if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
              reducedFormsFirstCoeffs R) m else 0) n : ℝ) : ℂ)) ((σ : ℂ) + t * I) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ ≤
      (R.card : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) +
      Real.pi * R.card * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ ((σ : ℂ) + t * I) * ((d : ℝ) : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
          (∑ q ∈ R, (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) * riemannZeta (2 * ((σ : ℂ) + t * I)) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) +
      Real.pi ^ 2 / 4 * (R.card : ℂ) ^ 2 / (√(d : ℝ) : ℝ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) := by
  -- Notation.
  set D : ℝ := (d : ℝ) with hDdef
  have hD0 : 0 < D := by rw [hDdef]; exact_mod_cast hd
  have hσ' : 1 / 2 < σ := by linarith
  set Lq : ℤ × ℤ × ℤ → ℂ → ℂ := fun q s => ∑' p : ℕ × ℤ, (((q.1 : ℝ) * p.2 ^ 2 +
    q.2.1 * p.2 * ((p.1 : ℝ) + 1) + q.2.2 * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^ (-s) with hLq
  set sqμ : Measure ℝ := (Measure.sum fun n : ℕ => Measure.dirac ((n : ℝ) + 1)).map
    fun u : ℝ => u ^ 2 with hsqμ
  set sqμ' : Measure ℝ := (Measure.dirac (1 : ℝ) + volume.restrict (Ici (1 : ℝ))).map
    fun u : ℝ => u ^ 2 with hsqμ'
  set μq : ℤ × ℤ × ℤ → Measure ℝ := fun q => Measure.sum fun p : ℕ × ℤ =>
    Measure.dirac ((q.1 : ℝ) * p.2 ^ 2 + q.2.1 * p.2 * ((p.1 : ℝ) + 1) +
      q.2.2 * ((p.1 : ℝ) + 1) ^ 2) with hμq
  set μ' : Measure ℝ := ENNReal.ofReal (Real.pi / 2) • Measure.dirac (√D / 2) +
    ENNReal.ofReal (Real.pi / √D) • volume.restrict (Ici (√D / 2)) with hμ'
  set W : ℂ → ℂ := fun s => Real.pi / 2 * (s / (s - 1)) * ((√D / 2 : ℝ) : ℂ) ^ (-s) with hW
  -- The inputs.
  obtain ⟨-, -, hsqle, hsqint, hsqtr⟩ := squares_measure_comparison
  have hdisc : ∀ q ∈ R, 4 * (q.1 : ℝ) * q.2.2 - (q.2.1 : ℝ) ^ 2 = D := fun q hq => by
    have := (hR q hq).2.2.2
    rw [hDdef]; exact_mod_cast (by linarith : 4 * q.1 * q.2.2 - q.2.1 ^ 2 = d)
  have hpb : ∀ q ∈ R, (∀ τ : ℝ, 1 < τ → IntegrableOn (fun t : ℝ => t ^ (-τ)) (Ioi 0) (μq q) ∧
      IntegrableOn (fun t : ℝ => t ^ (-τ)) (Ioi 0) μ') ∧
      (∀ s : ℂ, 1 < s.re → ∫ u in Ioi 0, (u : ℂ) ^ (-s) ∂μq q = Lq q s ∧
        ∫ u in Ioi 0, (u : ℂ) ^ (-s) ∂μ' = W s) := fun q hq => by
    have h := reducedForm_measures_transforms (hR q hq).1 (hR q hq).2.1 (hR q hq).2.2.1
    rw [hdisc q hq] at h
    exact h
  have hle3 : ∀ q ∈ R, ∀ x : ℝ, 0 ≤ x →
      ∫⁻ t in Ioc 0 x, μq q (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, μ' (Ioc 0 t) := fun q hq x hx => by
    have h := lintegral_reducedForm_values_le (hR q hq).1 (hR q hq).2.1 (hR q hq).2.2.1 hx
    rw [hdisc q hq] at h
    exact h
  have hre : ∀ t : ℝ, ((σ : ℂ) + t * I).re = σ := fun t => by simp
  have ha : ∀ q ∈ R, (0 : ℝ) < q.1 := fun q hq => by exact_mod_cast (hR q hq).1
  -- The terms and their replacements.
  set A : ℂ → ℂ := fun s => (U : ℂ) ^ (-s) * (s / (s - 1 / 2)) * (s / (s - 1 / 2)) with hA
  set B : ℤ × ℤ × ℤ → ℂ → ℂ := fun q s => ((q.1 : ℝ) : ℂ) ^ (-s) * riemannZeta (2 * s) * W s
    with hB
  set C : ℂ → ℂ := fun s => W s * W s with hC
  set T1 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℂ → ℂ := fun q q' s => if U ≤ (q.1 : ℝ) * q'.1 then
    (((q.1 : ℝ) * q'.1 : ℝ) : ℂ) ^ (-s) * riemannZeta (2 * s) * riemannZeta (2 * s) else 0
    with hT1
  set T2 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℂ → ℂ := fun q q' s =>
    ((q.1 : ℝ) : ℂ) ^ (-s) * riemannZeta (2 * s) * Lq q' s with hT2
  set T3 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℂ → ℂ := fun q q' s => Lq q s * Lq q' s with hT3
  set Ik : (ℂ → ℂ) → ℂ := fun F => (1 / (2 * Real.pi)) • ∫ t, kern D M σ 3 F t with hIk
  have hsqI : ∀ τ : ℝ, 1 < τ → IntegrableOn (fun t : ℝ => t ^ (-τ)) (Ioi 0) sqμ ∧
      IntegrableOn (fun t : ℝ => t ^ (-τ)) (Ioi 0) sqμ' := fun τ hτ => hsqint τ (by linarith)
  -- The comparisons.
  have cA : ∀ y : ℝ, 0 < y → U ≤ y →
      Integrable (kern D M σ 3 (fun s => ((y : ℝ) : ℂ) ^ (-s) * riemannZeta (2 * s) *
        riemannZeta (2 * s))) ∧ Integrable (kern D M σ 3 A) ∧
      Ik (fun s => ((y : ℝ) : ℂ) ^ (-s) * riemannZeta (2 * s) * riemannZeta (2 * s)) ≤ Ik A ∧
      0 ≤ Ik A := fun y hy hUy =>
    compare hD0 hM (by norm_num) hσ' ![Measure.dirac y, sqμ, sqμ] ![Measure.dirac U, sqμ', sqμ']
      _ _ (fun j => Fin.cases (int_dirac _ _) (Fin.cases (hsqI σ hσ).1
        (Fin.cases (hsqI σ hσ).1 (fun j => j.elim0))) j)
      (fun j => Fin.cases (int_dirac _ _) (Fin.cases (hsqI σ hσ).2
        (Fin.cases (hsqI σ hσ).2 (fun j => j.elim0))) j)
      (fun j => Fin.cases (fun x _ => le_dirac hU hUy x) (Fin.cases hsqle
        (Fin.cases hsqle (fun j => j.elim0))) j)
      (fun t => by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [tr_dirac hy, (hsqtr _ (by rw [hre]; linarith)).1])
      (fun t => by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [tr_dirac hU, (hsqtr _ (by rw [hre]; linarith)).2])
  have cB : ∀ q ∈ R, ∀ q' ∈ R, Integrable (kern D M σ 3 (T2 q q')) ∧
      Integrable (kern D M σ 3 (B q)) ∧ Ik (T2 q q') ≤ Ik (B q) ∧ 0 ≤ Ik (B q) :=
    fun q hq q' hq' =>
    compare hD0 hM (by norm_num) hσ' ![Measure.dirac (q.1 : ℝ), sqμ, μq q']
      ![Measure.dirac (q.1 : ℝ), sqμ, μ'] _ _
      (fun j => Fin.cases (int_dirac _ _) (Fin.cases (hsqI σ hσ).1
        (Fin.cases ((hpb q' hq').1 σ hσ).1 (fun j => j.elim0))) j)
      (fun j => Fin.cases (int_dirac _ _) (Fin.cases (hsqI σ hσ).1
        (Fin.cases ((hpb q' hq').1 σ hσ).2 (fun j => j.elim0))) j)
      (fun j => Fin.cases (fun _ _ => le_rfl) (Fin.cases (fun _ _ => le_rfl)
        (Fin.cases (hle3 q' hq') (fun j => j.elim0))) j)
      (fun t => by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [tr_dirac (ha q hq), (hsqtr _ (by rw [hre]; linarith)).1,
          ((hpb q' hq').2 _ (by rw [hre]; exact hσ)).1])
      (fun t => by
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [tr_dirac (ha q hq), (hsqtr _ (by rw [hre]; linarith)).1,
          ((hpb q' hq').2 _ (by rw [hre]; exact hσ)).2])
  have cC : ∀ q ∈ R, ∀ q' ∈ R, Integrable (kern D M σ 3 (T3 q q')) ∧
      Integrable (kern D M σ 3 C) ∧ Ik (T3 q q') ≤ Ik C ∧ 0 ≤ Ik C := fun q hq q' hq' =>
    compare hD0 hM (by norm_num) hσ' ![μq q, μq q'] ![μ', μ'] _ _
      (fun j => Fin.cases ((hpb q hq).1 σ hσ).1 (Fin.cases ((hpb q' hq').1 σ hσ).1
        (fun j => j.elim0)) j)
      (fun j => Fin.cases ((hpb q hq).1 σ hσ).2 (Fin.cases ((hpb q hq).1 σ hσ).2
        (fun j => j.elim0)) j)
      (fun j => Fin.cases (hle3 q hq) (Fin.cases (hle3 q' hq') (fun j => j.elim0)) j)
      (fun t => by
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [((hpb q hq).2 _ (by rw [hre]; exact hσ)).1,
          ((hpb q' hq').2 _ (by rw [hre]; exact hσ)).1])
      (fun t => by
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [((hpb q hq).2 _ (by rw [hre]; exact hσ)).2])
  have hA0 := cA U hU le_rfl
  have cT1 : ∀ q ∈ R, ∀ q' ∈ R, Integrable (kern D M σ 3 (T1 q q')) ∧ Ik (T1 q q') ≤ Ik A := by
    intro q hq q' hq'
    by_cases h : U ≤ (q.1 : ℝ) * q'.1
    · have e : T1 q q' = fun s => ((((q.1 : ℝ) * q'.1 : ℝ)) : ℂ) ^ (-s) * riemannZeta (2 * s) *
          riemannZeta (2 * s) := by funext s; simp only [hT1, h, ↓reduceIte]
      have := cA _ (mul_pos (ha q hq) (ha q' hq')) h
      rw [e]; exact ⟨this.1, this.2.2.1⟩
    · have e : kern D M σ 3 (T1 q q') = fun _ => 0 := by
        funext t; simp only [kern, hT1, h, ↓reduceIte, mul_zero, zero_mul]
      have e' : Ik (T1 q q') = 0 := by simp only [hIk, e, integral_zero, smul_zero]
      rw [e, e']; exact ⟨integrable_zero _ _ _, hA0.2.2.2⟩
  -- The cpow identities.
  have hlog : Real.log (√D / 2) = Real.log D / 2 - Real.log 2 := by
    rw [Real.log_div (Real.sqrt_pos.2 hD0).ne' two_ne_zero, Real.log_sqrt hD0.le]
  have F1 : ∀ s : ℂ, (D : ℂ) ^ (s - 1 / 2) * ((√D / 2 : ℝ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ s * (D : ℂ) ^ ((s - 1) / 2) := fun s => by
    rw [cpow_pos hD0, cpow_pos (by positivity : (0 : ℝ) < √D / 2), cpow_pos hD0,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, cpow_pos two_pos, ← exp_add, ← exp_add, hlog]
    congr 1; push_cast; ring
  have F2 : ∀ s : ℂ, (D : ℂ) ^ (s - 1 / 2) * (((√D / 2 : ℝ) : ℂ) ^ (-s)) ^ 2 =
      (2 : ℂ) ^ (2 * s) / ((√D : ℝ) : ℂ) := fun s => by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hD0.le, ← Real.sqrt_eq_rpow, cpow_pos hD0,
      cpow_pos (by positivity : (0 : ℝ) < √D / 2), cpow_pos hD0,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, cpow_pos two_pos, ← exp_nat_mul, ← exp_add,
      ← exp_sub, hlog]
    congr 1; push_cast; ring
  -- The expansion, pointwise on the line.
  have hR' : ∀ q ∈ R, 0 < q.1 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0 := fun q hq =>
    ⟨(hR q hq).1, by rw [(hR q hq).2.2.2]; omega⟩
  have hexp : ∀ t : ℝ, (D : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      L (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟
        reducedFormsCoeffs R) m - if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
          reducedFormsFirstCoeffs R) m else 0) n : ℝ) : ℂ)) ((σ : ℂ) + t * I) *
      (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ = ∑ q ∈ R, ∑ q' ∈ R,
        (kern D M σ 3 (T1 q q') t + kern D M σ 3 (T2 q q') t + kern D M σ 3 (T2 q' q) t +
          kern D M σ 3 (T3 q q') t) := fun t => by
    rw [(LSeries_oesterleDominatingSeries_eq R hR' U (by rw [hre]; exact hσ)).2.2.2, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    simp only [kern, hT1, hT2, hT3, hLq]
    split_ifs
    · rw [ofReal_mul, mul_cpow_ofReal_nonneg (ha q hq).le (ha q' hq').le]
      push_cast; ring
    · push_cast; ring
  -- Integrating term by term.
  have hint : ∀ q ∈ R, ∀ q' ∈ R, Integrable (fun t => kern D M σ 3 (T1 q q') t +
      kern D M σ 3 (T2 q q') t + kern D M σ 3 (T2 q' q) t + kern D M σ 3 (T3 q q') t) :=
    fun q hq q' hq' => (((cT1 q hq q' hq').1.add (cB q hq q' hq').1).add
      (cB q' hq' q hq).1).add (cC q hq q' hq').1
  have hL : (1 / (2 * Real.pi)) • ∫ t : ℝ, (D : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      L (fun n => (((zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟
        reducedFormsCoeffs R) m - if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟
          reducedFormsFirstCoeffs R) m else 0) n : ℝ) : ℂ)) ((σ : ℂ) + t * I) *
      (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ = ∑ q ∈ R, ∑ q' ∈ R,
        (Ik (T1 q q') + Ik (T2 q q') + Ik (T2 q' q) + Ik (T3 q q')) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finsetSum _ fun q hq =>
      integrable_finsetSum _ fun q' hq' => hint q hq q' hq', Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [integral_finsetSum _ fun q' hq' => hint q hq q' hq', Finset.smul_sum]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    change (1 / (2 * Real.pi)) • ∫ a, (kern D M σ 3 (T1 q q') + kern D M σ 3 (T2 q q') +
      kern D M σ 3 (T2 q' q) + kern D M σ 3 (T3 q q')) a = _
    rw [integral_add' (((cT1 q hq q' hq').1.add (cB q hq q' hq').1).add (cB q' hq' q hq).1)
        (cC q hq q' hq').1, integral_add' ((cT1 q hq q' hq').1.add (cB q hq q' hq').1)
        (cB q' hq' q hq).1, integral_add' (cT1 q hq q' hq').1 (cB q hq q' hq').1]
    simp only [hIk, smul_add]
  have hbound : ∑ q ∈ R, ∑ q' ∈ R,
      (Ik (T1 q q') + Ik (T2 q q') + Ik (T2 q' q) + Ik (T3 q q')) ≤
      ∑ q ∈ R, ∑ q' ∈ R, (Ik A + Ik (B q) + Ik (B q') + Ik C) :=
    Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun q' hq' =>
      add_le_add (add_le_add (add_le_add (cT1 q hq q' hq').2 (cB q hq q' hq').2.2.1)
        (cB q' hq' q hq).2.2.1) (cC q hq q' hq').2.2.1
  have hsum : ∑ q ∈ R, ∑ q' ∈ R, (Ik A + Ik (B q) + Ik (B q') + Ik C) =
      (R.card : ℂ) ^ 2 * Ik A + 2 * R.card * ∑ q ∈ R, Ik (B q) + (R.card : ℂ) ^ 2 * Ik C := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  -- Identifying the three integrals.
  have hs0 : ∀ t : ℝ, (σ : ℂ) + t * I - 1 / 2 ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs1 : ∀ t : ℝ, (σ : ℂ) + t * I - 1 ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have eA : Ik A = (1 / (2 * Real.pi)) • ∫ t : ℝ,
      (D : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
        (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
        (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹ := by
    simp only [hIk]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h0 := hs0 t
    simp only [kern, hA]
    generalize (σ : ℂ) + t * I = s at h0 ⊢
    field_simp
  have eB : ∑ q ∈ R, Ik (B q) = (Real.pi / 2 : ℂ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
      (2 : ℂ) ^ ((σ : ℂ) + t * I) * (D : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
        ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
        (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
        (∑ q ∈ R, (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) * riemannZeta (2 * ((σ : ℂ) + t * I)) *
        (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) := by
    simp only [hIk]
    rw [← Finset.smul_sum, ← integral_finsetSum _ fun q hq => (cB q hq q hq).2.1,
      mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h := F1 ((σ : ℂ) + t * I)
    simp only [kern, hB, hW]
    generalize (σ : ℂ) + t * I = s at h ⊢
    rw [show ∑ q ∈ R, (D : ℂ) ^ (s - 1 / 2) * ((M : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) *
        (((q.1 : ℝ) : ℂ) ^ (-s) * riemannZeta (2 * s) *
          (Real.pi / 2 * (s / (s - 1)) * ((√D / 2 : ℝ) : ℂ) ^ (-s))) * ((s - 1 / 2) ^ 3)⁻¹ =
        ((D : ℂ) ^ (s - 1 / 2) * ((M : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) *
          riemannZeta (2 * s) * (Real.pi / 2 * (s / (s - 1)) * ((√D / 2 : ℝ) : ℂ) ^ (-s)) *
          ((s - 1 / 2) ^ 3)⁻¹) * ∑ q ∈ R, (q.1 : ℂ) ^ (-s) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; push_cast; ring]
    linear_combination ((Real.pi : ℂ) / 2 * ((M : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) *
      riemannZeta (2 * s) * (s / (s - 1)) * ((s - 1 / 2) ^ 3)⁻¹ * ∑ q ∈ R, (q.1 : ℂ) ^ (-s)) * h
  have eC : Ik C = ((Real.pi : ℂ) ^ 2 / 4 / ((√D : ℝ) : ℂ)) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
      (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
        ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
        (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
        (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) := by
    simp only [hIk]
    rw [mul_smul_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h := F2 ((σ : ℂ) + t * I)
    simp only [kern, hC, hW]
    generalize (σ : ℂ) + t * I = s at h ⊢
    linear_combination ((Real.pi : ℂ) / 2) ^ 2 * ((M : ℂ) ^ (s + 1 / 2) * Gamma (s + 1 / 2) ^ 2) *
      (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹ * h
  rw [hL]
  refine hbound.trans (le_of_eq ?_)
  rw [hsum, eA, eB, eC]
  ring

/-- **The three integrals bound the dominating integral of `J(U*)`.** Let `-d` be a fundamental
discriminant with `d > 4`, let `Q_d^{réd}` be the finite set of Gauss-reduced forms `q = (a, b, c)`
with `b² - 4ac = -d`, `h = |Q_d^{réd}|` and `a(q) = a`, let `φ` be the series of the expansion of
the
dominating series (`MetaMathlibExt.LSeries_oesterleDominatingSeries_eq`) for `R = Q_d^{réd}` and
`U > 0`, let `M > 0`, put `γ(s) = M^s Γ(s)²`, and let `σ > 1`. Then
$$\int_{\sigma - i\infty}^{\sigma + i\infty} d^{s - 1/2} \gamma(s + \tfrac12) \varphi(s)
  (s - \tfrac12)^{-3} \, \frac{ds}{2\pi i} \le J_1 + J_2 + J_3,$$
where `J₁`, `J₂` and `J₃` are Oesterlé's (3.4.4)–(3.4.6), written out in the statement, all
integrals being on `Re s = σ`.

Here `φ(s) = Σ φ_n n^{-s}` is the `LSeries` of the cast coefficients, the line integrals are
`(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, `ζ` is Mathlib's `riemannZeta`, and `≤` is the order of
`ComplexOrder`. This is `dominatingIntegral_le_threeIntegrals` at `R = Q_d^{réd}`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.3)–(3.4.6) (p. 317). -/
theorem dominatingIntegral_le_threeIntegrals_of_reducedForms {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 0 < U) {σ : ℝ} (hσ : 1 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          L (fun n => (((zetaTwoSqCoeffs ⍟ fun m =>
            (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
              reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) m -
              if (m : ℝ) < U then
                (reducedFormsFirstCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
                reducedFormsFirstCoeffs (reducedFormsOfDiscriminant (-d))) m else 0) n : ℝ) : ℂ))
            ((σ : ℂ) + t * I) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹ ≤
      ((reducedFormsOfDiscriminant (-d)).card : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) +
      Real.pi * (reducedFormsOfDiscriminant (-d)).card * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ ((σ : ℂ) + t * I) * ((d : ℝ) : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
          (∑ q ∈ reducedFormsOfDiscriminant (-d), (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) *
              riemannZeta (2 * ((σ : ℂ) + t * I)) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) +
      Real.pi ^ 2 / 4 * ((reducedFormsOfDiscriminant (-d)).card : ℂ) ^ 2 / (√(d : ℝ) : ℝ) * ((1 /
          (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) := by
  have hR : ∀ q ∈ reducedFormsOfDiscriminant (-d), 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
      q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d := by
    intro q hq
    obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
    obtain ⟨ha, -, hb, hac, -⟩ := hr
    exact ⟨ha, hb, hac, hdisc⟩
  exact dominatingIntegral_le_threeIntegrals _ (by omega) hR hM hU hσ

end MetaMathlibExt
