/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleThreeIntegrals
public import MathlibExt.NumberTheory.LSeries.OesterleSquaredSeriesDomination
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient

/-!
# Oesterlé's (3.4.3): `|J(U*)| ≤ J₁ + J₂ + J₃`

For a finite set `R` of reduced forms of discriminant `-d`, `M > 0`, `U ≥ 1`, `σ > 1`, and Dirichlet
coefficients `ψ_n`, `g_n` with `|ψ_n n^{-1/2}| ≤ z_n` and `|g_n n^{-1/2}| ≤ (b ⍟ b)_n` (Oesterlé's
condition (C1) with the reduced-forms series `B(s)` in place of `ζ_K(s)/ζ(2s)`), the integral
`J(U*)` of Oesterlé's fundamental identity, with `G(U*, s)` the non-`⌈U⌉`-smooth part of `G`,
satisfies `|J(U*)| ≤ J₁ + J₂ + J₃`.

## Proof

`MetaMathlibExt.oesterleIntegral_shift_kernel_nonneg_norm_le` bounds `|J(U*)|` by the kernel
integral of any dominating series of `Ψ(s + 1/2) G(U*, s + 1/2)`;
`MetaMathlibExt.norm_convolution_tail_le_convolution_squared_sub_deleted` shows that the series `φ`
of `MetaMathlibExt.LSeries_oesterleDominatingSeries_eq` dominates it, and
`MetaMathlibExt.dominatingIntegral_le_threeIntegrals` bounds its kernel integral by `J₁ + J₂ + J₃`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleFundamentalIdentity
open scoped LSeries.notation ComplexOrder

namespace OesterleJUStarThreeIntegrals

-- An L-series dominated by an absolutely convergent one converges absolutely.
private theorem summable_of_le {f : ℕ → ℂ} {g : ℕ → ℝ} {s : ℂ} (h : ∀ n ≠ 0, ‖f n‖ ≤ g n)
    (hg : LSeriesSummable (fun n => (g n : ℂ)) s) : LSeriesSummable f s := by
  refine Summable.of_norm_bounded hg.norm fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · rfl
  · refine div_le_div_of_nonneg_right ((h n hn).trans ?_) (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _

-- `L(f, s + 1/2) = L(f n · n^{-1/2}, s)`.
private theorem LSeries_shift (f : ℕ → ℂ) (s : ℂ) :
    L f (s + 1 / 2) = L (fun n => f n * (n : ℂ) ^ (-(1 / 2 : ℂ))) s := by
  simp only [LSeries]
  congr 1
  funext n
  rw [LSeries.term_def, LSeries.term_def]
  split_ifs with hn
  · rfl
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [cpow_add _ _ hn', cpow_neg]
    have h1 : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn')
    have h2 : (n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn')
    field_simp

end OesterleJUStarThreeIntegrals

open OesterleJUStarThreeIntegrals

/-- **Oesterlé's (3.4.3): `|J(U*)| ≤ J₁ + J₂ + J₃`.** Let `d > 0`, let `R` be a finite set of forms
`q = (a, b, c)` with `|b| ≤ a ≤ c`, `a > 0` and `b² - 4ac = -d` (for instance the reduced forms of
discriminant `-d`), let `h = |R|`, and let `b_n` and `z_n` be the coefficients of
`B(s) = Σ_{q ∈ R} (a(q)^{-s} + Σ_{(m, n) ∈ ℤ × ℤ_{≥1}, gcd(m, n) = 1} q(m, n)^{-s})` and of
`ζ(2s)²`. Let `M > 0`, `γ(s) = M^s Γ(s)²`, and let `Ψ(s) = Σ ψ_n n^{-s}` and `G(s) = Σ g_n n^{-s}`
satisfy `|ψ_n n^{-1/2}| ≤ z_n` and `|g_n n^{-1/2}| ≤ Σ_{kl = n} b_k b_l` for `n ≥ 1` (Oesterlé's
condition (C1), with `B(s)` in place of `ζ_K(s)/ζ(2s)`). For `U ≥ 1` let
`G(U*, s) = Σ g_n n^{-s}` over the `n` that are not `⌈U⌉`-smooth, and let `J(U*)` be the integral of
Oesterlé's fundamental identity on `Re s = σ + 1/2`. Then for every `σ > 1`,
`|J(U*)| ≤ J₁ + J₂ + J₃`, where `J₁`, `J₂`, `J₃` are Oesterlé's (3.4.4)–(3.4.6) as in
`MetaMathlibExt.dominatingIntegral_le_threeIntegrals`.

Here `J(U*)` is
`MetaMathlibExt.OesterleFundamentalIdentity.oesterleIntegral d M ψ G(U*, ·) (σ + 1/2)`, `B` and `z`
are `MetaMathlibExt.reducedFormsCoeffs R` and `MetaMathlibExt.zetaTwoSqCoeffs`, the smooth numbers
are `Nat.smoothNumbers ⌈U⌉₊`, and `≤` is the order of `ComplexOrder`. For `-d` a fundamental
discriminant with `d > 4` and `R` the reduced forms of discriminant `-d`, `B(s) = ζ_K(s)/ζ(2s)`, `h`
is the class number `h(-d)`, and under Oesterlé's condition (C2) `G(U*, s)` is his
`G(s) - G(U, s)`; these identifications are not part of the statement.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.3)–(3.4.6) (p. 317). -/
theorem norm_oesterleIntegral_le_threeIntegrals (R : Finset (ℤ × ℤ × ℤ)) {d : ℤ} (hd : 0 < d)
    (hR : ∀ q ∈ R, 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d)
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 1 ≤ U) {σ : ℝ} (hσ : 1 < σ) (ψ g : ℕ → ℂ)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    (hg : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
      (reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) n) :
    ((‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ + 1 / 2)‖ : ℝ) : ℂ) ≤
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
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hR' : ∀ q ∈ R, 0 < q.1 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 < 0 := fun q hq =>
    ⟨(hR q hq).1, by rw [(hR q hq).2.2.2]; omega⟩
  have hre : ∀ t : ℝ, 1 < ((σ : ℂ) + t * I).re := fun t => by simpa using hσ
  -- The coefficients of `Ψ(s + 1/2)` and `G(U*, s + 1/2)`.
  set ψ' : ℕ → ℂ := fun n => ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ)) with hψ'
  set g' : ℕ → ℂ := fun n => g n * (n : ℂ) ^ (-(1 / 2 : ℂ)) with hg'
  set gs : ℕ → ℂ := fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n with hgs
  have hgs' : (fun n => gs n * (n : ℂ) ^ (-(1 / 2 : ℂ))) =
      fun m => if m ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g' m := by
    funext m; simp only [hgs, hg']; split_ifs <;> simp
  -- Domination (JUS2).
  have hdom := fun n => norm_convolution_tail_le_convolution_squared_sub_deleted U
    (ψ := ψ') (g := g') (z := zetaTwoSqCoeffs) (b := reducedFormsCoeffs R)
    (b₀ := reducedFormsFirstCoeffs R)
    (fun n _ => Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num)
    (fun n _ => le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => Nat.cast_nonneg _))
    hψ hg n
  obtain ⟨hzS, hbbS, hφS, -⟩ := LSeries_oesterleDominatingSeries_eq R hR' U
    (s := (σ : ℂ)) (by simpa using hσ)
  have hφS' := fun t : ℝ => LSeries_oesterleDominatingSeries_eq R hR' U (hre t)
  have hJ := (oesterleIntegral_shift_kernel_nonneg_norm_le hd' hM).2.2 ψ (LSeries gs)
    (ψ' ⍟ fun m => if m ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g' m)
    (zetaTwoSqCoeffs ⍟ fun m => (reducedFormsCoeffs R ⍟ reducedFormsCoeffs R) m -
      if (m : ℝ) < U then (reducedFormsFirstCoeffs R ⍟ reducedFormsFirstCoeffs R) m else 0)
    σ (by linarith)
    (fun t => by
      have h1 := (hφS' t).1
      have h2 := (hφS' t).2.1
      have hψS : LSeriesSummable ψ' ((σ : ℂ) + t * I) := summable_of_le hψ h1
      have hgS : LSeriesSummable (fun m => if m ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g' m)
          ((σ : ℂ) + t * I) := summable_of_le (fun n hn => by
            split_ifs
            · rw [norm_zero]
              exact (norm_nonneg _).trans (hg n hn)
            · exact hg n hn) h2
      rw [LSeries_shift, LSeries_shift, hgs', LSeries_convolution' hψS hgS])
    hdom hφS
  exact hJ.trans (dominatingIntegral_le_threeIntegrals R hd hR hM (by linarith) hσ)

/-- **Oesterlé's (3.4.3): `|J(U*)| ≤ J₁ + J₂ + J₃`.** Let `-d` be a fundamental discriminant with
`d > 4`, `Q_d^{réd}` the finite set of Gauss-reduced forms `q = (a, b, c)` with `b² - 4ac = -d`,
`h = |Q_d^{réd}|` and `a(q) = a`, and let `b_n` and `z_n` be the coefficients of
`B(s) = Σ_{q ∈ Q_d^{réd}} (a(q)^{-s} + Σ_{(m, n) ∈ ℤ × ℤ_{≥1}, gcd(m, n) = 1} q(m, n)^{-s})` and of
`ζ(2s)²`. Let `M > 0`, `γ(s) = M^s Γ(s)²`, and let `Ψ(s) = Σ ψ_n n^{-s}` and `G(s) = Σ g_n n^{-s}`
satisfy Oesterlé's condition (C1) in the form `|ψ_n n^{-1/2}| ≤ z_n` and
`|g_n n^{-1/2}| ≤ Σ_{kl = n} b_k b_l` for `n ≥ 1`. For `U ≥ 1` let `G(U*, s) = Σ g_n n^{-s}` over
the
`n` that have a prime factor `≥ U` (the `n` that are not `⌈U⌉`-smooth), and let `J(U*)` be the
integral, on `Re s = σ + 1/2`, of Oesterlé's fundamental identity. Then for every `U ≥ 1` and
`σ > 1`, `|J(U*)| ≤ J₁ + J₂ + J₃`, where `J₁`, `J₂`, `J₃` are Oesterlé's (3.4.4)–(3.4.6), written
out
in the statement.

Here `≤` is the order of `ComplexOrder`. This is `norm_oesterleIntegral_le_threeIntegrals` at
`R = Q_d^{réd}`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.3)–(3.4.6) (p. 317). -/
theorem norm_oesterleIntegral_le_threeIntegrals_of_reducedForms {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 1 ≤ U) {σ : ℝ} (hσ : 1 < σ) (ψ g : ℕ → ℂ)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    (hg : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
          reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) n) :
    ((‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ + 1 / 2)‖ : ℝ) : ℂ) ≤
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
  exact norm_oesterleIntegral_le_threeIntegrals _ (by omega) hR hM hU hσ ψ g hψ hg

end MetaMathlibExt
