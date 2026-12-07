/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NormalizedThetaJensen

/-!
# Autissier's invariant of a period matrix

Let `τ` be in the Siegel upper half space `𝔖_g`, `Y = Im τ`, and
`‖s‖(z) = (det Y)^{1/4} exp(-π ᵗw Y⁻¹ w) |θ_τ(z)|` (`w = Im z`) the norm of the theta function
(`Siegel.thetaNorm`), Autissier's metric of the cube on the theta section of the principally
polarized abelian variety `ℂ^g / (ℤ^g + τ ℤ^g)`. Autissier's invariant is
`I(τ) = -∫ log ‖s‖ + ½ log ∫ ‖s‖²`, both integrals over the torus with its Haar probability
measure, represented by the cube `[0, 1)^g × [0, 1)^g` through `(p, q) ↦ τ p + q`
(`Siegel.autissierInvariant`). It takes values in `(-∞, +∞]`.

With the normalized theta function `F_τ` of Gaudron and Rémond (`Siegel.normalizedTheta`),
`I(τ) = -∫ log |F_τ|` (`Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta`): the two
norms differ by the constant factor `|F_τ| = 2^{g/4} ‖s‖`, and `∫ ‖s‖² = 2^{-g/2}`.

The logarithm is `ENNReal.log`, with values in `EReal` and `log 0 = -∞`, as in
`Siegel.integral_log_enorm_normalizedTheta_nonpos`. The logarithms `ℓ` integrated here,
`log ‖s‖(τ p + q)` and `log |F_τ(τ p + q)|` on the cube, take values in `[-∞, +∞)` and are
bounded above, so their positive parts `ℓ⁺ = ℓ.toENNReal` have finite integral. With
`ℓ⁻ = (-ℓ).toENNReal`, the integral of such an `ℓ` is `∫ ℓ⁺ - ∫ ℓ⁻` in `EReal`, and
`-∫ ℓ = ∫ ℓ⁻ - ∫ ℓ⁺` even when `∫ ℓ⁻ = +∞`.
-/

open Complex Matrix MeasureTheory
open scoped Real

namespace Siegel

variable {g : ℕ}

/-- **Autissier's invariant of a period matrix.** For a complex `g × g` matrix `τ`, let
`‖s‖ = Siegel.thetaNorm τ` and `C = [0, 1)^g × [0, 1)^g`, and on `C` let
`ℓ(p, q) = ENNReal.log ‖s‖(τ p + q)` (values in `EReal`, `log 0 = -∞`), `ℓ⁺ = ℓ.toENNReal` and
`ℓ⁻ = (-ℓ).toENNReal`. Its value is

$$I(\tau) = \int_C \ell^- - \int_C \ell^+ + \frac{1}{2} \log \int_C \lVert s \rVert^2(\tau p + q)
\, dp \, dq$$

in `EReal`, with the first two integrals lower Lebesgue integrals in `[0, +∞]` and the third the
Bochner integral of `‖s‖²(τ p + q)`, whose logarithm is `Real.log`.

**Geometric interpretation.** Let `τ ∈ Siegel.upperHalfSpace g`, that is, `τ` symmetric with
positive definite imaginary part `Y = Im τ`. Then
`‖s‖(z) = (det Y)^{1/4} exp(-π ᵗw Y⁻¹ w) |θ_τ(z)|`, with `w = Im z` and
`θ_τ(z) = ∑_{n ∈ ℤ^g} exp(iπ ᵗn τ n + 2iπ ᵗn z)`, is the metric of the cube on the section of
`O_A(Θ)` defined by `Θ = div(θ_τ)` on `A(ℂ) = ℂ^g / (ℤ^g + τ ℤ^g)`, and the image of the
Lebesgue measure on `C` under `(p, q) ↦ τ p + q` is the Haar probability measure `ν₁` on `A(ℂ)`.
The formula above is then Autissier's invariant

$$I(\tau) = -\int_{A(\mathbb{C})} \log \lVert s \rVert \, d\nu_1 + \frac{1}{2} \log
\int_{A(\mathbb{C})} \lVert s \rVert^2 \, d\nu_1,$$

where `-∫ log ‖s‖ = ∫ ℓ⁻ - ∫ ℓ⁺` as `ℓ` is bounded above, so that `∫ ℓ⁺` is finite. The second
integral equals `2^{-g/2}` (`Siegel.integral_thetaNorm_sq_mulVec_add`), so `I(τ)` takes values in
`(-∞, +∞]`. As the two norms differ by a constant factor, `I(τ) = -∫ log |F_τ|` for the
normalized theta function `F_τ` of Gaudron and Rémond (`Siegel.normalizedTheta`): this is
`Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta`.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.1, p. 4 (the
definition of `I(A; L)`) and §3.2, p. 5 (the theta section, its metric of the cube `‖s‖` and the
normalization `log ∫ ‖s‖² dν₁ = -(g/2) log 2`). -/
public noncomputable def autissierInvariant (τ : Matrix (Fin g) (Fin g) ℂ) : EReal :=
  ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      (-ENNReal.log (ENNReal.ofReal
        (thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)))).toENNReal : ENNReal) : EReal) -
    ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      (ENNReal.log (ENNReal.ofReal
        (thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)))).toENNReal : ENNReal) : EReal) +
    ((Real.log (∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) ^ 2) / 2 : ℝ) : EReal)

/- The shift identity in `[0, ∞]`: for `x ∈ [-∞, +∞]` and a real `a`,
`(x + a)⁺ + x⁻ + a⁻ = (x + a)⁻ + x⁺ + a⁺`. -/
private lemma toENNReal_add_coe_add (x : EReal) (a : ℝ) :
    (x + a).toENNReal + (-x).toENNReal + ENNReal.ofReal (-a) =
      (-(x + a)).toENNReal + x.toENNReal + ENNReal.ofReal a := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg]
    simp only [EReal.real_coe_toENNReal]
    refine (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).1 ?_
    simp only [ENNReal.toReal_add, ne_eq, ENNReal.add_ne_top, ENNReal.ofReal_ne_top,
      not_false_eq_true, and_self, ENNReal.toReal_ofReal']
    have h1 := max_zero_sub_max_neg_zero_eq_self (r + a)
    have h2 := max_zero_sub_max_neg_zero_eq_self r
    have h3 := max_zero_sub_max_neg_zero_eq_self a
    rw [neg_add] at *
    linarith

-- From `‖s‖ = 2^{-g/4} |F_τ|`, `log ‖s‖ = log |F_τ| - (g/4) log 2`, and
-- `½ log ∫ ‖s‖² = -(g/4) log 2` (Autissier, arXiv:1104.5644v1, §3.2, p. 5; Gaudron and Rémond,
-- Comment. Math. Helv. 89 (2014), §8, p. 395, and Lemme 8.2 (1), p. 396).
/-- **Autissier's invariant through the normalized theta function.** For
`τ ∈ Siegel.upperHalfSpace g`, `Siegel.autissierInvariant τ` is the negated signed integral
`-∫ log |F_τ|` over the cube `[0, 1)^g × [0, 1)^g` of the logarithm of the norm of the normalized
theta function `F_τ = Siegel.normalizedTheta τ`, the zeros of `F_τ` included: with
`ℓ(p, q) = ENNReal.log |F_τ(τ p + q)|` (values in `EReal`, `log 0 = -∞`), it is `∫ ℓ⁻ - ∫ ℓ⁺`
in `EReal`, where `ℓ⁺ = ℓ.toENNReal` and `ℓ⁻ = (-ℓ).toENNReal`. -/
public theorem autissierInvariant_eq_neg_integral_log_normalizedTheta
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    autissierInvariant τ =
      ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (-ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal :
          ENNReal) : EReal) -
      ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal :
          ENNReal) : EReal) := by
  set S : Set ((Fin g → ℝ) × (Fin g → ℝ)) :=
    (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) with hS
  set ℓ : (Fin g → ℝ) × (Fin g → ℝ) → EReal := fun pq ↦
    ENNReal.log ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ with hℓ
  set a : ℝ := Real.log ((2 : ℝ) ^ (-(g : ℝ) / 4)) with ha
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-(g : ℝ) / 4) := by positivity
  -- `log ‖s‖ = log |F_τ| + a`, with `a = log 2^{-g/4}`.
  have hshift : ∀ pq : (Fin g → ℝ) × (Fin g → ℝ),
      ENNReal.log (ENNReal.ofReal (thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2))) =
        ℓ pq + a := by
    intro pq
    rw [thetaNorm_eq_two_rpow_mul_norm_normalizedTheta hτ, ENNReal.ofReal_mul hc.le,
      ofReal_norm, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hc, add_comm]
  -- `½ log ∫ ‖s‖² = a`.
  have hnorm : Real.log (∫ pq in S, thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) ^ 2) / 2 =
      a := by
    rw [hS, integral_thetaNorm_sq_mulVec_add hτ, ha, Real.log_rpow two_pos,
      Real.log_rpow two_pos]
    ring
  unfold autissierInvariant
  rw [← hS, hnorm]
  simp_rw [hshift]
  -- Measurability, and the finiteness of the positive parts.
  have hℓmeas : Measurable ℓ :=
    ENNReal.log_monotone.measurable.comp
      (continuous_normalizedTheta_mulVec_add hτ).eNorm.measurable
  have hvol : volume S = 1 := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico]
    simp
  obtain ⟨-, hPF, -⟩ := integral_log_enorm_normalizedTheta_nonpos hτ
  rw [← hS] at hPF
  obtain ⟨C, hC⟩ := exists_log_enorm_normalizedTheta_mulVec_add_le hτ
  have hPs : ∫⁻ pq in S, (ℓ pq + a).toENNReal < ⊤ := by
    calc ∫⁻ pq in S, (ℓ pq + a).toENNReal ≤ ∫⁻ _ in S, ENNReal.ofReal (C + a) :=
          lintegral_mono fun pq ↦ by
            have h : ℓ pq + a ≤ ((C + a : ℝ) : EReal) := by
              rw [EReal.coe_add]
              exact add_le_add (hC pq.1 pq.2) le_rfl
            exact (EReal.toENNReal_le_toENNReal h).trans_eq (EReal.real_coe_toENNReal _)
      _ < ⊤ := by
          rw [setLIntegral_const, hvol, mul_one]
          exact ENNReal.ofReal_lt_top
  -- Integrate the shift identity over the cube of measure `1`.
  have hm1 : Measurable fun pq ↦ (ℓ pq + a).toENNReal :=
    measurable_ereal_toENNReal.comp (hℓmeas.add_const _)
  have hm3 : Measurable fun pq ↦ (-(ℓ pq + a)).toENNReal :=
    measurable_ereal_toENNReal.comp (hℓmeas.add_const _).neg
  have hint : (∫⁻ pq in S, (ℓ pq + a).toENNReal) + (∫⁻ pq in S, (-ℓ pq).toENNReal) +
      ENNReal.ofReal (-a) =
      (∫⁻ pq in S, (-(ℓ pq + a)).toENNReal) + (∫⁻ pq in S, (ℓ pq).toENNReal) +
        ENNReal.ofReal a := by
    have hL := lintegral_congr (μ := volume.restrict S) fun pq ↦ toENNReal_add_coe_add (ℓ pq) a
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_add_left hm1, lintegral_add_left hm3, setLIntegral_const, setLIntegral_const,
      hvol, mul_one, mul_one] at hL
    exact hL
  -- Conclude in `[-∞, +∞]`.
  set Ps := ∫⁻ pq in S, (ℓ pq + a).toENNReal
  set NF := ∫⁻ pq in S, (-ℓ pq).toENNReal
  set Ns := ∫⁻ pq in S, (-(ℓ pq + a)).toENNReal
  set PF := ∫⁻ pq in S, (ℓ pq).toENNReal
  rcases eq_or_ne NF ⊤ with hNF | hNF
  · have hNs : Ns = ⊤ := by
      by_contra hNs
      have h := hint
      rw [hNF, add_top, top_add] at h
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hNs, hPF.ne⟩, ENNReal.ofReal_ne_top⟩)
        h.symm
    rw [hNF, hNs, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hPs.ne,
      ← EReal.coe_ennreal_toReal hPF.ne, EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_coe]
  · have hNs : Ns ≠ ⊤ := by
      intro hNs
      have h := hint
      rw [hNs, top_add, top_add] at h
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hPs.ne, hNF⟩, ENNReal.ofReal_ne_top⟩) h
    have h' := congrArg ENNReal.toReal hint
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPs.ne, hNF⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hPs.ne hNF,
      ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hNs, hPF.ne⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hNs hPF.ne, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h'
    have h3 := max_zero_sub_max_neg_zero_eq_self a
    rw [← EReal.coe_ennreal_toReal hNs, ← EReal.coe_ennreal_toReal hPs.ne,
      ← EReal.coe_ennreal_toReal hNF, ← EReal.coe_ennreal_toReal hPF.ne, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith

end Siegel
