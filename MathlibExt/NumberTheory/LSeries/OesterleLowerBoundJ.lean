/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueEvaluation
public import MathlibExt.NumberTheory.LSeries.OesterleLogDerivativeBound
public import MathlibExt.NumberTheory.LSeries.OesterlePathBound
public import MathlibExt.NumberTheory.LSeries.OesterleParameter
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant

/-!
# Oesterlé's lower bound for `J(U)`

From the evaluation of `J(U)` by the residue theorem and the bounds for the partial Euler product
`G(U, s)` (lower bounds for `|G(U, 1)|` and `Re (G'(U, 1)/G(U, 1))`, and an upper bound for
`|G(U, s)|` on `Re s ≥ 3/4`), `|J(U)| ≥ |c₁| α₆ log d ∏_{p ∈ P} |G_p(1)|` whenever `α₆ ≥ 0`
(`MetaMathlibExt.OesterleFundamentalIdentity.closingAlphaSix`,
`MetaMathlibExt.OesterleFundamentalIdentity.closingAlphaSix_mul_le_norm_oesterleIntegral`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set

variable {α β α' β' : ℕ → ℂ} {d M : ℝ} {ψ : ℕ → ℂ}

-- Oesterlé's `α₆ = α₂ (1 + (∑_{p ∈ P} Re (G_p'(1)/G_p(1)) - α₃ + Re c₂ -
-- (c₃ α₄ / |c₁|) ∏_{p ∈ P} (1 - p^{-1/4})^{-2}) / log d)`, with
-- `α₂ = ((1 - V^{-1/2}) / (1 + V^{-1/2}))²`, `α₃ = 4 V^{-1/2} log V / (1 - V^{-1})` and
-- `α₄ = (1 + V^{-1/2})² / (1 - V^{-1/4})⁴`.
noncomputable def closingAlphaSix (α β α' β' : ℕ → ℂ) (P : Finset ℕ) (V d : ℝ) (c₁ c₂ : ℂ)
    (c₃ : ℝ) : ℝ :=
  ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2 *
    (1 + ((∑ p ∈ P, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re) -
        4 * V ^ (-(1 / 2 : ℝ)) / (1 - V⁻¹) * Real.log V + c₂.re -
        c₃ * ((1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4) / ‖c₁‖ *
          ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹) / Real.log d)

-- The algebraic identity `|c₁| α₆ log d = α₂ (|c₁| L₀ - c₃ K)`.
private lemma alphaSix_identity {c a₂ S a₃ r c₃ k Pr L : ℝ} (hc : c ≠ 0) (hL : L ≠ 0) :
    c * (a₂ * (1 + (S - a₃ + r - c₃ * k / c * Pr) / L)) * L =
      a₂ * (c * (L + (S - a₃) + r) - c₃ * (k * Pr)) := by
  field_simp
  ring

/-- **The lower bound for `J(U)` with explicit constants.** Assume the hypotheses of the evaluation
of `J(U)` by the residue theorem (`oesterleIntegral_partialEuler_eq`: `d ≥ 1`, `M > 0`, (C2), `Ψ'`
the holomorphic extension of `Ψ = L(ψ, ·)` to an open set `W ⊇ {Re s ≥ 1}` with `γΨ'` of rapid
decay, a simple zero `Ψ' = (s - 1) Ψ₁` at `1`, `σ > 3/2`, `0 < η ≤ 1/4`, `η' > 0`, and the rectangle
`[1 - η, σ] × [-η', η']` contained in `W`), with `c₁ = M Ψ₁(1)`, `c₂ = φ'(1)/φ(1)` for
`φ(s) = M^s Γ(s)² Ψ₁(s)`, and `c₃` the constant of its bound `|J₁(U)| ≤ c₃ B` on the remainder
`J₁(U)`, for every bound `B` of `|G(U, s)|` on the path `Δ`. Let `V ≥ e²` and let `P` be a finite
set of primes such that the Euler factors at the primes `p < U` have Oesterlé's shape
(`LocalShapeBelow`). If `α₆ ≥ 0` (`closingAlphaSix`), then
`|J(U)| ≥ |c₁| α₆ log d ∏_{p ∈ P} |G_p(1)|`.

The proof combines the evaluation `J(U) = c₁ G(U, 1) (log d + G'(U, 1)/G(U, 1) + c₂) + J₁(U)` with
`|z| ≥ Re z`, the bound on `J₁(U)`, the lower bounds for `|G(U, 1)|` (`norm_partialEuler_one_ge`)
and for `Re (G'(U, 1)/G(U, 1))` (`re_logDeriv_partialEuler_one_ge`), and the upper bound for
`|G(U, s)|` on `Re s ≥ 3/4` (`norm_partialEuler_le_of_three_quarters_le`); every point of the path
`Δ` has real part at least `1 - η ≥ 3/4`, where that bound applies. As printed, `α₆` contains `c₂`;
it holds with `Re c₂` in its place, which is what is stated.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, with `P(d)` restricted to the primes below `U`. -/
theorem closingAlphaSix_mul_le_norm_oesterleIntegral (hd : 1 ≤ d) (hM : 0 < M)
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {W : Set ℂ} {Ψ' Ψ₁ : ℂ → ℂ} (hWo : IsOpen W) (hsub : {s : ℂ | 1 ≤ s.re} ⊆ W)
    (hΨ'eq : ∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1))
    (hΨ₁ : DifferentiableOn ℂ Ψ₁ W) (hΨfac : ∀ s ∈ W, Ψ' s = (s - 1) * Ψ₁ s) (hΨ₁1 : Ψ₁ 1 ≠ 0)
    {σ : ℝ} (hσ : 3 / 2 < σ) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hη' : 0 < η')
    (hR : Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ W) {P : Finset ℕ} {U V : ℝ} (hV : Real.exp 2 ≤ V)
    (hshape : LocalShapeBelow α β α' β' P U V)
    (hα₆ : 0 ≤ closingAlphaSix α β α' β' P V d (M * Ψ₁ 1)
      (deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1))
      (residueRemainderConst M Ψ' η η')) :
    ‖(M : ℂ) * Ψ₁ 1‖ * closingAlphaSix α β α' β' P V d (M * Ψ₁ 1)
        (deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1))
        (residueRemainderConst M Ψ' η η') * Real.log d *
        ∏ p ∈ P, ‖eulerFactor α β α' β' p 1‖ ≤
      ‖oesterleIntegral d M ψ (partialEuler α β α' β' U) σ‖ := by
  obtain ⟨-, heq, -, -, hJ₁⟩ := oesterleIntegral_partialEuler_eq hd hM hC2 hWo hsub hΨ'eq hdec
    hΨ₁ hΨfac hΨ₁1 hσ hη hη4 hη' hR U (α := α) (β := β) (α' := α') (β' := β')
  have he : (1 : ℝ) < Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have hV1 : 1 < V := he.trans_le hV
  set G := partialEuler α β α' β' U
  set c₁ : ℂ := (M : ℂ) * Ψ₁ 1
  set c₂ : ℂ := deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)
  set c₃ := residueRemainderConst M Ψ' η η'
  set J₁ := residueRemainder d M Ψ' G η η'
  set a₂ := ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2
  set a₃ := 4 * V ^ (-(1 / 2 : ℝ)) / (1 - V⁻¹) * Real.log V
  set K := (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 *
    ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹
  set S := ∑ p ∈ P, (deriv (eulerFactor α β α' β' p) 1 / eulerFactor α β α' β' p 1).re
  set Q₁ := ∏ p ∈ P, ‖eulerFactor α β α' β' p 1‖
  have hc₁ : 0 < ‖c₁‖ := norm_pos_iff.2 (mul_ne_zero (by exact_mod_cast hM.ne') hΨ₁1)
  -- (3.5.2), (3.5.3), (3.5.4)
  have h2 : a₂ * Q₁ ≤ ‖G 1‖ := norm_partialEuler_one_ge hC2 hV1 hshape
  have h3 : S - a₃ ≤ (deriv G 1 / G 1).re := re_logDeriv_partialEuler_one_ge hC2 hV hshape
  have h4 : ∀ s ∈ OesterleFundamentalIdentity.indentedPath η η', ‖G s‖ ≤ K * ‖G 1‖ := by
    intro s hs
    have hre : 3 / 4 ≤ s.re := by
      rcases hs with (⟨hre, -⟩ | ⟨hre, -⟩) | ⟨hre, -⟩
      · rw [hre]; norm_num
      · exact le_trans (by linarith) hre.1
      · rw [mem_singleton_iff.1 hre]; linarith
    exact norm_partialEuler_le_of_three_quarters_le hC2 hV1 hshape hre
  have hJ₁b : ‖J₁‖ ≤ c₃ * (K * ‖G 1‖) := hJ₁ _ h4
  -- `|J(U)| ≥ |G(U, 1)| (|c₁| L₀ - c₃ K)`
  set L₀ := Real.log d + (S - a₃) + c₂.re
  have hmain : ‖G 1‖ * (‖c₁‖ * L₀ - c₃ * K) ≤ ‖oesterleIntegral d M ψ G σ‖ := by
    rw [heq]
    have hre : L₀ ≤ ((Real.log d : ℂ) + deriv G 1 / G 1 + c₂).re := by
      rw [add_re, add_re, ofReal_re]
      linarith
    have hfirst : ‖G 1‖ * (‖c₁‖ * L₀) ≤
        ‖c₁ * G 1 * ((Real.log d : ℂ) + deriv G 1 / G 1 + c₂)‖ := by
      rw [norm_mul (c₁ * G 1), norm_mul c₁ (G 1)]
      calc ‖G 1‖ * (‖c₁‖ * L₀) = ‖c₁‖ * ‖G 1‖ * L₀ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hre.trans (re_le_norm _))
          (mul_nonneg (norm_nonneg c₁) (norm_nonneg (G 1)))
    have htri : ‖c₁ * G 1 * ((Real.log d : ℂ) + deriv G 1 / G 1 + c₂)‖ - ‖J₁‖ ≤
        ‖c₁ * G 1 * ((Real.log d : ℂ) + deriv G 1 / G 1 + c₂) + J₁‖ := by
      have := norm_sub_le (c₁ * G 1 * ((Real.log d : ℂ) + deriv G 1 / G 1 + c₂) + J₁) J₁
      rw [add_sub_cancel_right] at this
      linarith
    nlinarith [hfirst, htri, hJ₁b]
  -- conclusion
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd
  rcases hlog.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, zero_mul]; exact norm_nonneg _
  · have hident : ‖c₁‖ * closingAlphaSix α β α' β' P V d c₁ c₂ c₃ * Real.log d =
        a₂ * (‖c₁‖ * L₀ - c₃ * K) :=
      alphaSix_identity hc₁.ne' hpos.ne'
    have ha₂ : 0 < a₂ := by
      have h1 : V ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hV1 (by norm_num)
      have h0 : 0 ≤ V ^ (-(1 / 2 : ℝ)) := by positivity
      exact pow_pos (div_pos (by linarith) (by linarith)) 2
    have hX : 0 ≤ ‖c₁‖ * L₀ - c₃ * K := by
      have := mul_nonneg (mul_nonneg hc₁.le hα₆) hpos.le
      rw [hident] at this
      exact (mul_nonneg_iff_of_pos_left ha₂).1 this
    rw [hident]
    calc a₂ * (‖c₁‖ * L₀ - c₃ * K) * Q₁ = (a₂ * Q₁) * (‖c₁‖ * L₀ - c₃ * K) := by ring
      _ ≤ ‖G 1‖ * (‖c₁‖ * L₀ - c₃ * K) := mul_le_mul_of_nonneg_right h2 hX
      _ ≤ _ := hmain

-- `α₆` with the constants `κ₁ = -Re c₂` and `κ₂ = c₃/|c₁|` in place of `c₁`, `c₂` and `c₃`.
private lemma closingAlphaSix_kappa (α β α' β' : ℕ → ℂ) (P : Finset ℕ) (V d : ℝ) (c₁ c₂ : ℂ)
    (c₃ : ℝ) :
    closingAlphaSix α β α' β' P V d 1 ((-(-c₂.re) : ℝ) : ℂ) (c₃ / ‖c₁‖) =
      closingAlphaSix α β α' β' P V d c₁ c₂ c₃ := by
  simp only [closingAlphaSix, norm_one, div_one, neg_neg, ofReal_re]
  ring

-- Oesterlé's `c₃` is a sum of integrals of norms over segments and half-lines with ordered ends.
private lemma residueRemainderConst_nonneg (M : ℝ) (Ψ' : ℂ → ℂ) {η η' : ℝ} (hη : 0 < η)
    (hη' : 0 < η') : 0 ≤ residueRemainderConst M Ψ' η η' := by
  have h1 : 1 - η ≤ 1 := by linarith
  have h2 : -η' ≤ η' := by linarith
  unfold residueRemainderConst
  refine mul_nonneg (inv_nonneg.2 (by positivity)) ?_
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  · exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  · exact intervalIntegral.integral_nonneg h1 fun _ _ => norm_nonneg _
  · exact intervalIntegral.integral_nonneg h2 fun _ _ => norm_nonneg _
  · exact intervalIntegral.integral_nonneg h1 fun _ _ => norm_nonneg _

/-- **The lower bound for `J(U)`.** Let `M > 0`, let `Ψ'` and `Ψ₁` be as in the evaluation of `J(U)`
by the residue theorem (`oesterleIntegral_partialEuler_eq`), and let `η, η' > 0` fix its path `Δ`;
there `c₁ = M Ψ₁(1)`, `c₂ = φ'(1)/φ(1)` for `φ(s) = M^s Γ(s)² Ψ₁(s)`, and `c₃` is the constant of
its bound `|J₁(U)| ≤ c₃ B` on the remainder `J₁(U)`, for every bound `B` of `|G(U, s)|` on `Δ`.
There are a real constant `κ₁` and a constant `κ₂ ≥ 0`, depending only on `Ψ`, `M` and `Δ`, with the
following property. Assume the remaining hypotheses of that evaluation: `Ψ = L(ψ, ·)` with
holomorphic extension `Ψ'` to an open set `W ⊇ {Re s ≥ 1}`, `γΨ'` of rapid decay, `Ψ' = (s - 1) Ψ₁`
on `W` with `Ψ₁(1) ≠ 0`, `η ≤ 1/4`, `σ > 3/2` and the rectangle `[1 - η, σ] × [-η', η']` contained
in `W`. Let `-d` be a fundamental discriminant with `d > 4`, `h = h(-d)`, `U = (√d/2)^{1/m}`
Oesterlé's parameter (`oesterleU`, with `m = oesterleM h`), `V = (d/4)^{1/h}`, `P(d)` the set of
primes dividing `d` other than the largest one and `P_U(d) = {p ∈ P(d) : p < U}`, and suppose, with
`P = P_U(d)`, the hypotheses of the lower bounds for `|G(U, 1)|` and `Re (G'(U, 1)/G(U, 1))` and of
the upper bound for `|G(U, s)|` on `Re s ≥ 3/4`: (C2), `V ≥ e²` and the shape of the Euler factors
at the primes below `U` (`LocalShapeBelow`). Put
`α₆ = α₂ (1 + (∑_{p ∈ P_U(d)} Re(G_p'(1)/G_p(1)) - α₃ - κ₁ -
κ₂ α₄ ∏_{p ∈ P_U(d)} (1 - p^{-1/4})^{-2}) / log d)` (`closingAlphaSix` with `c₁ = 1`, `c₂ = -κ₁` and
`c₃ = κ₂`). If `α₆ ≥ 0`, then `|J(U)| ≥ |c₁| α₆ log d ∏_{p ∈ P_U(d)} |G_p(1)|`.

This is `closingAlphaSix_mul_le_norm_oesterleIntegral` at `P = P_U(d)`, with `κ₁ = -Re c₂` and
`κ₂ = c₃/|c₁|`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, with `P(d)` restricted to the primes below `U`. -/
theorem exists_closingAlphaSix_mul_le_norm_oesterleIntegral_of_fundamental {M : ℝ} (hM : 0 < M)
    (Ψ' Ψ₁ : ℂ → ℂ) {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    ∃ κ₁ κ₂ : ℝ, 0 ≤ κ₂ ∧ ∀ {ψ : ℕ → ℂ} {W : Set ℂ}, IsOpen W → {s : ℂ | 1 ≤ s.re} ⊆ W →
      (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) →
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) →
      DifferentiableOn ℂ Ψ₁ W → (∀ s ∈ W, Ψ' s = (s - 1) * Ψ₁ s) → Ψ₁ 1 ≠ 0 → η ≤ 1 / 4 →
      ∀ {σ : ℝ}, 3 / 2 < σ → Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ W →
      ∀ d : ℕ, ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
        (-(d : ℤ)) → 4 < d →
      ∀ α β α' β' : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
      Real.exp 2 ≤ ((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ)) →
      LocalShapeBelow α β α' β'
        ((d.primeFactors.erase (d.primeFactors.sup id)).filter
          (fun p : ℕ => (p : ℝ) < oesterleU d (gaussClassNumber (-(d : ℤ)))))
        (oesterleU d (gaussClassNumber (-(d : ℤ))))
        (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ))) →
      0 ≤ closingAlphaSix α β α' β'
        ((d.primeFactors.erase (d.primeFactors.sup id)).filter
          (fun p : ℕ => (p : ℝ) < oesterleU d (gaussClassNumber (-(d : ℤ)))))
        (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ))) d 1 ((-κ₁ : ℝ) : ℂ) κ₂ →
      ‖(M : ℂ) * Ψ₁ 1‖ * closingAlphaSix α β α' β'
          ((d.primeFactors.erase (d.primeFactors.sup id)).filter
            (fun p : ℕ => (p : ℝ) < oesterleU d (gaussClassNumber (-(d : ℤ)))))
          (((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ))) d 1 ((-κ₁ : ℝ) : ℂ) κ₂ *
          Real.log d *
          ∏ p ∈ (d.primeFactors.erase (d.primeFactors.sup id)).filter
            (fun p : ℕ => (p : ℝ) < oesterleU d (gaussClassNumber (-(d : ℤ)))),
            ‖eulerFactor α β α' β' p 1‖ ≤
        ‖oesterleIntegral d M ψ
          (partialEuler α β α' β' (oesterleU d (gaussClassNumber (-(d : ℤ))))) σ‖ := by
  refine ⟨-(deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)).re,
    residueRemainderConst M Ψ' η η' / ‖(M : ℂ) * Ψ₁ 1‖,
    div_nonneg (residueRemainderConst_nonneg M Ψ' hη hη') (norm_nonneg _), ?_⟩
  intro ψ W hWo hsub hΨ'eq hdec hΨ₁ hΨfac hΨ₁1 hη4 σ hσ hR d _ hd4 α β α' β' hC2 hV hshape hα₆
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  rw [closingAlphaSix_kappa] at hα₆ ⊢
  exact closingAlphaSix_mul_le_norm_oesterleIntegral hd hM hC2 hWo hsub hΨ'eq hdec hΨ₁ hΨfac hΨ₁1
    hσ hη hη4 hη' hR hV hshape hα₆

end OesterleFundamentalIdentity
end MetaMathlibExt
