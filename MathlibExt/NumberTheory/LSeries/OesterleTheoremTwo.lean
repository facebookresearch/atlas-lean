/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleConditionsGiveHypotheses
public import MathlibExt.NumberTheory.LSeries.OesterleTheoremTwoClosing

/-!
# Oesterlé's form of Goldfeld's class number criterion (Théorème 2)

Let `M > 0`, `γ(s) = M^s Γ(s)²` and `Ψ = Σ ψ_n n^{-s}` satisfy Oesterlé's conditions (C1) and (C4).
There is a constant `c > 0`, depending only on `M` and `Ψ`, such that for every fundamental
discriminant `D = -d` with `d > 4` and every Dirichlet series `G` satisfying (C1)–(C3),
`min(1, ∏_{p ∈ P(d)} |G_p(1)|/(1 + p^{-1})) log d ≤ c h(D)`.

## Proof

The conditions give the hypotheses of the steps of the proof
(`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_conditions_give_hypotheses`), and the closing
of the proof (`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_theorem_two_closing`) gives the
inequality with `c = sup(λ, (c₅/|c₁|)(1 + c₇(λ)) κ(λ))` for any `λ ≥ λ₀`.

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.oesterle_theorem_two`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set Filter
open scoped LSeries.notation Topology

/-- **Oesterlé's form of Goldfeld's class number criterion (Théorème 2).** Let `M > 0`,
`γ(s) = M^s Γ(s)²` and `Ψ(s) = Σ ψ_n n^{-s}` satisfy Oesterlé's conditions (C1) for `Ψ`,
`Ψ(s) ≪ ζ(2s - 1)²`, that is `|ψ_n| ≤ √n z_n` with `z_n` the coefficients of `ζ(2s)²`
(`zetaTwoSqCoeffs`), and (C4): `Ψ` extends to a function `Ψ'` holomorphic on an open set
containing `Re s ≥ 1`, with a simple zero at `s = 1`, and `γΨ'` is of rapid decay at infinity in
the vertical strips of `Re s ≥ 1` (`RapidDecayInStrips`). Then there is a constant `c > 0`,
depending only on `M` and `Ψ`, with the following property. Let `D = -d` be a fundamental
discriminant with `d > 4`, `h(D)` its Gauss class number, `χ_D` the Kronecker symbol,
`K = ℚ(√D)`, and `P(d)` the set of primes dividing `d` other than the largest. Let
`G(s) = Σ g_n n^{-s}` satisfy:
* (C1) `|g_n| ≤ √n (ν_D ⋆ ν_D)(n)` for `n ≥ 1`, with `ν_D = |μ| ⋆ χ_D`. Oesterlé writes (C1) as
  `G(s) ≪ (ζ_K(s−1/2)/ζ(2s−1))²`, which takes this form once `ν_D` is identified with the
  coefficients of `ζ_K(s)/ζ(2s)` (his (1.3.2)); that identification is not proved here.
* (C2) `G = ∏_p G_p` for `Re s > 3/2`, with
  `G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))`
  (`eulerFactor`) and `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`;
* (C3) `d^s γ(s) Ψ(s) G(s)` extends to an entire function `F` of rapid decay in vertical strips,
  with `F(2 - s) = F(s)` and a zero of order at least `3` at `s = 1`.

Then `min(1, ∏_{p ∈ P(d)} |G_p(1)|/(1 + p^{-1})) log d ≤ c h(D)`.

The statement is existential in `c`; the proof takes `c = sup(λ, (c₅/|c₁|)(1 + c₇(λ)) κ(λ))`
with `λ = max(λ₀, 1)`, `c₁ = M Ψ₁(1)` (`Ψ = (s - 1) Ψ₁`), `c₅ = (2π⁴/3) M^{3/2}`, and `λ₀`,
`c₇`, `κ` from `oesterle_theorem_two_closing`, and does not record Oesterlé's claim that `c₇` is
effectively computable.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1)–(C4) (p. 314) and
Théorème 2 (p. 318), with its proof in §§3.1–3.5 (pp. 314–319). -/
theorem oesterle_theorem_two {M : ℝ} (hM : 0 < M) {ψ : ℕ → ℂ}
    (hC1ψ : ∀ n : ℕ, n ≠ 0 → ‖ψ n‖ ≤ √(n : ℝ) * zetaTwoSqCoeffs n)
    (hC4 : ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ,
      ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-(d : ℤ)) →
      4 < d → ∀ (g α β α' β' : ℕ → ℂ) (F : ℂ → ℂ),
      (∀ n : ℕ, n ≠ 0 → ‖g n‖ ≤ √(n : ℝ) *
        ((AbsMoebiusKronecker.nu (-(d : ℤ)) ⍟ AbsMoebiusKronecker.nu (-(d : ℤ))) n : ℝ)) →
      (∀ s : ℂ, 3 / 2 < s.re →
        HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s)) →
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p) →
      Differentiable ℂ F →
      (∀ s : ℂ, 3 / 2 < s.re →
        F s = ((d : ℝ) : ℂ) ^ s * ((M : ℂ) ^ s * Gamma s ^ 2) * LSeries ψ s * LSeries g s) →
      RapidDecayInStrips F univ → (∀ s, F (2 - s) = F s) →
      (∀ k < 3, iteratedDeriv k F 1 = 0) →
      min 1 (∏ p ∈ d.primeFactors.erase (d.primeFactors.sup id),
          ‖eulerFactor α β α' β' p 1‖ / (1 + (p : ℝ)⁻¹)) * Real.log d ≤
        c * gaussClassNumber (-(d : ℤ)) := by
  obtain ⟨⟨hψ, hψs, V, Ψ', Ψ₁, hVo, hsub, -, hΨ'eq, hdec, hΨ₁, hΨfac, hΨ₁1, hrect⟩, hd⟩ :=
    oesterle_conditions_give_hypotheses hC1ψ hC4
  obtain ⟨η, η', hη, hη4, hη', hR⟩ := hrect 2 (by norm_num)
  obtain ⟨lam₀, c₇, κ, -, hκ, hclose⟩ := oesterle_theorem_two_closing hM hVo hsub hΨ'eq hdec hΨ₁
    hΨfac hΨ₁1 hψ hψs (σ := 2) (by norm_num) hη hη4 hη' hR
  set lam := max lam₀ 1
  refine ⟨max lam (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) / ‖(M : ℂ) * Ψ₁ 1‖ * (1 + c₇ lam) *
    κ lam), lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _)),
    fun d hD hd4 g α β α' β' F hC1g hprod hC2 hFd hFeq hFdec hsymm hF0 => ?_⟩
  obtain ⟨hg, hC1, -, hzero⟩ := hd d hD hd4 g F hC1g hFd hF0
  exact hclose lam (le_max_left _ _) d hD hd4 g α β α' β' F hg hprod hC2 hC1 hFd hFeq hFdec
    hsymm hzero

end OesterleFundamentalIdentity
end MetaMathlibExt
