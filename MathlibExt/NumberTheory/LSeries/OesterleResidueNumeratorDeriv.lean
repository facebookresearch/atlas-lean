/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePartialEulerHolomorphic
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The derivative at `s = 1` of Oesterlé's residue numerator `ψ_U`

Let `d, M > 0`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), let `U` be real and
let `Ψ₁` be complex differentiable at `1` with `Ψ₁(1) ≠ 0`. With `φ(s) = M^s Γ(s)² Ψ₁(s)` and
`ψ_U(s) = d^{s-1} φ(s) G(U, s)`, the function `ψ_U` is complex differentiable at `s = 1` and
`ψ_U'(1) = c₁ G(U, 1) (log d + c₂) + c₁ G'(U, 1)` with `c₁ = φ(1) = M Ψ₁(1) ≠ 0` and
`c₂ = φ'(1) / φ(1)`
(`MetaMathlibExt.OesterleFundamentalIdentity.hasDerivAt_residueNumerator`). If `Ψ₁` is holomorphic
at `1`, then so is `ψ_U`, with the same formula
(`MetaMathlibExt.OesterleFundamentalIdentity.analyticAt_residueNumerator`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex

variable {α β α' β' : ℕ → ℂ}

/-- **The derivative at one of the residue numerator `ψ_U`.** Let `d, M > 0`, let
`α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`,
let `U` be real and `G(U, s) = ∏_{p<U} G_p(s)`, and let `Ψ₁` be complex differentiable at `1`
with `Ψ₁(1) ≠ 0`. Put `φ(s) = M^s Γ(s)² Ψ₁(s)`, `c₁ = φ(1)` and `c₂ = φ'(1) / φ(1)`. Then
`c₁ = M Ψ₁(1) ≠ 0`, the function
`ψ_U(s) = d^{s-1} φ(s) G(U, s)` is complex differentiable at `s = 1`, and
`ψ_U'(1) = c₁ G(U, 1) (log d + c₂) + c₁ G'(U, 1)`, where `G'(U, s)` is the derivative in `s`.

Here `Ψ = (s - 1) Ψ₁` and `γ(s) = M^s Γ(s)²`, so that `φ = γΨ/(s - 1)` for `s ≠ 1`, and `φ` is the
extension of this quotient to `s = 1` by `φ(1) = γ(1) Ψ₁(1)`. For `s ≠ 1`, `ψ_U(s) (s - 1)^{-2}` is
the integrand `d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3}` of `J(U)`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the constants `c₁`, `c₂` and the main
term of (3.2.1)). -/
theorem hasDerivAt_residueNumerator
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {Ψ₁ : ℂ → ℂ} (hΨ₁ : DifferentiableAt ℂ Ψ₁ 1)
    (hΨ₁1 : Ψ₁ 1 ≠ 0) :
    (M : ℂ) ^ (1 : ℂ) * Gamma 1 ^ 2 * Ψ₁ 1 = M * Ψ₁ 1 ∧ (M : ℂ) * Ψ₁ 1 ≠ 0 ∧
      DifferentiableAt ℂ
        (fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
          partialEuler α β α' β' U s) 1 ∧
      deriv (fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
          partialEuler α β α' β' U s) 1 =
        (M * Ψ₁ 1) * partialEuler α β α' β' U 1 *
            (Real.log d + deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)) +
          (M * Ψ₁ 1) * deriv (partialEuler α β α' β' U) 1 := by
  have hc₁ : (M : ℂ) ^ (1 : ℂ) * Gamma 1 ^ 2 * Ψ₁ 1 = M * Ψ₁ 1 := by
    rw [cpow_one, Gamma_one, one_pow, mul_one]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc₁0 : (M : ℂ) * Ψ₁ 1 ≠ 0 := mul_ne_zero hM0 hΨ₁1
  have hφ : DifferentiableAt ℂ (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 := by
    have hG : DifferentiableAt ℂ Gamma 1 :=
      differentiableAt_Gamma 1 fun m h => by
        have := congrArg re h
        simp at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact ((differentiableAt_id.const_cpow (Or.inl hM0)).mul (hG.pow 2)).mul hΨ₁
  have hGU : DifferentiableAt ℂ (partialEuler α β α' β' U) 1 :=
    ((partialEuler_holomorphic hC2 U).1 1 (by norm_num)).differentiableAt
      (isOpen_lt continuous_const continuous_re |>.mem_nhds (by norm_num))
  have hpow : HasDerivAt (fun s : ℂ => (d : ℂ) ^ (s - 1)) (Real.log d) 1 := by
    have h := ((hasDerivAt_id' (1 : ℂ)).sub_const 1).const_cpow (c := (d : ℂ)) (Or.inl hd0)
    convert h using 1
    rw [sub_self, cpow_zero, one_mul, mul_one, ofReal_log hd.le]
  have hall : HasDerivAt (fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
      partialEuler α β α' β' U s) _ 1 := (hpow.mul hφ.hasDerivAt).mul hGU.hasDerivAt
  refine ⟨hc₁, hc₁0, hall.differentiableAt, ?_⟩
  rw [hall.deriv]
  simp only [Pi.mul_apply, sub_self, cpow_zero, one_mul]
  rw [hc₁]
  field_simp

/-- **The derivative at one of the residue numerator `ψ_U`, holomorphic form.** Let `d, M > 0`, let
`α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`,
let `U` be real and `G(U, s) = ∏_{p<U} G_p(s)`, and let `Ψ₁` be holomorphic at `1` with
`Ψ₁(1) ≠ 0`. Put
`φ(s) = M^s Γ(s)² Ψ₁(s)`, `c₁ = φ(1)` and `c₂ = φ'(1) / φ(1)`. Then `c₁ = M Ψ₁(1) ≠ 0`, the function
`ψ_U(s) = d^{s-1} φ(s) G(U, s)` is holomorphic at `s = 1`, and
`ψ_U'(1) = c₁ G(U, 1) (log d + c₂) + c₁ G'(U, 1)`, where `G'(U, s)` is the derivative in `s`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the constants `c₁`, `c₂` and the main
term of (3.2.1)). -/
theorem analyticAt_residueNumerator
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) {Ψ₁ : ℂ → ℂ} (hΨ₁ : AnalyticAt ℂ Ψ₁ 1)
    (hΨ₁1 : Ψ₁ 1 ≠ 0) :
    (M : ℂ) ^ (1 : ℂ) * Gamma 1 ^ 2 * Ψ₁ 1 = M * Ψ₁ 1 ∧ (M : ℂ) * Ψ₁ 1 ≠ 0 ∧
      AnalyticAt ℂ
        (fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
          partialEuler α β α' β' U s) 1 ∧
      deriv (fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
          partialEuler α β α' β' U s) 1 =
        (M * Ψ₁ 1) * partialEuler α β α' β' U 1 *
            (Real.log d + deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)) +
          (M * Ψ₁ 1) * deriv (partialEuler α β α' β' U) 1 := by
  obtain ⟨h1, h2, -, h4⟩ :=
    hasDerivAt_residueNumerator hC2 U hd hM hΨ₁.differentiableAt hΨ₁1
  refine ⟨h1, h2, ?_, h4⟩
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hev : ∀ᶠ z in nhds (1 : ℂ), 1 / 2 < z.re := hopen.mem_nhds (by norm_num)
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hev, Complex.analyticAt_iff_eventually_differentiableAt.1 hΨ₁] with z hz hΨz
  have hG : DifferentiableAt ℂ Gamma z :=
    differentiableAt_Gamma z fun m h => by
      have := congrArg re h
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hE : DifferentiableAt ℂ (partialEuler α β α' β' U) z :=
    ((partialEuler_holomorphic hC2 U).1 z hz).differentiableAt (hopen.mem_nhds hz)
  exact (((differentiableAt_id.sub_const 1).const_cpow (Or.inl hd0)).mul
    (((differentiableAt_id.const_cpow (Or.inl hM0)).mul (hG.pow 2)).mul hΨz)).mul hE

/-- **The derivative at `1` of the residue numerator.** Let `-d` be a fundamental discriminant with
`d > 4`, let `M > 0`, `γ(s) = M^s Γ(s)²`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition
(C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, and for real `U` let `G(U, s) = ∏_{p<U} G_p(s)`. Let `Ψ₁`
be holomorphic at `1` with `Ψ₁(1) ≠ 0` (so that `Ψ(s) = (s - 1) Ψ₁(s)` has a simple zero at `1`),
and
put `φ = γ Ψ₁`, `c₁ = φ(1) = M Ψ₁(1)`, `c₂ = φ'(1)/φ(1)` and `ψ_U(s) = d^{s - 1} φ(s) G(U, s)`. Then
`ψ_U` is holomorphic at `s = 1` and `ψ_U'(1) = c₁ G(U, 1)(log d + c₂) + c₁ G'(U, 1)`, where
`G'(U, s)` is the derivative in `s`.

This is `analyticAt_residueNumerator` at a fundamental discriminant, without its evaluation of `c₁`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (the constants `c₁`, `c₂` and the main
term of (3.2.1)). -/
theorem analyticAt_residueNumerator_of_fundamental
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d) {M : ℝ}
    (hM : 0 < M) {Ψ₁ : ℂ → ℂ} (hΨ₁ : AnalyticAt ℂ Ψ₁ 1) (hΨ₁1 : Ψ₁ 1 ≠ 0) :
    AnalyticAt ℂ
        (fun s => ((d : ℝ) : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
          partialEuler α β α' β' U s) 1 ∧
      deriv (fun s => ((d : ℝ) : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) *
          partialEuler α β α' β' U s) 1 =
        (M * Ψ₁ 1) * partialEuler α β α' β' U 1 *
            (Real.log d + deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)) +
          (M * Ψ₁ 1) * deriv (partialEuler α β α' β' U) 1 :=
  (analyticAt_residueNumerator hC2 U (d := (d : ℝ))
    (by have : (4 : ℝ) < d := by exact_mod_cast hd
        linarith) hM hΨ₁ hΨ₁1).2.2

end OesterleFundamentalIdentity
end MetaMathlibExt
