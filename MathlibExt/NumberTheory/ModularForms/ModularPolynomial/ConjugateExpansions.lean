/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.HeckeCosets
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.SlashInvariant

/-!
# The `q`-expansions of the conjugates of `j(ℓτ)` for a prime `ℓ`

Let `ℓ` be a prime, `ζ = e^{2πi/ℓ}` (`ModularCurve.PhiGen.expRootUnit`) and `t = e^{2πiτ/ℓ}`, so
that `t ^ ℓ = q = e^{2πiτ}`. `ModularCurve.PhiGen.conj ℓ ζ i` is the Laurent series in `t`
obtained from the `q`-expansion of `j` by the substitution `t ↦ t ^ (ℓ * ℓ)` (for `i = 0`) or
`t ↦ ζ ^ b t` (for `i = b + 1`). `ModularCurve.PhiGen.realL_conj_jFunction` states that these
series are the expansions in `t` of `j(ℓτ)` and of `j((τ + b)/ℓ)`, `0 ≤ b < ℓ`
(`ModularCurve.RealL ℓ`), for `j = E₄³/Δ` (`WLight.jFunction`).

This connects the formal construction of the modular polynomial on `q`-series
(`ModularCurve.PhiGen`) with the analytic `j`-function, starting from its level-one expansion
`ModularCurve.realL_jqC`; main's `ModularPolynomial/AnalyticDescent.lean` proves the same for
the series over a cyclotomic field in a private lemma.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19, proof
  of Theorem 19.17, pp. 8–9 (cited as stated).
* D. A. Cox, *Primes of the Form x² + ny²*, 3rd ed., 2022, p. 180, (11.13) (cited as stated, as
  in the docstring of `ModularCurve.cosetSubst`).
-/

@[expose] public section

open UpperHalfPlane

namespace ModularCurve.PhiGen

/-- The primitive `ℓ`-th root of unity `e^{2πi/ℓ}`, as a unit of `ℂ`. -/
noncomputable def expRootUnit (ℓ : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ℓ)) (Complex.exp_ne_zero _)

/-- **The `q`-expansions of the conjugates of `j(ℓτ)` for a prime `ℓ`.** Let `ℓ` be a prime,
`ζ = e^{2πi/ℓ}` (`ModularCurve.PhiGen.expRootUnit`) and, for `τ` in the upper half-plane,
`t = e^{2πiτ/ℓ}`. Then, for `j = E₄³/Δ` (`WLight.jFunction`) with `q`-expansion
`j(τ) = ∑ cₘ qᵐ`, the functions `j(ℓτ)` and `j((τ + b)/ℓ)`, for `0 ≤ b < ℓ`, have the convergent
expansions `j(ℓτ) = ∑ cₘ t^{ℓ²m}` and `j((τ + b)/ℓ) = ∑ ζ^{bm} cₘ tᵐ` in `t`: these are the series
`ModularCurve.PhiGen.conj ℓ ζ 0` and `ModularCurve.PhiGen.conj ℓ ζ (b + 1)`, realized in the sense
of `ModularCurve.RealL ℓ`. Here `ℓτ` is `ModularForm.heckeDiagMatrix ℓ • τ` and `(τ + b)/ℓ` is
`ModularForm.heckeUpperMatrix ℓ b • τ`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 19,
proof of Theorem 19.17, pp. 8–9 (cited as stated). -/
theorem realL_conj_jFunction (ℓ : ℕ) [Fact ℓ.Prime] :
    RealL ℓ (conj ℓ (expRootUnit ℓ) 0)
        (fun τ => WLight.jFunction (ModularForm.heckeDiagMatrix ℓ • τ)) ∧
      ∀ b : Fin ℓ, RealL ℓ (conj ℓ (expRootUnit ℓ) b.succ)
        (fun τ => WLight.jFunction (ModularForm.heckeUpperMatrix ℓ (b : ℕ) • τ)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hjq : coeffEmb ℂ jq = jqC := by
    ext m
    simp [jqC_coeff]
  refine ⟨fun τ => ?_, fun b τ => ?_⟩
  · rw [conj_zero, hjq]
    exact hasSum_qParam_heckeDiagMatrix_smul ℓ jqC WLight.jFunction realL_jqC τ
  · refine (hasSum_qParam_heckeMatrix_smul ℓ (b : ℕ) jqC WLight.jFunction realL_jqC τ).congr_fun
      fun m => ?_
    rw [conj_succ, hjq, qTwist_coeff]
    have e : ((expRootUnit ℓ ^ (b : ℕ)) ^ m : ℂˣ).val =
        Complex.exp (2 * Real.pi * Complex.I * (b : ℕ) * m / ℓ) := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
      change (Complex.exp (2 * Real.pi * Complex.I / ℓ) ^ (b : ℕ)) ^ m = _
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
      congr 1
      ring
    rw [e]

end ModularCurve.PhiGen
