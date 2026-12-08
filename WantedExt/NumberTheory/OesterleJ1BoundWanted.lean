/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.LSeries.OesterleResidueRemainderBound
public import MathlibExt.Analysis.PerronKernel

/-!
# Oesterlé's bound for `J₁(U)`
-/

namespace MetaMathlibExt.OesterleFundamentalIdentity

@[expose] public section

open Complex MeasureTheory Set

/-- **Statement of the indented-contour estimate.**
The discriminant, analytic hypotheses, convergence clauses and supremum bound. -/
public def j1BoundStatement : Prop :=
    ∀ (d : ℤ) (M : ℝ) (ψ g α β α' β' : ℕ → ℂ)
      (hdisc : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
      (hd : 4 < (d : ℝ)) (hM : 0 < M)
      (hψ : ∀ s : ℂ, 1 < s.re → LSeriesSummable ψ s)
      (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
      (hprod : ∀ s : ℂ, 3 / 2 < s.re →
        HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
      (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ Real.sqrt p ∧ ‖β p‖ ≤ Real.sqrt p ∧
        ‖α' p‖ ≤ Real.sqrt p ∧ ‖β' p‖ ≤ Real.sqrt p)
      (F : ℂ → ℂ) (hFd : Differentiable ℂ F)
      (hFeq : ∀ s : ℂ, 3 / 2 < s.re →
        F s = (d : ℂ) ^ s * ((M : ℂ) ^ s * Gamma s ^ 2) * LSeries ψ s * LSeries g s)
      (hFdec : RapidDecayInStrips F Set.univ) (hsymm : ∀ s, F (2 - s) = F s)
      (hzero : ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s, F s = (s - 1) ^ 3 * F₁ s)
      (η η' : ℝ) (hη : 0 < η) (hηquarter : η ≤ 1 / 4) (hη' : 0 < η')
      (V : Set ℂ) (Ψ : ℂ → ℂ) (hV : IsOpen V) (hVhalf : {s | 1 ≤ s.re} ⊆ V)
      (hVcontour : indentedPath η η' ⊆ V) (hΨhol : DifferentiableOn ℂ Ψ V)
      (hΨeq : ∀ s : ℂ, 1 < s.re → Ψ s = LSeries ψ s)
      (hΨdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ s) (Ici 1)),
      (IntegrableOn (fun t : ℝ =>
          ‖(M : ℂ) ^ (1 + t * I) * Gamma (1 + t * I) ^ 2 * Ψ (1 + t * I) *
            ((1 + t * I - 1) ^ 3)⁻¹‖) (Iic (-η')) ∧
        IntervalIntegrable (fun x : ℝ =>
          ‖(M : ℂ) ^ (x + (-η' : ℝ) * I) * Gamma (x + (-η' : ℝ) * I) ^ 2 *
            Ψ (x + (-η' : ℝ) * I) * ((x + (-η' : ℝ) * I - 1) ^ 3)⁻¹‖)
          volume (1 - η) 1 ∧
        IntervalIntegrable (fun t : ℝ =>
          ‖(M : ℂ) ^ ((1 - η : ℝ) + t * I) * Gamma ((1 - η : ℝ) + t * I) ^ 2 *
            Ψ ((1 - η : ℝ) + t * I) * (((1 - η : ℝ) + t * I - 1) ^ 3)⁻¹‖)
          volume (-η') η' ∧
        IntervalIntegrable (fun x : ℝ =>
          ‖(M : ℂ) ^ (x + η' * I) * Gamma (x + η' * I) ^ 2 * Ψ (x + η' * I) *
            ((x + η' * I - 1) ^ 3)⁻¹‖) volume (1 - η) 1 ∧
        IntegrableOn (fun t : ℝ =>
          ‖(M : ℂ) ^ (1 + t * I) * Gamma (1 + t * I) ^ 2 * Ψ (1 + t * I) *
            ((1 + t * I - 1) ^ 3)⁻¹‖) (Ici η')) ∧
      ∀ U : ℝ, 1 ≤ U →
        BddAbove ((fun s : ℂ => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') ∧
        ‖residueRemainder (d : ℝ) M Ψ (partialEuler α β α' β' U) η η'‖ ≤
          residueRemainderConst M Ψ η η' *
            sSup ((fun s : ℂ => ‖partialEuler α β α' β' U s‖) '' indentedPath η η')

/-- **Oesterlé's bound for `J₁(U)` (3.2.2).**
Let `-d` be a fundamental imaginary quadratic discriminant with `d > 4`, and assume the
following analytic and Euler-product hypotheses used for the estimate: absolute convergence
of the two Dirichlet series in their stated half-planes, the Euler product and prime
coefficient bounds, an entire completed function `F` with its functional equation, rapid
decay and a zero of order at least three at `1`, and a holomorphic continuation `Ψ` with
rapid decay of `γΨ` on `Re s ≥ 1`, where `γ(s) = M^s Γ(s)²` and `M > 0`.

For `0 < η ≤ 1/4` and `η' > 0`, let `Δ = indentedPath η η'`. The open set `V` contains both
the closed half-plane and the contour. Oesterlé's condition (C4) also requires a simple zero
of `Ψ` at `1`; that hypothesis is not needed for this estimate.

Put `G(U, s) = partialEuler α β α' β' U s`,
`J₁(U) = residueRemainder d M Ψ (G(U, ·)) η η'` and
`c₃ = residueRemainderConst M Ψ η η'`. These are the upward-oriented contour integral
`∫_Δ d^(s-1) γ(s) Ψ(s) G(U,s) (s-1)⁻³ ds/(2πi)` and the arclength integral
`∫_Δ |γ(s) Ψ(s) (s-1)⁻³| |ds|/(2π)`, respectively. The inverse at zero is zero.
The two ray integrands are integrable and the three segment integrands are interval
integrable, so the integral defining `c₃` is finite. For every real `U ≥ 1`, the set of norms
of `G(U, ·)` on `Δ` is bounded above and `|J₁(U)| ≤ c₃ sup_{s ∈ Δ} |G(U,s)|`, with the
supremum interpreted as the real `sSup`.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire
Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3, pp. 314–315, especially §3.2,
(3.2.2) and the definition of `c₃`.
https://www.numdam.org/item/SB_1983-1984__26__309_0/ -/
public theorem_wanted j1_bound : j1BoundStatement

public theorem j1_bound_proved : j1BoundStatement := by
  intro d M ψ g α β α' β' hdisc hd hM hψ hg hprod hC2 F hFd hFeq hFdec hsymm hzero
    η η' hη hηquarter hη' V Ψ hV hVhalf hVcontour hΨhol hΨeq hΨdec
  have hd1 : 1 ≤ (d : ℝ) := by linarith
  obtain ⟨hl, hu, hb, hv, ht, _, _⟩ :=
    norm_residueRemainder_le_sSup hC2 1 hd1 hM hη hηquarter hη' hVhalf hVcontour hΨhol hΨdec
  refine ⟨⟨hl, hb, hv, ht, hu⟩, fun U _ => ?_⟩
  exact (norm_residueRemainder_le_sSup hC2 U hd1 hM hη hηquarter hη'
    hVhalf hVcontour hΨhol hΨdec).2.2.2.2.2

end

end MetaMathlibExt.OesterleFundamentalIdentity
