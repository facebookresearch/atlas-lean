/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionContinuationGamma1
public import MathlibExt.NumberTheory.ModularForms.PeterssonPositive

/-!
# Rankin's theorem on the convolution of two cusp forms on `Γ₀(N)`

For cusp forms `f, g` of weight `k ≥ 1` on `Γ₀(N)`, the Rankin `L`-function
`ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}` continues to `ℂ` with at most a simple pole at `s = 1`, of residue
`2π² (4π)^{k-1} φ(N) ⟨f, g⟩ / (N² (k-1)!)` (`MetaMathlibExt.rankin_convolution_continuation`). The
statements are the case `Γ₀(N)` of those of `RankinConvolutionContinuationGamma1`, through
`CuspForm.restrict` to `Γ₁(N)`.
-/

@[expose] public section

open UpperHalfPlane Filter MeasureTheory
open scoped MatrixGroups Real Topology

namespace MetaMathlibExt

variable {N : ℕ} {k : ℤ}

-- On `Re s > 1` the continuation is Rankin's `L`-function.
lemma rankinConvolutionCont_eq (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : 1 < s.re) :
    rankinConvolutionCont N f g s = LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
      LSeries (fun n => (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n))
        (s + k - 1) := by
  have h := RankinGamma1.rankinConvolutionCont_eq hN hk
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hs
  simp only [CuspForm.coe_restrict] at h
  exact h

-- The pieces of the continuation are differentiable.
lemma differentiable_rankinEpsteinIntegral (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {d : ℕ} (hd : d ∣ N) :
    Differentiable ℂ (rankinEpsteinIntegral f g d) := by
  have h := RankinGamma1.differentiable_rankinEpsteinIntegral hN
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hd
  simp only [CuspForm.coe_restrict] at h
  exact h

lemma analyticAt_rankinConvolutionCont (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (rankinConvolutionCont N f g) s := by
  have h := RankinGamma1.analyticAt_rankinConvolutionCont hN
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hs
  simp only [CuspForm.coe_restrict] at h
  exact h

-- The residue of the continuation at `s = 1`.
lemma tendsto_sub_one_mul_rankinConvolutionCont (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    Tendsto (fun s => (s - 1) * rankinConvolutionCont N f g s) (𝓝[≠] 1)
      (𝓝 (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient / (N ^ 2 * ((k - 1).toNat).factorial) :
        ℝ) : ℂ) * rankinPetersson f g)) := by
  have h := RankinGamma1.tendsto_sub_one_mul_rankinConvolutionCont hN hk
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g)
  simp only [CuspForm.coe_restrict] at h
  exact h

-- The continuation extends to an entire function exactly when `P = 0`.
lemma rankinConvolutionCont_entire_iff (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ 1 → G s = rankinConvolutionCont N f g s) ↔
      rankinPetersson f g = 0 := by
  have h := RankinGamma1.rankinConvolutionCont_entire_iff hN hk
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g)
  simp only [CuspForm.coe_restrict] at h
  exact h

/-- **Rankin's theorem on the convolution of two cusp forms on `Γ₀(N)`.** Let `N ≥ 1`, let `k ≥ 1`,
let `f = ∑ aₙ qⁿ` and `g = ∑ bₙ qⁿ` be cusp forms of weight `k` on `Γ₀(N)`, let
`ζ_N(s) = ∑_{(n, N) = 1} n^{-s}`, and let `⟨f, g⟩ = ∫_D f(z) \overline{g(z)} yᵏ dμ` over the
fundamental set `D` of `Γ₀(N)` (`rankinPetersson`; it is `CuspForm.petersson g f`). Then
`L_{f,g}(s) = ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}`, for `Re s > 1`, is the restriction of the function
`L = rankinConvolutionCont N f g`, which is analytic on `ℂ` except at `s = 1`, where
$$\lim_{s \to 1} (s - 1) L(s) = \frac{2\pi^2 (4\pi)^{k-1} \varphi(N)}{N^2 (k-1)!}\,
  \langle f, g \rangle;$$
so `L` extends to an entire function exactly when `⟨f, g⟩ = 0`. More precisely, away from the
poles `0, -1, -2, …` of `Γ`,
$$\left(\frac{2\pi}{\sqrt N}\right)^{-2s} \Gamma(s)\, \Gamma(s + k - 1)\, L(s) =
  \frac{(4\pi)^{k-1}}{2} \sum_{d \mid N} \mu(d)\, d^{-s} \int_D f(z)\, \overline{g(z)}\, y^k\,
  \Lambda(Nz/d, s)\, d\mu(z),$$
with `Λ(w, s)` the completed Epstein zeta function (`completedEpsteinZeta'`), and each integral is
`I⁰_d(s) - ⟨f, g⟩/s - ⟨f, g⟩/(1 - s)` with `I⁰_d` entire, so its only possible poles are simple, at
`s = 1` and `s = 0`, with residues `⟨f, g⟩` and `-⟨f, g⟩`. For `f ≠ 0`, `⟨f, f⟩` is a positive real
number, so for `g = f` the pole is there and its residue is positive.

`L(s) = c(s) [Γ(s)⁻¹ ∑ μ(d) d^{-s} (I⁰_d(s) + ⟨f, g⟩/(s - 1)) - ⟨f, g⟩ Γ(s + 1)⁻¹ ∑ μ(d) d^{-s}]`
with `c(s) = ((4π)^{k-1}/2) (2π/√N)^{2s} / Γ(s + k - 1)`. Ogg's identity on `Re s > 1`
(`rankin_identity_of_one_lt_re`) identifies it with `L_{f,g}`; the integrals `I⁰_d` are entire
(`rankinEpsteinIntegral_properties`), `1/Γ` is entire, and `∑_{d ∣ N} μ(d)/d = φ(N)/N`
(`sum_moebius_div`) gives the residue; positivity is `CuspForm.petersson_self_pos`. The page states
the theorem for even `k ≥ 2`; it holds for every `k ≥ 1`.

Source: A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, p. 304,
Theorem 3 (Rankin), and W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975),
§4, pp. 312–313 (both cited, not read); the proof here is worked out from the identity. -/
theorem rankin_convolution_continuation [NeZero N] (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    (∀ s : ℂ, 1 < s.re → rankinConvolutionCont N f g s =
      LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
        LSeries (fun n => (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n))
          (s + k - 1)) ∧
    (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (rankinConvolutionCont N f g) s) ∧
    Tendsto (fun s => (s - 1) * rankinConvolutionCont N f g s) (𝓝[≠] 1)
      (𝓝 (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient / (N ^ 2 * ((k - 1).toNat).factorial) :
        ℝ) : ℂ) * rankinPetersson f g)) ∧
    ((∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ 1 → G s = rankinConvolutionCont N f g s) ↔
      rankinPetersson f g = 0) ∧
    (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma s * Complex.Gamma (s + k - 1) *
        rankinConvolutionCont N f g s =
        (4 * (π : ℂ)) ^ (k - 1) / 2 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (d : ℂ) ^ (-s) * ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
            f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
              completedEpsteinZeta' ((N : ℂ) * z / d) s) ∧
    (∀ d ∈ N.divisors, Differentiable ℂ (rankinEpsteinIntegral f g d) ∧ ∀ s : ℂ,
      ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
        f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
          completedEpsteinZeta' ((N : ℂ) * z / d) s =
        rankinEpsteinIntegral f g d s - rankinPetersson f g / s - rankinPetersson f g / (1 - s)) ∧
    rankinPetersson f g = CuspForm.petersson g f ∧
    (f ≠ 0 → (rankinPetersson f f).im = 0 ∧ 0 < (rankinPetersson f f).re) := by
  have hN : 0 < N := Nat.pos_of_neZero N
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := RankinGamma1.rankin_convolution_continuation hk
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g)
  simp only [CuspForm.coe_restrict] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6, rankinPetersson_eq f g, fun hf => ⟨(by
    rw [rankinPetersson_eq]; exact (CuspForm.petersson_self_pos hf).1),
    by rw [rankinPetersson_eq]; exact (CuspForm.petersson_self_pos hf).2⟩⟩

end MetaMathlibExt
