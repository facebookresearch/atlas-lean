/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionIdentityGamma1

/-!
# Ogg's identity for Rankin's `L`-function

For cusp forms `f, g` of weight `k` on `Γ₀(N)`, the Rankin `L`-function
`ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}` times `(2π/√N)^{-2s} Γ(s) Γ(s + k - 1)` is, on `Re s > 1`, a
combination of the integrals of `f ḡ yᵏ Λ(Nz/d, s)` over a fundamental set of `Γ₀(N)`
(`MetaMathlibExt.rankin_identity_of_one_lt_re`). This file also defines the continuation
`rankinConvolutionCont` through that combination. The statements are the case `Γ₀(N)` of those of
`RankinConvolutionIdentityGamma1`, through `CuspForm.restrict` to `Γ₁(N)`.
-/

@[expose] public section

open UpperHalfPlane Filter MeasureTheory
open scoped MatrixGroups Real Topology

namespace MetaMathlibExt

variable {N : ℕ} {k : ℤ}

-- The Petersson-type integral `P = ∫_D f ḡ yᵏ`.
noncomputable def rankinPetersson (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) : ℂ :=
  RankinGamma1.rankinPetersson N k f g

-- The entire part `I⁰_d(s) = ∫_D f ḡ yᵏ Λ₀(Nz/d, s)`.
noncomputable def rankinEpsteinIntegral (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (d : ℕ) (s : ℂ) : ℂ :=
  RankinGamma1.rankinEpsteinIntegral N k f g d s

lemma rankinPetersson_eq [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    rankinPetersson f g = CuspForm.petersson g f := by
  rw [CuspForm.petersson_eq_integral, rankinPetersson, RankinGamma1.rankinPetersson]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [UpperHalfPlane.petersson]
  ring

lemma integrableOn_rankinPetersson [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    IntegrableOn (fun z : ℍ => f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k)
      (gammaFundamentalSet (CongruenceSubgroup.Gamma0 N)) := by
  refine ((CuspForm.petersson_eq_integral_gammaFundamentalSet g f).1).congr_fun_ae ?_
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [UpperHalfPlane.petersson]
  ring

-- The restrictions to `Γ₁(N)` of cusp forms on `Γ₀(N)` satisfy `RankinInvariant`.
lemma rankinInvariant_restrict (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    RankinGamma1.RankinInvariant N k f g := fun _ hγ z => rankinProduct_smul f g hγ z

lemma gamma1_le_gamma0 (N : ℕ) : (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
  Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)

-- `∫_D f ḡ yᵏ Λ(Nz/d, s) = I⁰_d(s) - P/s - P/(1 - s)`.
lemma integral_mul_completedEpsteinZeta' (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    {d : ℕ} (hd : d ∣ N) (s : ℂ) :
    IntegrableOn (fun z : ℍ => f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
        completedEpsteinZeta' ((N : ℂ) * z / d) s)
      (gammaFundamentalSet (CongruenceSubgroup.Gamma0 N)) ∧
    ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
        f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
          completedEpsteinZeta' ((N : ℂ) * z / d) s =
      rankinEpsteinIntegral f g d s - rankinPetersson f g / s - rankinPetersson f g / (1 - s) := by
  have h := RankinGamma1.integral_mul_completedEpsteinZeta' hN
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hd s
  simpa only [CuspForm.coe_restrict, rankinEpsteinIntegral, rankinPetersson] using h

/-- **Ogg's identity for Rankin's `L`-function.** Let `N ≥ 1`, let `f = ∑ aₙ qⁿ` and `g = ∑ bₙ qⁿ`
be cusp forms of weight `k ≥ 0` on `Γ₀(N)`, let `ζ_N(s) = ∑_{(n, N) = 1} n^{-s}` (the `L`-series of
the principal character modulo `N`), let `P = ∫_D f ḡ yᵏ dμ` over the fundamental set `D` of
`Γ₀(N)` (`rankinPetersson`), and let `I⁰_d(s) = ∫_D f ḡ yᵏ Λ₀(Nz/d, s) dμ`
(`rankinEpsteinIntegral`), with `Λ₀` the entire part of the completed Epstein zeta function. For
`Re s > 1`,
$$\left(\frac{2\pi}{\sqrt N}\right)^{-2s} \Gamma(s)\, \Gamma(s + k - 1)\, \zeta_N(2s)
  \sum_{n \ge 1} a_n \overline{b_n}\, n^{-(s + k - 1)} = \frac{(4\pi)^{k-1}}{2} \sum_{d \mid N}
  \mu(d)\, d^{-s} \left( I^0_d(s) - \frac{P}{s} - \frac{P}{1 - s} \right).$$
The bracket is `∫_D f ḡ yᵏ Λ(Nz/d, s) dμ` (`integral_mul_completedEpsteinZeta'`), since
`Λ = Λ₀ - 1/s - 1/(1 - s)`.

Rankin's unfolding identity (`rankin_unfolding_identity`) gives `∫_D f ḡ yᵏ E_N(z, s)` as
`(4π)^{-(s+k-1)} Γ(s + k - 1) ∑ aₙ b̄ₙ n^{-(s+k-1)}`; multiplying by `2π^{-s} Γ(s) ζ_N(2s)` and
substituting `2π^{-s} Γ(s) ζ_N(2s) E_N(z, s) = N^{-s} ∑_{d ∣ N} μ(d) d^{-s} Λ(Nz/d, s)`
(`two_mul_cpow_mul_Gamma_mul_eisensteinSeriesGamma0Cont`) gives the identity, with
`(2π/√N)^{-2s} (4π)^s π^s N^{-s} = 1` (`cpow_rankin_factor`).

Source: A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, p. 304,
formula (4′) (cited, not read); the proof here is worked out from the unfolding identity and the
Eisenstein continuation. -/
theorem rankin_identity_of_one_lt_re (hN : 0 < N) (hk : 0 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : 1 < s.re) :
    ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma s * Complex.Gamma (s + k - 1) *
      (LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
        ∑' n : ℕ, (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n) *
          (n : ℂ) ^ (-(s + k - 1))) =
      (4 * (π : ℂ)) ^ (k - 1) / 2 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (d : ℂ) ^ (-s) * (rankinEpsteinIntegral f g d s - rankinPetersson f g / s -
          rankinPetersson f g / (1 - s)) := by
  have h := RankinGamma1.rankin_identity_of_one_lt_re hN hk
    (CuspForm.restrict (gamma1_le_gamma0 N) f) (CuspForm.restrict (gamma1_le_gamma0 N) g)
    (by simpa only [CuspForm.coe_restrict] using rankinInvariant_restrict f g) hs
  simpa only [CuspForm.coe_restrict, rankinEpsteinIntegral, rankinPetersson] using h

-- The continuation of Rankin's `L`-function.
noncomputable def rankinConvolutionCont (N : ℕ) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) (s : ℂ) : ℂ :=
  RankinGamma1.rankinConvolutionCont N k f g s

-- The identity with the Epstein integrals, away from `0, -1, -2, …`.
lemma rankinConvolutionCont_identity (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma s * Complex.Gamma (s + k - 1) *
      rankinConvolutionCont N f g s =
      (4 * (π : ℂ)) ^ (k - 1) / 2 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (d : ℂ) ^ (-s) * (rankinEpsteinIntegral f g d s - rankinPetersson f g / s -
          rankinPetersson f g / (1 - s)) :=
  RankinGamma1.rankinConvolutionCont_identity hN hk f g hs

-- The `L`-series of `a_n conj(b_n)` at `s + k - 1` as a `tsum`.
lemma LSeries_eq_tsum_mul_cpow (a b : ℕ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    LSeries (fun n => a n * starRingEnd ℂ (b n)) w =
      ∑' n : ℕ, a n * starRingEnd ℂ (b n) * (n : ℂ) ^ (-w) := by
  rw [LSeries]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, Complex.zero_cpow (neg_ne_zero.2 hw)]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

lemma ne_neg_natCast_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
  have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma Gamma_add_ne_zero (hk : 1 ≤ k) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Complex.Gamma (s + k - 1) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun n h => hs (n + (k - 1).toNat) ?_
  have : ((k - 1).toNat : ℂ) = (k : ℂ) - 1 := by
    rw [show ((k : ℂ) - 1) = ((k - 1 : ℤ) : ℂ) by push_cast; ring]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  push_cast; rw [this]; linear_combination h

end MetaMathlibExt
