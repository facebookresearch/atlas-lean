/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinEpsteinIntegral
public import MathlibExt.NumberTheory.ModularForms.RankinUnfoldingIdentity

/-!
# Ogg's identity for Rankin's `L`-function

For cusp forms `f, g` of weight `k` on `Γ₀(N)`, the Rankin `L`-function
`ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}` times `(2π/√N)^{-2s} Γ(s) Γ(s + k - 1)` is, on `Re s > 1`, a
combination of the integrals of `f ḡ yᵏ Λ(Nz/d, s)` over a fundamental set of `Γ₀(N)`
(`MetaMathlibExt.rankin_identity_of_one_lt_re`). This file also defines the continuation
`rankinConvolutionCont` through that combination.
-/

@[expose] public section

open UpperHalfPlane Filter MeasureTheory
open scoped MatrixGroups Real Topology

namespace MetaMathlibExt

variable {N : ℕ} {k : ℤ}

-- The Petersson-type integral `P = ∫_D f ḡ yᵏ`.
noncomputable def rankinPetersson (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) : ℂ :=
  ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
    f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k

-- The entire part `I⁰_d(s) = ∫_D f ḡ yᵏ Λ₀(Nz/d, s)`.
noncomputable def rankinEpsteinIntegral (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (d : ℕ) (s : ℂ) : ℂ :=
  ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N), rankinEpsteinIntegrand f g d s z

lemma rankinPetersson_eq [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    rankinPetersson f g = CuspForm.petersson g f := by
  rw [CuspForm.petersson_eq_integral, rankinPetersson]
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

-- On the upper half-plane, `Λ(w, s) = Λ₀(w, s) - 1/s - 1/(1 - s)`.
lemma completedEpsteinZeta'_eq {w : ℂ} (hw : 0 < w.im) (s : ℂ) :
    completedEpsteinZeta' w s = binaryThetaΛ₀ w s - 1 / s - 1 / (1 - s) := by
  rw [completedEpsteinZeta'_of_pos hw, completedEpsteinZeta_eq, binaryThetaFEPair_Λ₀_eq]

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
  have : NeZero N := ⟨hN.ne'⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  have hI := (rankinEpsteinIntegral_properties hN f g hd).1 s
  have hP := integrableOn_rankinPetersson f g
  set D := gammaFundamentalSet (CongruenceSubgroup.Gamma0 N)
  set A : ℍ → ℂ := rankinEpsteinIntegrand f g d s with hA
  set Fp : ℍ → ℂ := fun z => f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k with hFp
  have hfun : (fun z : ℍ => f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
      completedEpsteinZeta' ((N : ℂ) * z / d) s) =
        fun z => (A z - (1 / s) * Fp z) - (1 / (1 - s)) * Fp z := by
    funext z
    rw [completedEpsteinZeta'_eq (im_natCast_mul_div_pos hN hd0 z)]
    simp only [hA, hFp, rankinEpsteinIntegrand]
    ring
  have h1 : IntegrableOn (fun z => A z - (1 / s) * Fp z) D := hI.sub (hP.const_mul _)
  have h2 : IntegrableOn (fun z => (1 / (1 - s)) * Fp z) D := hP.const_mul _
  have h3 : IntegrableOn (fun z => (1 / s) * Fp z) D := hP.const_mul _
  rw [hfun]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_sub hI h3, integral_const_mul, integral_const_mul]
  simp only [rankinEpsteinIntegral, rankinPetersson]
  ring

-- `(2π/√N)^{-2s} (4π)^s π^s N^{-s} = 1`.
lemma cpow_rankin_factor (hN : 0 < N) (s : ℂ) :
    ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * (4 * (π : ℂ)) ^ s * (π : ℂ) ^ s *
      (N : ℂ) ^ (-s) = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  have e1 : ∀ x : ℝ, 0 < x → ∀ z : ℂ, (x : ℂ) ^ z = Complex.exp (Real.log x * z) := by
    intro x hx z
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  rw [e1 _ (by positivity), show (4 * (π : ℂ)) = ((4 * π : ℝ) : ℂ) by push_cast; ring,
    e1 _ (by positivity), e1 _ hπ, show ((N : ℂ)) = ((N : ℝ) : ℂ) by norm_cast, e1 _ hN',
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  rw [Real.log_div (by positivity) hsq.ne', Real.log_mul (by norm_num) hπ.ne',
    Real.log_mul (by norm_num) hπ.ne', Real.log_sqrt hN'.le,
    show Real.log 4 = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
  push_cast
  ring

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
  have : NeZero N := ⟨hN.ne'⟩
  set D := gammaFundamentalSet (CongruenceSubgroup.Gamma0 N)
  obtain ⟨-, hint, -, hRS, -⟩ := rankin_unfolding_identity hk f g hs
  set T := ∑' n : ℕ, (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n) *
    (n : ℂ) ^ (-(s + k - 1))
  set Z := LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s)
  have hs0 : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hΓ := Complex.Gamma_ne_zero hs0
  -- the Eisenstein series through the Epstein zeta functions
  have hcont : ∀ z : ℍ, 2 * (π : ℂ).cpow (-s) * Complex.Gamma s * (Z * eisensteinSeriesGamma0 N z s)
      = (N : ℂ) ^ (-s) * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        completedEpsteinZeta' ((N : ℂ) * z / d) s := fun z => by
    rw [← two_mul_cpow_mul_Gamma_mul_eisensteinSeriesGamma0Cont hN z.im_pos hs0,
      eisensteinSeriesGamma0Cont_eq hN z.im_pos hs]
  have hJ := fun d (hd : d ∈ N.divisors) =>
    integral_mul_completedEpsteinZeta' hN f g (Nat.dvd_of_mem_divisors hd) s
  have key : 2 * (π : ℂ).cpow (-s) * Complex.Gamma s * (Z * ((4 * (π : ℂ)) ^ (-(s + k - 1)) *
      Complex.Gamma (s + k - 1) * T)) = (N : ℂ) ^ (-s) * ∑ d ∈ N.divisors,
        (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * (rankinEpsteinIntegral f g d s -
          rankinPetersson f g / s - rankinPetersson f g / (1 - s)) := by
    rw [← hRS, ← integral_const_mul, ← integral_const_mul]
    have hrw : ∀ z : ℍ, 2 * (π : ℂ).cpow (-s) * Complex.Gamma s * (Z * (f z * starRingEnd ℂ (g z) *
        ((z.im : ℝ) : ℂ) ^ k * eisensteinSeriesGamma0 N z s)) =
        (N : ℂ) ^ (-s) * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
          (f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
            completedEpsteinZeta' ((N : ℂ) * z / d) s) := fun z => by
      have h := hcont z
      rw [Finset.mul_sum] at h ⊢
      rw [show 2 * (π : ℂ).cpow (-s) * Complex.Gamma s * (Z * (f z * starRingEnd ℂ (g z) *
          ((z.im : ℝ) : ℂ) ^ k * eisensteinSeriesGamma0 N z s)) = (f z * starRingEnd ℂ (g z) *
          ((z.im : ℝ) : ℂ) ^ k) * (2 * (π : ℂ).cpow (-s) * Complex.Gamma s *
          (Z * eisensteinSeriesGamma0 N z s)) by ring, h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    simp_rw [hrw]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [integral_const_mul, (hJ d hd).2]
    · intro d hd
      exact ((hJ d hd).1).const_mul _
  -- solve for the `L`-function
  have hfac := cpow_rankin_factor hN s
  have h4π : (4 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have h4 : (4 * (π : ℂ)) ^ (-(s + k - 1)) * (4 * (π : ℂ)) ^ (s + k - 1) = 1 := by
    rw [← Complex.cpow_add _ _ h4π, neg_add_cancel, Complex.cpow_zero]
  have h4' : (4 * (π : ℂ)) ^ (s + k - 1) = (4 * (π : ℂ)) ^ s * (4 * (π : ℂ)) ^ (k - 1) := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ h4π]
    push_cast; ring_nf
  have hπs : (π : ℂ).cpow (-s) * (π : ℂ) ^ s = 1 := by
    change (π : ℂ) ^ (-s) * (π : ℂ) ^ s = 1
    rw [← Complex.cpow_add _ _ (by exact_mod_cast Real.pi_ne_zero), neg_add_cancel,
      Complex.cpow_zero]
  have hNs : (N : ℂ) ^ (-s) * (N : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hN.ne'), neg_add_cancel, Complex.cpow_zero]
  set S := ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
    (rankinEpsteinIntegral f g d s - rankinPetersson f g / s - rankinPetersson f g / (1 - s))
  set X := ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s))
  set A := (4 * (π : ℂ)) ^ (s + k - 1)
  set Am := (4 * (π : ℂ)) ^ (-(s + k - 1))
  set G := Complex.Gamma s * Complex.Gamma (s + k - 1)
  set πm := (π : ℂ).cpow (-s)
  set πs := (π : ℂ) ^ s
  set Nm := (N : ℂ) ^ (-s)
  set Fs := (4 * (π : ℂ)) ^ s
  set P4 := (4 * (π : ℂ)) ^ (k - 1)
  linear_combination (X * A * πs / 2) * key - X * G * Z * T * hπs -
    X * G * Z * T * πm * πs * h4 + (X * πs * Nm * S / 2) * h4' + (P4 * S / 2) * hfac

-- The continuation of Rankin's `L`-function.
noncomputable def rankinConvolutionCont (N : ℕ) {k : ℤ}
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) (s : ℂ) : ℂ :=
  (4 * (π : ℂ)) ^ (k - 1) / 2 * ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (2 * s) *
    (Complex.Gamma (s + k - 1))⁻¹ *
    ((Complex.Gamma s)⁻¹ * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        (rankinEpsteinIntegral f g d s + rankinPetersson f g / (s - 1)) -
      rankinPetersson f g * (Complex.Gamma (s + 1))⁻¹ *
        ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s))

-- The identity with the Epstein integrals, away from `0, -1, -2, …`.
lemma rankinConvolutionCont_identity (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma s * Complex.Gamma (s + k - 1) *
      rankinConvolutionCont N f g s =
      (4 * (π : ℂ)) ^ (k - 1) / 2 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (d : ℂ) ^ (-s) * (rankinEpsteinIntegral f g d s - rankinPetersson f g / s -
          rankinPetersson f g / (1 - s)) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hΓ := Complex.Gamma_ne_zero hs
  have hΓk : Complex.Gamma (s + k - 1) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun n h => hs (n + (k - 1).toNat) ?_
    have : ((k - 1).toNat : ℂ) = (k : ℂ) - 1 := by
      rw [show ((k : ℂ) - 1) = ((k - 1 : ℤ) : ℂ) by push_cast; ring]
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    push_cast; rw [this]; linear_combination h
  have hpos : (0 : ℝ) < 2 * π / Real.sqrt N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hX : ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) *
      ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (2 * s) = 1 := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hpos.ne'), neg_add_cancel, Complex.cpow_zero]
  have hG1 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have key : ∀ (X X' Gk G c A B : ℂ), X * X' = 1 → Gk ≠ 0 →
      X * G * Gk * (c * X' * Gk⁻¹ * (A - B)) = c * G * (A - B) := by
    intro X X' Gk G c A B h hG
    rw [show X * G * Gk * (c * X' * Gk⁻¹ * (A - B)) = (X * X') * (Gk * Gk⁻¹) * (c * G * (A - B))
      by ring, h, mul_inv_cancel₀ hG, one_mul, one_mul]
  rw [rankinConvolutionCont, key _ _ _ _ _ _ _ hX hΓk, hG1]
  have h1s : (1 - s) = -(s - 1) := by ring
  rw [h1s, div_neg]
  simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  field_simp
  ring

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
