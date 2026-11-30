/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionIdentity

/-!
# Rankin's theorem on the convolution of two cusp forms, on `Γ₁(N)`

For cusp forms `f, g` of weight `k ≥ 1` on `Γ₁(N)` with `f ḡ yᵏ` invariant under `Γ₀(N)` (cusp forms
on `Γ₀(N)`, or of type `(k, ε)` for one Dirichlet character `ε`), the Rankin `L`-function
`ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}` continues to `ℂ` with at most a simple pole at `s = 1`
(`MetaMathlibExt.RankinGamma1.rankin_convolution_continuation`).
-/

@[expose] public section

open UpperHalfPlane Filter MeasureTheory
open scoped MatrixGroups Real Topology

namespace MetaMathlibExt

variable {N : ℕ} {k : ℤ}

lemma differentiable_natCast_cpow_neg (d : ℕ) (hd : 0 < d) :
    Differentiable ℂ fun s : ℂ => (d : ℂ) ^ (-s) := fun s =>
  (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hd.ne'))

-- The factor `(4π)^{k-1}/2 · (2π/√N)^{2s} / Γ(s + k - 1)`.
lemma differentiable_rankin_factor (hN : 0 < N) :
    Differentiable ℂ fun s : ℂ => (4 * (π : ℂ)) ^ (k - 1) / 2 *
      ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (2 * s) * (Complex.Gamma (s + k - 1))⁻¹ := by
  have hpos : (0 : ℝ) < 2 * π / Real.sqrt N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  refine ((differentiable_const _).mul fun s => ?_).mul fun s => ?_
  · exact (differentiableAt_id.const_mul 2).const_cpow (Or.inl (by exact_mod_cast hpos.ne'))
  · exact (Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id.add_const _).sub_const _)) s

namespace RankinGamma1

-- On `Re s > 1` the continuation is Rankin's `L`-function.
lemma rankinConvolutionCont_eq (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : RankinInvariant N k f g) {s : ℂ} (hs : 1 < s.re) :
    rankinConvolutionCont N k f g s = LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
      LSeries (fun n => (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n))
        (s + k - 1) := by
  have hs' := ne_neg_natCast_of_one_lt_re hs
  have hw : s + k - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 := rankinConvolutionCont_identity hN hk f g hs'
  rw [← rankin_identity_of_one_lt_re hN (by omega) f g hinv hs] at h1
  rw [LSeries_eq_tsum_mul_cpow _ _ hw]
  have hpos : (0 : ℝ) < 2 * π / Real.sqrt N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hX : ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).2
      (by exact_mod_cast hpos.ne')
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hX (Complex.Gamma_ne_zero hs'))
    (Gamma_add_ne_zero hk hs')) h1

-- The pieces of the continuation are differentiable.
lemma differentiable_rankinEpsteinIntegral (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : RankinInvariant N k f g) {d : ℕ} (hd : d ∣ N) :
    Differentiable ℂ (rankinEpsteinIntegral N k f g d) :=
  (rankinEpsteinIntegral_properties_of_gamma1 hN f g
    (norm_petersson_smul_of_rankinInvariant hinv) hd).2.1

lemma analyticAt_rankinConvolutionCont (hN : 0 < N)
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : RankinInvariant N k f g) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (rankinConvolutionCont N k f g) s := by
  refine DifferentiableOn.analyticAt (s := {1}ᶜ) (fun w hw => ?_)
    (isOpen_compl_singleton.mem_nhds hs)
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold rankinConvolutionCont
  refine (differentiable_rankin_factor hN w).mul (DifferentiableAt.sub ?_ ?_)
  · refine (Complex.differentiable_one_div_Gamma w).mul (DifferentiableAt.fun_sum fun d hd => ?_)
    have hd0 := Nat.pos_of_mem_divisors hd
    refine (((differentiable_const _).mul (differentiable_natCast_cpow_neg d hd0)) w).mul ?_
    have hP : DifferentiableAt ℂ (fun s : ℂ => rankinPetersson N k f g / (s - 1)) w :=
      (differentiableAt_const (rankinPetersson N k f g)).div
        (differentiableAt_id.sub_const (1 : ℂ) : DifferentiableAt ℂ (fun s : ℂ => s - 1) w) hw1
    exact (differentiable_rankinEpsteinIntegral hN f g hinv (Nat.dvd_of_mem_divisors hd) w).add hP
  · refine ((differentiableAt_const _).mul ((Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const 1)) w)).mul (DifferentiableAt.fun_sum fun d hd => ?_)
    exact ((differentiable_const _).mul
      (differentiable_natCast_cpow_neg d (Nat.pos_of_mem_divisors hd))) w

-- The residue of the continuation at `s = 1`.
lemma tendsto_sub_one_mul_rankinConvolutionCont (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : RankinInvariant N k f g) :
    Tendsto (fun s => (s - 1) * rankinConvolutionCont N k f g s) (𝓝[≠] 1)
      (𝓝 (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient / (N ^ 2 * ((k - 1).toNat).factorial) :
        ℝ) : ℂ) * rankinPetersson N k f g)) := by
  set P := rankinPetersson N k f g
  set c : ℂ → ℂ := fun s => (4 * (π : ℂ)) ^ (k - 1) / 2 *
    ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (2 * s) * (Complex.Gamma (s + k - 1))⁻¹ with hc
  set E : ℂ → ℂ := fun s => c s * ((Complex.Gamma s)⁻¹ * ∑ d ∈ N.divisors,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        ((s - 1) * rankinEpsteinIntegral N k f g d s + P) -
      (s - 1) * P * (Complex.Gamma (s + 1))⁻¹ *
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) with hE
  have hEc : Continuous E := by
    refine ((differentiable_rankin_factor hN).continuous).mul (Continuous.sub ?_ ?_)
    · refine Complex.differentiable_one_div_Gamma.continuous.mul
        (continuous_finsetSum _ fun d hd => ?_)
      have hd0 := Nat.pos_of_mem_divisors hd
      exact (continuous_const.mul (differentiable_natCast_cpow_neg d hd0).continuous).mul
        (((continuous_id.sub continuous_const).mul (differentiable_rankinEpsteinIntegral hN f g hinv
          (Nat.dvd_of_mem_divisors hd)).continuous).add continuous_const)
    · exact (((continuous_id.sub continuous_const).mul continuous_const).mul
        (Complex.differentiable_one_div_Gamma.continuous.comp
          (continuous_id.add continuous_const))).mul (continuous_finsetSum _ fun d hd =>
          continuous_const.mul (differentiable_natCast_cpow_neg d
            (Nat.pos_of_mem_divisors hd)).continuous)
  have heq : ∀ s, s ≠ 1 → (s - 1) * rankinConvolutionCont N k f g s = E s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
    have hA : ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        ((s - 1) * rankinEpsteinIntegral N k f g d s + P) = (s - 1) * ∑ d ∈ N.divisors,
          (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * (rankinEpsteinIntegral N k f g d s +
            P / (s - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      field_simp
    simp only [rankinConvolutionCont, hE, hc]
    rw [hA]
    ring
  have hlim : Tendsto E (𝓝[≠] 1) (𝓝 (E 1)) := hEc.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have hE1 : E 1 = (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient /
      (N ^ 2 * ((k - 1).toNat).factorial) : ℝ) : ℂ) * P) := by
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hG : Complex.Gamma (1 + k - 1) = ((k - 1).toNat).factorial := by
      rw [← Complex.Gamma_nat_eq_factorial]
      congr 1
      have : ((k - 1).toNat : ℂ) = (k : ℂ) - 1 := by
        rw [show ((k : ℂ) - 1) = ((k - 1 : ℤ) : ℂ) by push_cast; ring]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [this]; ring
    have hpow : ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (2 * (1 : ℂ)) = ((4 * π ^ 2 / N : ℝ) : ℂ) := by
      rw [mul_one, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hN']
      congr 1; ring
    have hsum : ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 : ℂ)) =
        N.totient / N := by
      rw [← sum_moebius_div hN]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.cpow_neg_one]
    have hfact : (((k - 1).toNat).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp only [hE, hc, sub_self, zero_mul, zero_add, Complex.Gamma_one, inv_one, one_mul,
      zero_mul, sub_zero]
    rw [hG, hpow, ← Finset.sum_mul, hsum]
    push_cast
    field_simp
    ring
  rw [← hE1]
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => (heq s hs).symm)

-- The continuation extends to an entire function exactly when `P = 0`.
lemma rankinConvolutionCont_entire_iff (hN : 0 < N) (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : RankinInvariant N k f g) :
    (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ 1 → G s = rankinConvolutionCont N k f g s) ↔
      rankinPetersson N k f g = 0 := by
  constructor
  · rintro ⟨G, hG, hGL⟩
    have h1 := tendsto_sub_one_mul_rankinConvolutionCont hN hk f g hinv
    have h2 : Tendsto (fun s => (s - 1) * rankinConvolutionCont N k f g s) (𝓝[≠] 1) (𝓝 0) := by
      have : Tendsto (fun s => (s - 1) * G s) (𝓝[≠] 1) (𝓝 ((1 - 1) * G 1)) :=
        (((continuous_id.sub continuous_const).mul hG.continuous).tendsto 1).mono_left
          nhdsWithin_le_nhds
      rw [sub_self, zero_mul] at this
      exact this.congr' (eventually_nhdsWithin_of_forall fun s hs => by rw [hGL s hs])
    have h := tendsto_nhds_unique h1 h2
    have hc : ((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient /
        (N ^ 2 * ((k - 1).toNat).factorial) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < N.totient := Nat.totient_pos.2 hN
      have : (0 : ℝ) < 2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient /
          (N ^ 2 * ((k - 1).toNat).factorial) := by
        have := Real.pi_pos
        positivity
      exact_mod_cast this.ne'
    exact (mul_eq_zero.1 h).resolve_left hc
  · intro hP
    refine ⟨rankinConvolutionCont N k f g, ?_, fun _ _ => rfl⟩
    have hfun : rankinConvolutionCont N k f g = fun s => (4 * (π : ℂ)) ^ (k - 1) / 2 *
        ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (2 * s) * (Complex.Gamma (s + k - 1))⁻¹ *
        ((Complex.Gamma s)⁻¹ * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (d : ℂ) ^ (-s) * rankinEpsteinIntegral N k f g d s) := by
      funext s
      simp only [rankinConvolutionCont, hP, zero_div, add_zero, zero_mul, sub_zero]
    rw [hfun]
    refine (differentiable_rankin_factor hN).mul (Complex.differentiable_one_div_Gamma.mul ?_)
    refine Differentiable.fun_sum fun d hd => ?_
    exact ((differentiable_const _).mul (differentiable_natCast_cpow_neg d
      (Nat.pos_of_mem_divisors hd))).mul
      (differentiable_rankinEpsteinIntegral hN f g hinv (Nat.dvd_of_mem_divisors hd))

/-- **Rankin's theorem on the convolution of two cusp forms, on `Γ₁(N)`.** Let `N ≥ 1`, `k ≥ 1`,
let `f = ∑ aₙ qⁿ` and `g = ∑ bₙ qⁿ` be cusp forms of weight `k` on `Γ₁(N)` with `f ḡ yᵏ`
invariant under `Γ₀(N)` (`RankinInvariant`: cusp forms on `Γ₀(N)`, or of type `(k, ε)` for one
Dirichlet character `ε`), let
`ζ_N(s) = ∑_{(n, N) = 1} n^{-s}`, and let `⟨f, g⟩ = ∫_D f(z) \overline{g(z)} yᵏ dμ` over the
fundamental set `D` of `Γ₀(N)` (`rankinPetersson`). Then
`L_{f,g}(s) = ζ_N(2s) ∑ aₙ b̄ₙ n^{-(s+k-1)}`, for `Re s > 1`, is the restriction of the function
`L = rankinConvolutionCont N k f g`, which is analytic on `ℂ` except at `s = 1`, where
$$\lim_{s \to 1} (s - 1) L(s) = \frac{2\pi^2 (4\pi)^{k-1} \varphi(N)}{N^2 (k-1)!}\,
  \langle f, g \rangle;$$
so `L` extends to an entire function exactly when `⟨f, g⟩ = 0`. More precisely, away from the
poles `0, -1, -2, …` of `Γ`,
$$\left(\frac{2\pi}{\sqrt N}\right)^{-2s} \Gamma(s)\, \Gamma(s + k - 1)\, L(s) =
  \frac{(4\pi)^{k-1}}{2} \sum_{d \mid N} \mu(d)\, d^{-s} \int_D f(z)\, \overline{g(z)}\, y^k\,
  \Lambda(Nz/d, s)\, d\mu(z),$$
with `Λ(w, s)` the completed Epstein zeta function (`completedEpsteinZeta'`), and each integral is
`I⁰_d(s) - ⟨f, g⟩/s - ⟨f, g⟩/(1 - s)` with `I⁰_d` entire, so its only possible poles are simple, at
`s = 1` and `s = 0`, with residues `⟨f, g⟩` and `-⟨f, g⟩`.

`L(s) = c(s) [Γ(s)⁻¹ ∑ μ(d) d^{-s} (I⁰_d(s) + ⟨f, g⟩/(s - 1)) - ⟨f, g⟩ Γ(s + 1)⁻¹ ∑ μ(d) d^{-s}]`
with `c(s) = ((4π)^{k-1}/2) (2π/√N)^{2s} / Γ(s + k - 1)`. Ogg's identity on `Re s > 1`
(`rankin_identity_of_one_lt_re`) identifies it with `L_{f,g}`; the integrals `I⁰_d` are entire
(`rankinEpsteinIntegral_properties`), `1/Γ` is entire, and `∑_{d ∣ N} μ(d)/d = φ(N)/N`
(`sum_moebius_div`) gives the residue. The page states the theorem for even `k ≥ 2` and trivial
character, and remarks that it extends to a common character; it holds for every `k ≥ 1`.

Source: A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, p. 304,
Theorem 3 (Rankin), and W.-C. W. Li, *Newforms and functional equations*, Math. Ann. 212 (1975),
§4, pp. 312–313 (both cited, not read); the proof here is worked out from the identity. -/
theorem rankin_convolution_continuation [NeZero N] (hk : 1 ≤ k)
    (f g : CuspForm (CongruenceSubgroup.Gamma1 N) k)
    (hinv : RankinInvariant N k f g) :
    (∀ s : ℂ, 1 < s.re → rankinConvolutionCont N k f g s =
      LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) *
        LSeries (fun n => (qExpansion 1 f).coeff n * starRingEnd ℂ ((qExpansion 1 g).coeff n))
          (s + k - 1)) ∧
    (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (rankinConvolutionCont N k f g) s) ∧
    Tendsto (fun s => (s - 1) * rankinConvolutionCont N k f g s) (𝓝[≠] 1)
      (𝓝 (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient / (N ^ 2 * ((k - 1).toNat).factorial) :
        ℝ) : ℂ) * rankinPetersson N k f g)) ∧
    ((∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s, s ≠ 1 → G s = rankinConvolutionCont N k f g s) ↔
      rankinPetersson N k f g = 0) ∧
    (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
      ((2 * π / Real.sqrt N : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma s * Complex.Gamma (s + k - 1) *
        rankinConvolutionCont N k f g s =
        (4 * (π : ℂ)) ^ (k - 1) / 2 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (d : ℂ) ^ (-s) * ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
            f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
              completedEpsteinZeta' ((N : ℂ) * z / d) s) ∧
    (∀ d ∈ N.divisors, Differentiable ℂ (rankinEpsteinIntegral N k f g d) ∧ ∀ s : ℂ,
      ∫ z in gammaFundamentalSet (CongruenceSubgroup.Gamma0 N),
        f z * starRingEnd ℂ (g z) * ((z.im : ℝ) : ℂ) ^ k *
          completedEpsteinZeta' ((N : ℂ) * z / d) s =
        rankinEpsteinIntegral N k f g d s - rankinPetersson N k f g / s -
          rankinPetersson N k f g / (1 - s)) := by
  have hN : 0 < N := Nat.pos_of_neZero N
  refine ⟨fun s hs => rankinConvolutionCont_eq hN hk f g hinv hs,
    fun s hs => analyticAt_rankinConvolutionCont hN f g hinv hs,
    tendsto_sub_one_mul_rankinConvolutionCont hN hk f g hinv,
    rankinConvolutionCont_entire_iff hN hk f g hinv, fun s hs => ?_, fun d hd => ?_⟩
  · rw [rankinConvolutionCont_identity hN hk f g hs]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [(integral_mul_completedEpsteinZeta' hN f g hinv (Nat.dvd_of_mem_divisors hd) s).2]
  · exact ⟨differentiable_rankinEpsteinIntegral hN f g hinv (Nat.dvd_of_mem_divisors hd),
      fun s => (integral_mul_completedEpsteinZeta' hN f g hinv (Nat.dvd_of_mem_divisors hd) s).2⟩

end RankinGamma1

end MetaMathlibExt
