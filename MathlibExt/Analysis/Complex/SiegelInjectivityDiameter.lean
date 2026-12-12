/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaDavidBound
public import MathlibExt.Analysis.Complex.SiegelFundamentalDomainBounds
public import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiReduced

/-!
# The injectivity diameter of a reduced period matrix

Let `Ω = X + iY` be a point of Siegel's fundamental domain `𝔉_g` (`Siegel.fundamentalDomain`),
with `X = Re Ω` and `Y = Im Ω`. For `m, n ∈ ℤ^g` let
`N(m, n) = ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n`, and let `ρ(Ω) = inf_{(m, n) ≠ (0, 0)} √N(m, n)` be
the infimum over the nonzero pairs. Then
`min(ρ(Ω), √(π/(3g))) = min(λ₁(Y⁻¹), √(π/(3g)))`, where `λ₁(Y⁻¹)` is the first minimum of `ℤ^g`
for the norm of `Y⁻¹` (`Siegel.min_iInf_sqrt_quadForm_eq_min_sqrt_succMin_inv`). This is
Autissier's Lemme 3.2 in coordinates: in his proof, `N(m, n)` is the value `ᵗγ̄ Y⁻¹ γ` at
`γ = m + Ω n` of the Riemann form of the principal polarization of `ℂ^g / (ℤ^g + Ω ℤ^g)`, and the
injectivity diameter is defined as the minimum of `√N(m, n)` over the nonzero pairs.

## Proof

For `n = 0`, `N(m, 0) = ᵗm Y⁻¹ m`, so `ρ(Ω) ≤ λ₁(Y⁻¹)` and `N(m, 0) ≥ λ₁(Y⁻¹)²` for `m ≠ 0`. For
`n ≠ 0` and `g ≥ 2`, `N(m, n) ≥ ᵗn Y n ≥ √3/2 ≥ π/(3g)`. Here `ᵗn Y n ≥ Y_{0,0}` because `Y` is
reduced in the sense of Minkowski (`Siegel.SiegelS3.isMinkowskiReduced`,
`Matrix.IsMinkowskiReduced.diag_le_succMin`), and `Y_{0,0} ≥ √3/2`
(`Siegel.sqrt_three_div_two_le_im_zero_zero`). In the remaining genus-one case `n ≠ 0`,
`N(m, n) = |m + n τ|² / Y ≥ 1 / Y`: `|τ| ≥ 1` (`Siegel.one_le_normSq_of_siegelS1`) and
`|Re τ| ≤ 1/2` give `|m + n τ| ≥ 1`, and `1 / Y ≥ λ₁(Y⁻¹)²`.
-/

open Complex Matrix
open scoped Real

namespace Siegel

variable {g : ℕ}

/- On `𝔉_g`, `ᵗn Y n ≥ √3/2` for every nonzero `n ∈ ℤ^g`: `Y` is reduced in the sense of
Minkowski, so `Y_{0,0}` is at most the first minimum, and `Y_{0,0} ≥ √3/2`. -/
private lemma sqrt_three_div_two_le_dotProduct_mulVec [NeZero g]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) {n : Fin g → ℤ} (hn : n ≠ 0) :
    √3 / 2 ≤ (Int.cast ∘ n : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ n) := by
  have hY : (τ.map im).PosDef := hτ.1.2
  have hdiag := (SiegelS3.isMinkowskiReduced hτ.2.2.2).diag_le_succMin hY 0
  simp only [Fin.val_zero, zero_tsub, pow_zero, one_mul, map_apply] at hdiag
  have hg : 0 < g := Nat.pos_of_neZero g
  have h0 : (⟨0, hg⟩ : Fin g) = 0 := Fin.ext (by simp)
  have hmin := hY.isGreedyMinima_greedyMinVec.le_of_ne_zero hg hn
  rw [h0] at hmin
  exact (sqrt_three_div_two_le_im_zero_zero hτ).trans (hdiag.trans hmin)

/- In genus one, `|m + n τ|² ≥ 1` for integers `m` and `n ≠ 0`, written with `x = Re τ` and
`y = Im τ` as `(m + x n)² + (n y)² ≥ 1`: `|τ|² ≥ 1` and `|x| ≤ 1/2` give
`|m + n τ|² ≥ m² - |m| |n| + n² ≥ 1`. -/
private lemma one_le_sq_add_sq_of_mem_fundamentalDomain_one {τ : Matrix (Fin 1) (Fin 1) ℂ}
    (hτ : τ ∈ fundamentalDomain 1) {m n : ℤ} (hn : n ≠ 0) :
    1 ≤ ((m : ℝ) + (τ 0 0).re * n) ^ 2 + ((n : ℝ) * (τ 0 0).im) ^ 2 := by
  have hnorm := one_le_normSq_of_siegelS1 hτ.1 hτ.2.1 0
  rw [Complex.normSq_apply] at hnorm
  have hx : |(τ 0 0).re| ≤ 1 / 2 := hτ.2.2.1 0 0
  have hcross : -(|(m : ℝ)| * |(n : ℝ)|) ≤ 2 * (m : ℝ) * n * (τ 0 0).re := by
    have h1 := neg_abs_le (2 * (m : ℝ) * n * (τ 0 0).re)
    have h2 : |2 * (m : ℝ) * n * (τ 0 0).re| = 2 * |(m : ℝ)| * |(n : ℝ)| * |(τ 0 0).re| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
    have h3 : 2 * |(m : ℝ)| * |(n : ℝ)| * |(τ 0 0).re| ≤ |(m : ℝ)| * |(n : ℝ)| := by
      nlinarith [mul_nonneg (abs_nonneg (m : ℝ)) (abs_nonneg (n : ℝ))]
    linarith
  have hint : (1 : ℝ) ≤ (m : ℝ) ^ 2 - |(m : ℝ)| * |(n : ℝ)| + (n : ℝ) ^ 2 := by
    have hZ : (1 : ℤ) ≤ m ^ 2 - |m| * |n| + n ^ 2 := by
      have hb : 1 ≤ |n| := Int.one_le_abs hn
      rcases eq_or_ne m 0 with rfl | hm
      · rw [abs_zero, zero_mul]
        nlinarith [sq_abs n]
      · have ha : 1 ≤ |m| := Int.one_le_abs hm
        nlinarith [sq_abs m, sq_abs n, sq_nonneg (|m| - |n|),
          mul_le_mul ha hb zero_le_one (abs_nonneg m)]
    have hR := (Int.cast_le (R := ℝ)).2 hZ
    push_cast at hR
    exact hR
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((τ 0 0).re ^ 2 + (τ 0 0).im ^ 2) :=
    le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [hnorm])
  have hexp : ((m : ℝ) + (τ 0 0).re * n) ^ 2 + ((n : ℝ) * (τ 0 0).im) ^ 2 =
      (m : ℝ) ^ 2 + 2 * (m : ℝ) * n * (τ 0 0).re +
        (n : ℝ) ^ 2 * ((τ 0 0).re ^ 2 + (τ 0 0).im ^ 2) := by
    ring
  rw [hexp]
  linarith

/-- **The injectivity diameter of a reduced period matrix.** Let `g ≥ 1` and let `Ω = X + iY` be
a point of Siegel's fundamental domain `𝔉_g` (`Siegel.fundamentalDomain`, conditions S. 1–S. 3),
with `X = Re Ω` and `Y = Im Ω` real, so that `Y` and `Y⁻¹` are positive definite. For
`m, n ∈ ℤ^g` put
`N(m, n) = ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n`
and let `ρ(Ω) = inf_{(m, n) ≠ (0, 0)} √N(m, n)` be the infimum over the nonzero pairs. With
`λ₁(Y⁻¹) = min_{m ∈ ℤ^g ∖ {0}} √(ᵗm Y⁻¹ m)` the first minimum of `ℤ^g` for the norm of
`Y⁻¹`, whose square is `Matrix.PosDef.succMin` at the index `0`,

$$\min\Bigl(\rho(\Omega), \sqrt{\frac{\pi}{3g}}\Bigr) = \min\Bigl(\lambda_1(Y^{-1}),
\sqrt{\frac{\pi}{3g}}\Bigr).$$

**Background.** In Autissier's proof, `T_A = ℂ^g` and `Γ_A = ℤ^g + Ω ℤ^g`, and `N(m, n)` is the
value `H(γ, γ) = ᵗγ̄ Y⁻¹ γ` at `γ = m + Ω n` of the Riemann form `H(z, z') = ᵗz̄ Y⁻¹ z'` of the
principal polarization. There the injectivity diameter `ρ(A; L)` is defined as the minimum of
`√H(γ, γ)` over the nonzero periods `γ`, the quantity that `ρ(Ω)` writes as an infimum.

**Proof sketch.** For `n = 0` and `m ≠ 0`, `N(m, 0) = ᵗm Y⁻¹ m ≥ λ₁(Y⁻¹)²`, and a minimal vector
`m` of `Y⁻¹` gives `ρ(Ω) ≤ λ₁(Y⁻¹)`. For `n ≠ 0` and `g ≥ 2`,
`N(m, n) ≥ ᵗn Y n ≥ √3/2 ≥ π/(3g)`. Here `ᵗn Y n ≥ Y_{0,0}` because `Y` is reduced in the sense of
Minkowski (`Siegel.SiegelS3.isMinkowskiReduced`, `Matrix.IsMinkowskiReduced.diag_le_succMin`),
and `Y_{0,0} ≥ √3/2` (`Siegel.sqrt_three_div_two_le_im_zero_zero`). In the remaining genus-one
case `n ≠ 0`, `N(m, n) = |m + n τ|² / Y ≥ 1 / Y ≥ λ₁(Y⁻¹)²`, as `|τ| ≥ 1`
(`Siegel.one_le_normSq_of_siegelS1`) and `|Re τ| ≤ 1/2`.

Source: P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, Lemme 3.2
and its proof, p. 6, with the bound `λ₁(Y)² ≥ √3/2` of p. 5 and the definition of the
injectivity diameter in §3.1, p. 4. -/
public theorem min_iInf_sqrt_quadForm_eq_min_sqrt_succMin_inv [NeZero g]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) (hYi : (τ.map im)⁻¹.PosDef) :
    min (⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0},
        √(((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) ⬝ᵥ
            (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.1.2)) +
          (Int.cast ∘ mn.1.2 : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.1.2)))
      √(π / (3 * g)) = min √(hYi.succMin 0) √(π / (3 * g)) := by
  -- `N(m, n)` as a function of the pair.
  set N : (Fin g → ℤ) × (Fin g → ℤ) → ℝ := fun mn ↦
    ((Int.cast ∘ mn.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.2)) ⬝ᵥ
        (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ mn.1 : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ mn.2)) +
      (Int.cast ∘ mn.2 : Fin g → ℝ) ⬝ᵥ (τ.map im) *ᵥ (Int.cast ∘ mn.2) with hN
  change min (⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0}, √(N mn.1)) _ = _
  have hg : 0 < g := Nat.pos_of_neZero g
  have h0 : (⟨0, hg⟩ : Fin g) = 0 := Fin.ext (by simp)
  have hcast0 : (Int.cast ∘ (0 : Fin g → ℤ) : Fin g → ℝ) = 0 := funext fun _ ↦ by simp
  have hN0 : ∀ m : Fin g → ℤ,
      N (m, 0) = (Int.cast ∘ m : Fin g → ℝ) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (Int.cast ∘ m) := fun m ↦ by
    simp only [hN, hcast0, mulVec_zero, add_zero, zero_dotProduct]
  have hmin : ∀ m : Fin g → ℤ, m ≠ 0 →
      hYi.succMin 0 ≤ (Int.cast ∘ m : Fin g → ℝ) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (Int.cast ∘ m) :=
    fun m hm ↦ by
      have h := hYi.isGreedyMinima_greedyMinVec.le_of_ne_zero hg hm
      rw [h0] at h
      exact h
  have hbdd : BddBelow (Set.range fun mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0} ↦
      √(N mn.1)) := ⟨0, by rintro _ ⟨mn, rfl⟩; exact Real.sqrt_nonneg _⟩
  have hv0 : hYi.greedyMinVec 0 ≠ 0 := by
    intro h
    have hpos := hYi.succMin_pos 0
    rw [Matrix.PosDef.succMin, h, hcast0] at hpos
    simp at hpos
  have hne : (hYi.greedyMinVec 0, (0 : Fin g → ℤ)) ≠ 0 := fun h ↦ hv0 (congrArg Prod.fst h)
  have : Nonempty {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0} := ⟨⟨_, hne⟩⟩
  -- `ρ(Ω) ≤ λ₁(Y⁻¹)`, at a minimal vector of `Y⁻¹` with `n = 0`.
  have hρ : (⨅ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0}, √(N mn.1)) ≤
      √(hYi.succMin 0) := by
    refine (ciInf_le hbdd ⟨_, hne⟩).trans_eq ?_
    rw [hN0]
    rfl
  -- Every value `√N(m, n)` is at least `min(λ₁(Y⁻¹), √(π/(3g)))`.
  have hlow : ∀ mn : {mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0},
      min √(hYi.succMin 0) √(π / (3 * g)) ≤ √(N mn.1) := by
    rintro ⟨⟨m, n⟩, hmn⟩
    by_cases hn : n = 0
    · subst hn
      have hm : m ≠ 0 := fun h ↦ hmn (by rw [h]; rfl)
      exact (min_le_left _ _).trans (Real.sqrt_le_sqrt (by rw [hN0]; exact hmin m hm))
    have hfirst : 0 ≤ ((Int.cast ∘ m : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ n)) ⬝ᵥ
        (τ.map im)⁻¹ *ᵥ ((Int.cast ∘ m : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ n)) := by
      have h := hYi.posSemidef.dotProduct_mulVec_nonneg
        ((Int.cast ∘ m : Fin g → ℝ) + (τ.map re) *ᵥ (Int.cast ∘ n))
      simpa only [star_trivial] using h
    rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne g)).eq_or_lt with hg1 | hg2
    · -- Genus one: `N(m, n) = |m + n τ|² / Y ≥ 1 / Y ≥ λ₁(Y⁻¹)²`.
      subst hg1
      refine (min_le_left _ _).trans (Real.sqrt_le_sqrt ?_)
      have hn0 : n 0 ≠ 0 := fun h ↦ hn (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
      have hinv : (τ.map im)⁻¹ 0 0 * (τ 0 0).im = 1 := by
        have h := congrFun (congrFun (nonsing_inv_mul (τ.map im)
          (isUnit_iff_ne_zero.2 hτ.1.2.det_pos.ne')) 0) 0
        simpa [Matrix.mul_apply] using h
      have hone : ((fun _ ↦ (1 : ℤ)) : Fin 1 → ℤ) ≠ 0 := fun h ↦ by
        simpa using congrFun h 0
      have hs := hmin _ hone
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Function.comp_apply, Int.cast_one,
        one_mul, mul_one] at hs
      have hY0 : 0 < (τ 0 0).im := by simpa using hτ.1.2.diag_pos (i := 0)
      have hb : 0 < (τ.map im)⁻¹ 0 0 := by
        rw [eq_inv_of_mul_eq_one_left hinv]
        exact inv_pos.2 hY0
      have h1 := one_le_sq_add_sq_of_mem_fundamentalDomain_one hτ (m := m 0) hn0
      have hexp : N (m, n) = (τ.map im)⁻¹ 0 0 *
          (((m 0 : ℝ) + (τ 0 0).re * n 0) ^ 2 + ((n 0 : ℝ) * (τ 0 0).im) ^ 2) := by
        simp only [hN, dotProduct, mulVec, Fin.sum_univ_one, Function.comp_apply, Pi.add_apply,
          map_apply]
        linear_combination (-((n 0 : ℝ) ^ 2 * (τ 0 0).im)) * hinv
      rw [hexp]
      nlinarith
    · -- Genus at least two: `N(m, n) ≥ ᵗn Y n ≥ √3/2 ≥ π/(3g)`.
      refine (min_le_right _ _).trans (Real.sqrt_le_sqrt ?_)
      have h3 := sqrt_three_div_two_le_dotProduct_mulVec hτ hn
      have hpi : π / (3 * g) ≤ √3 / 2 := by
        have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg2
        have hs3 : 1.7 ≤ √3 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_le_four, Real.pi_pos]
      simp only [hN]
      linarith
  exact le_antisymm (min_le_min_right _ hρ) (le_min (le_ciInf hlow) (min_le_right _ _))

end Siegel
