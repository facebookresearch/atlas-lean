/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaUpperBound
public import MathlibExt.Analysis.Complex.SiegelFundamentalDomainBounds
public import MathlibExt.LinearAlgebra.Matrix.PosDef.ReducedDiagonalComparison

/-!
# David's upper bound for the Riemann theta function on Siegel's fundamental domain

For `τ` in Siegel's fundamental domain `𝔉_g`, write `Y = Im τ`. Condition S. 3 of `𝔉_g` says that
`Y` is reduced in the sense of Minkowski, and `Y` is positive definite, so the comparison of a
reduced form with its diagonal, `Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le`, which
follows from Minkowski's fundamental inequality `Y₀₀ ⋯ Y_{g-1,g-1} ≤ μ_g det Y`, with
`μ_g = g^g (9/4)^((g-1)(g-2)/2)` (`Matrix.minkowskiReducedConst`), gives, for every `v ∈ ℝ^g`,
`ᵗv Y v ≥ c₀ ∑ᵢ Yᵢᵢ vᵢ²` with `c₀ = (g μ_g)⁻¹` (`Siegel.davidC₀`). This is Lemme 6.1 of S. David,
*Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991),
121–160, §6, p. 157, with an explicit constant depending only on `g`: `c₀ = (g μ_g)⁻¹` is an
admissible value of the constant `c₀` of David's Lemma 6.1, from Minkowski's fundamental
inequality. David's proof refers to J.-I. Igusa, *Theta functions*, Springer, 1972, Chapter V,
§4 (as cited by David), and his remark after the lemma takes `c₀ = (1/2)^{g³/2+4}`, which is at
most the constant here for `g ≥ 1`.

With the lower bound `Yᵢᵢ ≥ √3/2` on `𝔉_g`, the bound
`‖θ‖²(τ, z) ≤ (2 / (1 - exp(-π c κ)))^{2g} (det Y)^{1/2}` under the hypotheses
`ᵗv Y v ≥ c ∑ᵢ Yᵢᵢ vᵢ²` and `Yᵢᵢ ≥ κ` (`Siegel.thetaNorm_sq_le_of_diag`) becomes unconditional on
`𝔉_g`, with `c = c₀` and `κ = √3/2`. This is the argument of David's Lemma 3.4 and its proof,
p. 128, for `|θ_{(m₁, m₂)}(τ, 0)|`. It gives the bound `‖θ‖²(τ, z) ≤ c(g) (det Y)^{1/2}` on `𝔉_g`
of F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
read in arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19, here with the constant
`c(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}`, the constant of this proof (David's argument with
`c₀ = (g μ_g)⁻¹` and the bound `2/(1 - e^{-πcκ})` for each Gaussian sum); Pazuki states another
constant.

## Main definitions

* `Siegel.davidC₀ g`: `c₀ = (g μ_g)⁻¹`, an admissible value of the constant `c₀` of David's
  Lemma 6.1, from Minkowski's fundamental inequality.
* `Siegel.davidThetaConst g`: the constant `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` of the
  theta bound below.

## Main results

* `Siegel.SiegelS3.isMinkowskiReduced`: under condition S. 3, `Im τ` is reduced in the sense of
  Minkowski.
* `Siegel.inv_mul_sum_le_of_mem_fundamentalDomain`: David's Lemma 6.1,
  `(g μ_g)⁻¹ ∑ᵢ Yᵢᵢ vᵢ² ≤ ᵗv Y v` on `𝔉_g`.
* `Siegel.one_half_rpow_le_davidC₀`: `(1/2)^{g³/2+4} ≤ c₀` for `g ≥ 1`.
* `Siegel.thetaNorm_sq_le_pow_mul_det_rpow`: `‖θ‖²(τ, z) ≤ c_D(g) (det Y)^{1/2}` on `𝔉_g`.
* `Siegel.thetaCharNorm_sq_le_pow_mul_det_rpow`: the same bound for `‖θ_{(m₁, m₂)}‖²(τ, 0)`, the
  form of David's Lemma 3.4.
* `Siegel.exists_thetaNorm_sq_le_mul_det_rpow`: some `C > 0` depending only on `g` has
  `‖θ‖²(τ, z) ≤ C (det Y)^{1/2}` for all `τ ∈ 𝔉_g` and `z ∈ ℂ^g`.
-/

@[expose] public section

open Complex Matrix
open scoped Real

namespace Siegel

variable {g : ℕ}

/-- **Condition S. 3 says that $\operatorname{Im} \tau$ is reduced in the sense of Minkowski**: the
first clause of `Siegel.SiegelS3` is `Matrix.IsMinkowskiReduced` for $\operatorname{Im} \tau$,
written as a double sum.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 (the conditions (S. 3) on $\operatorname{Im} \tau$). -/
theorem SiegelS3.isMinkowskiReduced {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelS3 τ) :
    (τ.map im).IsMinkowskiReduced :=
  isMinkowskiReduced_iff.mpr fun k ξ hξ ↦ by simpa using h.1 k ξ hξ

/-- `μ_g > 0` for `g ≥ 1`. -/
private theorem minkowskiReducedConst_pos (hg : 0 < g) : 0 < minkowskiReducedConst g := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  exact mul_pos (pow_pos hg' g) (pow_pos (by norm_num) _)

/-- `c₀ = (g μ_g)⁻¹`, an admissible value of the constant `c₀` of David's Lemma 6.1, from
Minkowski's fundamental inequality, with `μ_g = g^g (9/4)^((g-1)(g-2)/2)` the constant of that
inequality (`Matrix.minkowskiReducedConst`); it is `0` for `g = 0`. -/
noncomputable def davidC₀ (g : ℕ) : ℝ :=
  ((g : ℝ) * minkowskiReducedConst g)⁻¹

/-- `c₀ > 0` for `g ≥ 1`. -/
theorem davidC₀_pos (hg : 0 < g) : 0 < davidC₀ g :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hg) (minkowskiReducedConst_pos hg))

/-- **David's Lemma 6.1: comparison with the diagonal on Siegel's fundamental domain**: for every
`τ ∈ 𝔉_g`, with `Y = Im τ`, and every `v ∈ ℝ^g`,
`(g μ_g)⁻¹ ∑ᵢ Yᵢᵢ vᵢ² ≤ ᵗv Y v`, with `μ_g = g^g (9/4)^((g-1)(g-2)/2)`
(`Matrix.minkowskiReducedConst`). Condition S. 3 makes `Y` reduced in the sense of Minkowski
(`Siegel.SiegelS3.isMinkowskiReduced`), and `Y` is positive definite, so this is
`Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le` for `Y`, the comparison of a reduced form
with its diagonal from Minkowski's fundamental inequality `Y₀₀ ⋯ Y_{g-1,g-1} ≤ μ_g det Y`. For
`g = 0` both sides are `0`.

The constant is that of `Matrix.IsMinkowskiReduced.inv_mul_sum_diag_mul_sq_le`.

Source: S. David, *Fonctions thêta et points de torsion des
variétés abéliennes*, Compositio Math. 78 (1991), 121–160, §6, Lemme 6.1, p. 157 (a constant
`c₀ > 0` depending only on `g` with `ᵗn Y n ≥ c₀ ∑ᵢ nᵢ² yᵢ` for `τ ∈ 𝔉_g` and `n ∈ ℝ^g`); David's
proof refers to J.-I. Igusa, *Theta functions*, Springer, 1972, Chapter V, §4, as cited by David. -/
theorem inv_mul_sum_le_of_mem_fundamentalDomain {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) (v : Fin g → ℝ) :
    ((g : ℝ) * minkowskiReducedConst g)⁻¹ * ∑ i, (τ i i).im * v i ^ 2 ≤
      v ⬝ᵥ (τ.map im) *ᵥ v := by
  obtain ⟨hτ', -, -, h3⟩ := hτ
  have h := h3.isMinkowskiReduced.inv_mul_sum_diag_mul_sq_le hτ'.2 v
  simp only [map_apply] at h
  exact h

/-- **David's numerical constant is admissible**: for `g ≥ 1`, `(1/2)^{g³/2+4} ≤ c₀`, so the
constant `c₀ = (1/2)^{g³/2+4}` of David's remark after Lemma 6.1 is at most `Siegel.davidC₀ g`.
Indeed `g μ_g = g^{g+1} (9/4)^((g-1)(g-2)/2) ≤ 2^{g(g+1)} 4^((g-1)(g-2)/2) ≤ 2^{2g²-g+1}`, and
`2g² - g + 1 ≤ g³/2 + 4`.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, the remark after Lemme 6.1, p. 157 (`c₀ = (1/2)^{g³/2+4}`). -/
theorem one_half_rpow_le_davidC₀ (hg : 0 < g) :
    (1 / 2 : ℝ) ^ ((g : ℝ) ^ 3 / 2 + 4) ≤ davidC₀ g := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  set m := (k + 1 - 1) * (k + 1 - 2) / 2 with hm
  have hm2 : 2 * m ≤ k * k := by
    have h1 : m * 2 ≤ (k + 1 - 1) * (k + 1 - 2) := Nat.div_mul_le_self _ 2
    have h2 : (k + 1 - 1) * (k + 1 - 2) ≤ k * k := by
      rw [Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left k (by omega)
    omega
  set N := (k + 1) * (k + 2) + k * k with hN
  have hg2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hbound : ((k + 1 : ℕ) : ℝ) * minkowskiReducedConst (k + 1) ≤ 2 ^ N := by
    rw [minkowskiReducedConst, ← hm]
    calc ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (k + 1) * (9 / 4 : ℝ) ^ m)
        = ((k + 1 : ℕ) : ℝ) ^ (k + 2) * (9 / 4 : ℝ) ^ m := by ring
      _ ≤ ((2 : ℝ) ^ (k + 1)) ^ (k + 2) * (4 : ℝ) ^ m := by
        gcongr
        norm_num
      _ = 2 ^ ((k + 1) * (k + 2) + 2 * m) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNle : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 / 2 + 4 := by
    rw [hN]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg ((k : ℝ) - 2)),
      sq_nonneg ((k : ℝ) - 7 / 6)]
  have hpos : 0 < ((k + 1 : ℕ) : ℝ) * minkowskiReducedConst (k + 1) :=
    mul_pos (by positivity) (minkowskiReducedConst_pos k.succ_pos)
  calc (1 / 2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) ^ 3 / 2 + 4)
      = ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) ^ 3 / 2 + 4))⁻¹ := by
        rw [one_div, Real.inv_rpow (by norm_num)]
    _ ≤ ((2 : ℝ) ^ (N : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hNle)
    _ = ((2 : ℝ) ^ N)⁻¹ := by rw [Real.rpow_natCast]
    _ ≤ davidC₀ (k + 1) := inv_anti₀ hpos hbound

/-- The constant `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}`, with `c₀ = (g μ_g)⁻¹`
(`Siegel.davidC₀`), of the unconditional bound `Siegel.thetaNorm_sq_le_pow_mul_det_rpow`: the
constant of its proof (David's argument with `c₀ = (g μ_g)⁻¹` and the bound `2/(1 - e^{-πcκ})` for
each Gaussian sum). It is `1` for `g = 0`. -/
noncomputable def davidThetaConst (g : ℕ) : ℝ :=
  (2 / (1 - Real.exp (-π * (davidC₀ g * (√3 / 2))))) ^ (2 * g)

/-- `c_D(g) > 0`. -/
theorem davidThetaConst_pos (g : ℕ) : 0 < davidThetaConst g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [davidThetaConst]
  · have hc := davidC₀_pos hg
    have hκ : (0 : ℝ) < √3 / 2 := by positivity
    have hlt : Real.exp (-π * (davidC₀ g * (√3 / 2))) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos hc hκ])
    have h1 : 0 < 1 - Real.exp (-π * (davidC₀ g * (√3 / 2))) := by linarith
    unfold davidThetaConst
    positivity

/-- **David's upper bound for the theta function on Siegel's fundamental domain**: for every
`τ ∈ 𝔉_g`, with `Y = Im τ`, and every `z ∈ ℂ^g`,
`‖θ‖²(τ, z) ≤ c_D(g) (det Y)^{1/2}`, with `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}`
(`Siegel.davidThetaConst`) and `c₀ = (g μ_g)⁻¹` (`Siegel.davidC₀`). This is
`Siegel.thetaNorm_sq_le_of_diag` with `c = c₀`, admissible by David's Lemma 6.1
(`Siegel.inv_mul_sum_le_of_mem_fundamentalDomain`), and `κ = √3/2`
(`Siegel.sqrt_three_div_two_le_im_of_mem_fundamentalDomain`). For `g = 0` the constant is `1`.

Pazuki states this bound with the constant `c(g) = (2 + (2/3^{1/4}) 2^{g³/4})^g`, citing
Graftieaux; the constant here is the constant of this proof (David's argument with
`c₀ = (g μ_g)⁻¹` and the bound `2/(1 - e^{-πcκ})` for each Gaussian sum), not Pazuki's.

Sources: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, Lemma 3.4 and its proof, p. 128, and §6, Lemme 6.1, p. 157; F. Pazuki,
*Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in
arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19. -/
theorem thetaNorm_sq_le_pow_mul_det_rpow {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) (z : Fin g → ℂ) :
    thetaNorm τ z ^ 2 ≤ davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) := by
  unfold davidThetaConst
  have hκ : (0 : ℝ) < √3 / 2 := by positivity
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simpa using thetaNorm_sq_le_of_diag hτ.1 one_pos hκ (fun i ↦ i.elim0)
      (fun v ↦ by simp [dotProduct]) z
  · exact thetaNorm_sq_le_of_diag hτ.1 (davidC₀_pos hg) hκ
      (sqrt_three_div_two_le_im_of_mem_fundamentalDomain hτ)
      (inv_mul_sum_le_of_mem_fundamentalDomain hτ) z

/-- **David's bound for theta constants with characteristic on Siegel's fundamental domain**: for
every `τ ∈ 𝔉_g`, with `Y = Im τ`, and all `m₁, m₂ ∈ ℝ^g`,
`‖θ_{(m₁, m₂)}‖²(τ, 0) ≤ c_D(g) (det Y)^{1/2}`, with
`c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` (`Siegel.davidThetaConst`) and `c₀ = (g μ_g)⁻¹`
(`Siegel.davidC₀`).

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, Lemma 3.4 and its proof, p. 128 (`|θ_m(τ, 0)| ≤ c₁₂` for every
`m ∈ ℝ^{2g}`, on `𝔉_g`), with §6, Lemme 6.1, p. 157. -/
theorem thetaCharNorm_sq_le_pow_mul_det_rpow {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) (m₁ m₂ : Fin g → ℝ) :
    thetaCharNorm m₁ m₂ τ ^ 2 ≤ davidThetaConst g * (τ.map im).det ^ (1 / 2 : ℝ) := by
  rw [thetaCharNorm_eq_thetaNorm hτ.1]
  exact thetaNorm_sq_le_pow_mul_det_rpow hτ _

/-- **On Siegel's fundamental domain the theta norm is at most a genus-dependent constant times
$(\det \operatorname{Im} \tau)^{1/4}$**: there is $C > 0$, depending only on $g$, with
$\|\theta\|^2(\tau, z) \le C (\det Y)^{1/2}$ for every $\tau \in \mathfrak F_g$, with
$Y = \operatorname{Im} \tau$, and every $z \in \mathbb C^g$;
$C = c_D(g) = (2 / (1 - \exp(-\pi c_0 \sqrt{3}/2)))^{2g}$ (`Siegel.davidThetaConst`) works
(`Siegel.thetaNorm_sq_le_pow_mul_det_rpow`).

Sources: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19; S. David, *Fonctions thêta et
points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, Lemma 3.4,
p. 128. -/
theorem exists_thetaNorm_sq_le_mul_det_rpow (g : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ fundamentalDomain g, ∀ z : Fin g → ℂ,
      thetaNorm τ z ^ 2 ≤ C * (τ.map im).det ^ (1 / 2 : ℝ) :=
  ⟨davidThetaConst g, davidThetaConst_pos g, fun _ hτ z ↦ thetaNorm_sq_le_pow_mul_det_rpow hτ z⟩

end Siegel
