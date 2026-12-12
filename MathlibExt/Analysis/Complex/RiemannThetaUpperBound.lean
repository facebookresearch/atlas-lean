/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannThetaDuplication

/-!
# An upper bound for the norm of the Riemann theta function

For `τ` in the Siegel upper half space `𝔖_g`, write `Y = Im τ`, and for `z ∈ ℂ^g` write `y = Im z`
and `b = Y⁻¹ y`. Completing the square gives
`exp(-π ᵗy Y⁻¹ y) |θ(τ, z)| ≤ ∑_{n ∈ ℤ^g} exp(-π ᵗ(n + b) Y (n + b))`, with
`θ(τ, z) = Javanpeykar.riemannTheta z τ` (`Javanpeykar.exp_mul_norm_riemannTheta_le`). If moreover
`Y` dominates a multiple of its diagonal, `ᵗv Y v ≥ c ∑ᵢ Yᵢᵢ vᵢ²` for all `v ∈ ℝ^g`, and `Yᵢᵢ ≥ κ`
for all `i`, the right-hand side is at most a product of `g` one-variable Gaussian sums
(`Javanpeykar.tsum_exp_neg_sum_mul_add_sq`), each at most `2 / (1 - exp(-π c κ))`
(`Javanpeykar.tsum_exp_neg_pi_mul_add_sq_le`). This is the computation of S. David, *Fonctions
thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160,
Lemma 3.4, p. 128, which bounds `|θ_{(m₁, m₂)}(τ, 0)|` in terms of the constant `c₀` of his
Lemma 6.1, p. 157 (`ᵗn Y n ≥ c₀ ∑ᵢ nᵢ² Yᵢᵢ` on Siegel's fundamental domain) and the inequality
`Yᵢᵢ ≥ √3/2`.

On Siegel's fundamental domain `𝔉_g`, condition S. 3 makes the diagonal of `Y` nondecreasing, so
`κ = Y₀₀` is admissible, and bounds the off-diagonal entries: `2 |Yᵢⱼ| ≤ Yᵢᵢ` for `i < j`. The
existence of `c`, Minkowski's comparison of a reduced form with its diagonal (David's Lemma 6.1,
whose proof refers to Igusa, *Theta functions*, Chapter V, §4), is a hypothesis of the results
here.

## Main results

* `Siegel.SiegelS3.im_diag_le`: under condition S. 3, `Yₖₖ ≤ Yₗₗ` for `k ≤ l`.
* `Siegel.SiegelS3.two_mul_abs_im_le`: under condition S. 3, `2 |Yᵢⱼ| ≤ Yᵢᵢ` for `i < j`.
* `Siegel.exp_mul_norm_riemannTheta_le_of_diag`:
  `exp(-π ᵗy Y⁻¹ y) |θ(τ, z)| ≤ (2 / (1 - exp(-π c κ)))^g`.
* `Siegel.thetaNorm_sq_le_of_diag`: `‖θ‖²(τ, z) ≤ (2 / (1 - exp(-π c κ)))^{2g} (det Y)^{1/2}`.
* `Siegel.thetaNorm_sq_le_of_mem_fundamentalDomain`: the same bound on `𝔉_g` with `κ = Y₀₀`.
* `Siegel.thetaCharNorm_sq_le_of_diag`: the same bound for `‖θ_{(m₁, m₂)}‖²(τ, 0)`, the form of
  David's Lemma 3.4.
-/

@[expose] public section

open Complex Matrix
open scoped Real
open Javanpeykar (riemannTheta)

namespace Siegel

variable {g : ℕ}

/-! ### The diagonal of `Im τ` under condition S. 3 -/

/-- A finite gcd of integers, one of whose terms is `1`, is `1`. -/
private theorem gcd_eq_one_of_mem {ι : Type*} {s : Finset ι} {f : ι → ℤ} {b : ι} (hb : b ∈ s)
    (hfb : f b = 1) : s.gcd f = 1 := by
  have hd : s.gcd f ∣ 1 := hfb ▸ Finset.gcd_dvd hb
  have h0 : 0 ≤ s.gcd f := by
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  exact Int.eq_one_of_dvd_one h0 hd

/-- **Condition S. 3 makes the diagonal of $\operatorname{Im} \tau$ nondecreasing**: if $\tau$
satisfies S. 3 and $k \le l$, then
$\operatorname{Im}(\tau_{k,k}) \le \operatorname{Im}(\tau_{l,l})$. Apply S. 3 at $k$ to the $l$-th
basis vector, whose entries of index $\ge k$ have gcd $1$.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 (the conditions (S. 3) and the consequence
$0 < y_1 \le \cdots \le y_g$). -/
theorem SiegelS3.im_diag_le {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelS3 τ) {k l : Fin g}
    (hkl : k ≤ l) : (τ k k).im ≤ (τ l l).im := by
  classical
  obtain ⟨h1, -⟩ := h
  have := h1 k (Pi.single l 1) (gcd_eq_one_of_mem (b := l) (by simp [hkl]) (by simp))
  simpa [Pi.single_apply] using this

/-- **Condition S. 3 bounds the off-diagonal entries of $\operatorname{Im} \tau$**: if $\tau$ is
symmetric and satisfies S. 3, and $i < j$, then
$2 |\operatorname{Im}(\tau_{i,j})| \le \operatorname{Im}(\tau_{i,i})$. Apply S. 3 at $j$ to
$e_j \pm e_i$, whose entries of index $\ge j$ have gcd $1$:
$Y_{ii} + Y_{jj} \pm 2Y_{ij} \ge Y_{jj}$.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 (the consequence $|y_{i,j}| \le y_i / 2$ of (S. 3)). -/
theorem SiegelS3.two_mul_abs_im_le {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelS3 τ)
    (hτ : τ.IsSymm) {i j : Fin g} (hij : i < j) : 2 * |(τ i j).im| ≤ (τ i i).im := by
  classical
  obtain ⟨h1, -⟩ := h
  have hji : τ j i = τ i j := hτ.apply i j
  have key : ∀ s : ℤ, s * s = 1 → (τ j j).im ≤ (τ j j).im + (τ i i).im + 2 * s * (τ i j).im := by
    intro s hs
    have hs' : (s : ℝ) * s = 1 := by exact_mod_cast hs
    have hξ := h1 j (Pi.single j 1 + Pi.single i s)
      (gcd_eq_one_of_mem (b := j) (by simp) (by simp [hij.ne]))
    have hsum : ∑ a, ∑ b, (((Pi.single j 1 + Pi.single i s : Fin g → ℤ) a : ℤ) : ℝ) *
        (τ a b).im * (((Pi.single j 1 + Pi.single i s : Fin g → ℤ) b : ℤ) : ℝ) =
          (τ j j).im + (τ i i).im + 2 * s * (τ i j).im := by
      simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, hji]
      linear_combination (τ i i).im * hs'
    rwa [hsum] at hξ
  have h1' := key 1 rfl
  have h2' := key (-1) rfl
  push_cast at h1' h2'
  have : |(τ i j).im| ≤ (τ i i).im / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-! ### The upper bound -/

/-- **An upper bound for the theta function under diagonal domination**: let `τ ∈ 𝔖_g` with
`Y = Im τ`, and let `c, κ > 0` with `Yᵢᵢ ≥ κ` for all `i` and `ᵗv Y v ≥ c ∑ᵢ Yᵢᵢ vᵢ²` for all
`v ∈ ℝ^g`. Then for every `z ∈ ℂ^g`, with `y = Im z`,
`exp(-π ᵗy Y⁻¹ y) |θ(τ, z)| ≤ (2 / (1 - exp(-π c κ)))^g`.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, Lemma 3.4 and its proof, p. 128, with the hypothesis of his Lemma 6.1,
p. 157. -/
theorem exp_mul_norm_riemannTheta_le_of_diag {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {c κ : ℝ} (hc0 : 0 < c) (hκ : 0 < κ)
    (hdiag : ∀ i, κ ≤ (τ i i).im)
    (hc : ∀ v : Fin g → ℝ, c * ∑ i, (τ i i).im * v i ^ 2 ≤ v ⬝ᵥ (τ.map im) *ᵥ v)
    (z : Fin g → ℂ) :
    Real.exp (-π * ((im ∘ z) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (im ∘ z))) * ‖riemannTheta z τ‖ ≤
      (2 / (1 - Real.exp (-π * (c * κ)))) ^ g := by
  set Y := τ.map im with hYdef
  set b := Y⁻¹ *ᵥ (im ∘ z) with hbdef
  have hb : Y *ᵥ b = fun i ↦ (z i).im := by
    rw [hbdef, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hτ.2.det_pos.ne'),
      one_mulVec]
    rfl
  set a : Fin g → ℝ := fun i ↦ π * (c * (τ i i).im) with hadef
  have hci : ∀ i, 0 < c * (τ i i).im := fun i ↦ mul_pos hc0 (hκ.trans_le (hdiag i))
  have ha : ∀ i, 0 < a i := fun i ↦ mul_pos Real.pi_pos (hci i)
  -- Compare `ᵗ(n + b) Y (n + b)` with `c ∑ᵢ Yᵢᵢ (nᵢ + bᵢ)²`.
  have hterm : ∀ n : Fin g → ℤ,
      Real.exp (-π * ((fun i ↦ (n i : ℝ) + b i) ⬝ᵥ Y *ᵥ fun i ↦ (n i : ℝ) + b i)) ≤
        Real.exp (-∑ i, a i * ((n i : ℝ) + b i) ^ 2) := fun n ↦ by
    refine Real.exp_le_exp.mpr ?_
    have := hc fun i ↦ (n i : ℝ) + b i
    have hsum : ∑ i, a i * ((n i : ℝ) + b i) ^ 2 =
        π * (c * ∑ i, (τ i i).im * ((n i : ℝ) + b i) ^ 2) := by
      simp only [hadef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    nlinarith [Real.pi_pos]
  -- Each one-variable factor is at most `2 / (1 - exp(-π c κ))`.
  have hlt : Real.exp (-π * (c * κ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos hc0 hκ])
  have hfactor : ∀ i, ∑' m : ℤ, Real.exp (-a i * (m + b i) ^ 2) ≤
      2 / (1 - Real.exp (-π * (c * κ))) := fun i ↦ by
    have he : ∀ m : ℤ, Real.exp (-a i * (m + b i) ^ 2) =
        Real.exp (-π * (c * (τ i i).im) * (m + b i) ^ 2) := fun m ↦ by
      simp only [hadef, neg_mul]
    rw [tsum_congr he]
    refine (Javanpeykar.tsum_exp_neg_pi_mul_add_sq_le (hci i) (b i)).1.trans ?_
    have hle : Real.exp (-π * (c * (τ i i).im)) ≤ Real.exp (-π * (c * κ)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (hdiag i) hc0.le
      nlinarith [Real.pi_pos]
    exact div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
  calc Real.exp (-π * ((im ∘ z) ⬝ᵥ Y⁻¹ *ᵥ (im ∘ z))) * ‖riemannTheta z τ‖
      ≤ ∑' n : Fin g → ℤ,
          Real.exp (-π * ((fun i ↦ (n i : ℝ) + b i) ⬝ᵥ Y *ᵥ fun i ↦ (n i : ℝ) + b i)) :=
        Javanpeykar.exp_mul_norm_riemannTheta_le τ hτ.2 z b hb
    _ ≤ ∑' n : Fin g → ℤ, Real.exp (-∑ i, a i * ((n i : ℝ) + b i) ^ 2) :=
        (Javanpeykar.summable_exp_neg_pi_quadForm hτ.2 b).tsum_le_tsum hterm
          (Javanpeykar.summable_exp_neg_sum_mul_add_sq ha b)
    _ = ∏ i, ∑' m : ℤ, Real.exp (-a i * (m + b i) ^ 2) :=
        Javanpeykar.tsum_exp_neg_sum_mul_add_sq a b
    _ ≤ ∏ _i : Fin g, 2 / (1 - Real.exp (-π * (c * κ))) :=
        Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun i _ ↦ hfactor i
    _ = (2 / (1 - Real.exp (-π * (c * κ)))) ^ g := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **An upper bound for the norm of the theta function under diagonal domination**: let
`τ ∈ 𝔖_g` with `Y = Im τ`, and let `c, κ > 0` with `Yᵢᵢ ≥ κ` for all `i` and
`ᵗv Y v ≥ c ∑ᵢ Yᵢᵢ vᵢ²` for all `v ∈ ℝ^g`. Then for every `z ∈ ℂ^g`,
`‖θ‖²(τ, z) ≤ (2 / (1 - exp(-π c κ)))^{2g} (det Y)^{1/2}`.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, Lemma 3.4 and its proof, p. 128; F. Pazuki, *Theta height and Faltings
height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2,
Proposition 5.5 (ii), p. 19, which states the bound on Siegel's fundamental domain with a constant
`c(g)` depending only on `g`. -/
theorem thetaNorm_sq_le_of_diag {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {c κ : ℝ} (hc0 : 0 < c) (hκ : 0 < κ)
    (hdiag : ∀ i, κ ≤ (τ i i).im)
    (hc : ∀ v : Fin g → ℝ, c * ∑ i, (τ i i).im * v i ^ 2 ≤ v ⬝ᵥ (τ.map im) *ᵥ v)
    (z : Fin g → ℂ) :
    thetaNorm τ z ^ 2 ≤
      (2 / (1 - Real.exp (-π * (c * κ)))) ^ (2 * g) * (τ.map im).det ^ (1 / 2 : ℝ) := by
  have hdet := hτ.2.det_pos
  have hd : ((τ.map im).det ^ (1 / 4 : ℝ)) ^ 2 = (τ.map im).det ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet.le]
    norm_num
  have hE := exp_mul_norm_riemannTheta_le_of_diag hτ hc0 hκ hdiag hc z
  have h0 : 0 ≤ Real.exp (-π * ((im ∘ z) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (im ∘ z))) * ‖riemannTheta z τ‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  rw [thetaNorm, mul_assoc, mul_pow, hd, mul_comm _ ((τ.map im).det ^ (1 / 2 : ℝ)), pow_mul']
  gcongr

/-- **An upper bound for the norm of the theta function on Siegel's fundamental domain**: let
`g ≥ 1`, `τ ∈ 𝔉_g` with `Y = Im τ`, and let `c > 0` with `ᵗv Y v ≥ c ∑ᵢ Yᵢᵢ vᵢ²` for all
`v ∈ ℝ^g`. Then for every `z ∈ ℂ^g`, `‖θ‖²(τ, z) ≤ (2 / (1 - exp(-π c Y₀₀)))^{2g} (det Y)^{1/2}`:
by condition S. 3, `Y₀₀` is the smallest diagonal entry of `Y`.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, Lemma 3.4 and its proof, p. 128, and Lemma 6.1, p. 157, which
provides `c` depending only on `g`; F. Pazuki, *Theta height and Faltings height*, Bull. Soc.
Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, Proposition 5.5 (ii), p. 19. -/
theorem thetaNorm_sq_le_of_mem_fundamentalDomain (hg : 0 < g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ fundamentalDomain g) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ v : Fin g → ℝ, c * ∑ i, (τ i i).im * v i ^ 2 ≤ v ⬝ᵥ (τ.map im) *ᵥ v)
    (z : Fin g → ℂ) :
    thetaNorm τ z ^ 2 ≤ (2 / (1 - Real.exp (-π * (c * (τ ⟨0, hg⟩ ⟨0, hg⟩).im)))) ^ (2 * g) *
      (τ.map im).det ^ (1 / 2 : ℝ) := by
  obtain ⟨hτ', -, -, h3⟩ := hτ
  have hκ : 0 < (τ ⟨0, hg⟩ ⟨0, hg⟩).im := by simpa using hτ'.2.diag_pos (i := ⟨0, hg⟩)
  exact thetaNorm_sq_le_of_diag hτ' hc0 hκ (fun i ↦ h3.im_diag_le (Fin.le_def.mpr (Nat.zero_le _)))
    hc z

/-- **David's bound for theta constants with characteristic**: under the hypotheses of
`Siegel.thetaNorm_sq_le_of_diag`, `‖θ_{(m₁, m₂)}‖²(τ, 0) ≤ (2 / (1 - exp(-π c κ)))^{2g}
(det Y)^{1/2}` for all `m₁, m₂ ∈ ℝ^g`.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, Lemma 3.4, p. 128 (`|θ_m(τ, 0)| ≤ c₁₂` for every `m ∈ ℝ^{2g}`). -/
theorem thetaCharNorm_sq_le_of_diag {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {c κ : ℝ} (hc0 : 0 < c) (hκ : 0 < κ)
    (hdiag : ∀ i, κ ≤ (τ i i).im)
    (hc : ∀ v : Fin g → ℝ, c * ∑ i, (τ i i).im * v i ^ 2 ≤ v ⬝ᵥ (τ.map im) *ᵥ v)
    (m₁ m₂ : Fin g → ℝ) :
    thetaCharNorm m₁ m₂ τ ^ 2 ≤
      (2 / (1 - Real.exp (-π * (c * κ)))) ^ (2 * g) * (τ.map im).det ^ (1 / 2 : ℝ) := by
  rw [thetaCharNorm_eq_thetaNorm hτ]
  exact thetaNorm_sq_le_of_diag hτ hc0 hκ hdiag hc _

end Siegel
