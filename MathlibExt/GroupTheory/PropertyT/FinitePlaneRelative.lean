/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.PropertyT.FinitePlaneFourier
public import MathlibExt.GroupTheory.PropertyT.FinitePlanePingPong
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Relative property (T) for the finite plane, uniformly in `p`

Let `φ : ZMod p × ZMod p → G` turn sums into products, and let `t₁, t₂ ∈ G` act on the image of
`φ` by the transvections `(x, y) ↦ (x + y, y)` and `(x, y) ↦ (x, y + x)`:
`t₁ * φ v = φ (planeTransvecFst v) * t₁` and `t₂ * φ v = φ (planeTransvecSnd v) * t₂`. In `SL₃`
this is the column subgroup `E_ik(x) E_jk(y)` acted on by `E_ij(1)` and `E_ji(1)`
(`Matrix.SpecialLinearGroup.columnTransvection`).

`sq_norm_toLp_leftTranslate_sub_le_of_almost_invariant`: if a function `F : G → ℂ` is moved by at
most `ε ‖F‖` (`0 ≤ ε ≤ 1`, `L²` norms) by each of the left translations by `φ (1, 0)`,
`φ (0, 1)`, `t₁` and `t₂`, then every left translation by an element `φ w` moves it by at most
`√(116 ε) ‖F‖`. The constant depends neither on `p` nor on `G`. This is a finite, quantitative
form of the relative property (T) of `(SL₂(ℤ) ⋉ ℤ², ℤ²)` for the left-regular representation.

The proof decomposes `F` into its components along the image of `φ`
(`MathlibExt.GroupTheory.PropertyT.planeComponent`): the translations by `t₁`, `t₂` permute the
components through the dual transvections, so the masses `b ξ = ‖planeComponent φ ξ F‖²` are
almost invariant under both transvections; the translations by `φ (1, 0)` and `φ (0, 1)` make the
mass far from the origin small; and the ping-pong lemma
(`sum_filter_ne_zero_le_of_almost_invariant`) bounds the mass off the origin.

## References

* M. Burger, *Kazhdan constants for SL(3, ℤ)*, J. reine angew. Math. 413 (1991), 36–67.
* Y. Shalom, *Bounded generation and Kazhdan's property (T)*, Publ. Math. IHÉS 90 (1999),
  145–168.
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Cambridge University Press
  (2008), Section 4.2.
-/

namespace MathlibExt.GroupTheory.PropertyT

open Finset

variable {p : ℕ} [NeZero p]

/-- Far from the origin a character is far from `1`: if the centered representative `X` of `a`
does not satisfy `-p < 4 X < p`, then `2 ≤ ‖stdAddChar a - 1‖ ^ 2`. -/
private theorem two_le_sq_norm_stdAddChar_sub_one (a : ZMod p)
    (h : ¬ (-(p : ℤ) < 4 * a.valMinAbs ∧ 4 * a.valMinAbs < p)) :
    2 ≤ ‖ZMod.stdAddChar a - 1‖ ^ 2 := by
  set X := a.valMinAbs
  have hX : (X : ZMod p) = a := ZMod.coe_valMinAbs a
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hle : (X.natAbs : ℤ) * 2 ≤ p := by
    have := ZMod.natAbs_valMinAbs_le a
    omega
  have hge : (p : ℤ) ≤ 4 * X.natAbs := by
    rcases Int.natAbs_eq X with h' | h' <;> omega
  set x : ℝ := 2 * Real.pi * X / p
  have hch : ZMod.stdAddChar a = Complex.exp (Complex.I * x) := by
    rw [← hX, ZMod.stdAddChar_coe]
    congr 1
    simp only [x]
    push_cast
    ring
  rw [hch, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs,
    sq_abs, Real.sin_sq_eq_half_sub]
  have habs : |2 * (x / 2)| = 2 * Real.pi * X.natAbs / p := by
    simp only [x]
    rw [show 2 * (2 * Real.pi * (X : ℝ) / p / 2) = 2 * Real.pi * X / p by ring, abs_div,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hp]
    congr 2
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hcos : Real.cos (2 * (x / 2)) ≤ 0 := by
    rw [← Real.cos_abs, habs]
    have hle' : (X.natAbs : ℝ) * 2 ≤ p := by exact_mod_cast hle
    have hge' : (p : ℝ) ≤ 4 * X.natAbs := by exact_mod_cast hge
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [le_div_iff₀ hp]
      nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hp]
      nlinarith [Real.pi_pos]
  norm_num
  linarith

private theorem sq_norm_stdAddChar_sub_one_le (a : ZMod p) : ‖ZMod.stdAddChar a - 1‖ ^ 2 ≤ 4 := by
  have : ‖ZMod.stdAddChar a - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [AddChar.norm_apply]; norm_num)
  nlinarith [norm_nonneg (ZMod.stdAddChar a - 1)]

private theorem norm_toLp_comp_equiv {α : Type*} [Fintype α] (u : α → ℝ) (T : α ≃ α) :
    ‖WithLp.toLp 2 (u ∘ T)‖ = ‖WithLp.toLp 2 u‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  exact Equiv.sum_comp T (fun x => ‖u x‖ ^ 2)

variable {G : Type*} [Group G] [Fintype G]

/-- The displacement by `φ w` in terms of the component masses. -/
private theorem sq_norm_toLp_leftTranslate_sub_of_add (φ : ZMod p × ZMod p → G)
    (hφ : ∀ v w, φ (v + w) = φ v * φ w) (w : ZMod p × ZMod p) (F : G → ℂ) :
    ‖WithLp.toLp 2 (leftTranslate (φ w) F - F)‖ ^ 2 =
      ∑ ξ, ‖ZMod.stdAddChar (planeDot ξ w) - 1‖ ^ 2 *
        ‖WithLp.toLp 2 (planeComponent φ ξ F)‖ ^ 2 := by
  rw [← sum_sq_norm_toLp_planeComponent φ]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [planeComponent_sub, planeComponent_leftTranslate_of_add φ hφ]
  have : ZMod.stdAddChar (planeDot ξ w) • planeComponent φ ξ F - planeComponent φ ξ F =
      (ZMod.stdAddChar (planeDot ξ w) - 1) • planeComponent φ ξ F := by
    rw [sub_smul, one_smul]
  rw [this, WithLp.toLp_smul, norm_smul, mul_pow]

/-- If `t * φ v = φ (A v) * t` and `planeDot (T ξ) (A v) = planeDot ξ v` for all `ξ, v`, the
component masses `b ξ = ‖planeComponent φ ξ F‖²` satisfy
`∑ ξ, |b (T ξ) - b ξ| ≤ 2 ‖leftTranslate t F - F‖ ‖F‖`. -/
private theorem sum_abs_mass_sub_le (φ : ZMod p × ZMod p → G) (t : G)
    (A : ZMod p × ZMod p ≃ ZMod p × ZMod p) (ht : ∀ v, t * φ v = φ (A v) * t)
    (T : ZMod p × ZMod p ≃ ZMod p × ZMod p) (hdot : ∀ ξ v, planeDot (T ξ) (A v) = planeDot ξ v)
    (F : G → ℂ) :
    ∑ ξ, |‖WithLp.toLp 2 (planeComponent φ (T ξ) F)‖ ^ 2 -
        ‖WithLp.toLp 2 (planeComponent φ ξ F)‖ ^ 2| ≤
      2 * ‖WithLp.toLp 2 (leftTranslate t F - F)‖ * ‖WithLp.toLp 2 F‖ := by
  set a : ZMod p × ZMod p → ℝ := fun ξ => ‖WithLp.toLp 2 (planeComponent φ ξ F)‖
  have ha : ‖WithLp.toLp 2 a‖ = ‖WithLp.toLp 2 F‖ := by
    have h1 : ‖WithLp.toLp 2 a‖ ^ 2 = ‖WithLp.toLp 2 F‖ ^ 2 := by
      rw [sq_norm_toLp_eq_sum_sq]; exact sum_sq_norm_toLp_planeComponent φ F
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  have hd : ‖WithLp.toLp 2 (a ∘ T - a)‖ ≤ ‖WithLp.toLp 2 (leftTranslate t F - F)‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [sq_norm_toLp_eq_sum_sq, ← sum_sq_norm_toLp_planeComponent φ (leftTranslate t F - F)]
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [planeComponent_sub, planeComponent_leftTranslate_of_conj φ t A ht ξ (T ξ) (hdot ξ)]
    have := abs_norm_sub_norm_le (WithLp.toLp 2 (leftTranslate t (planeComponent φ (T ξ) F)))
      (WithLp.toLp 2 (planeComponent φ ξ F))
    rw [norm_toLp_leftTranslate, ← WithLp.toLp_sub] at this
    simp only [Pi.sub_apply, Function.comp, a]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hs : ‖WithLp.toLp 2 (a ∘ T + a)‖ ≤ 2 * ‖WithLp.toLp 2 F‖ := by
    rw [WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_toLp_comp_equiv, ha]
    linarith
  calc ∑ ξ, |‖WithLp.toLp 2 (planeComponent φ (T ξ) F)‖ ^ 2 -
        ‖WithLp.toLp 2 (planeComponent φ ξ F)‖ ^ 2|
      = ∑ ξ, |(a ∘ T - a) ξ| * |(a ∘ T + a) ξ| := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        simp only [Pi.sub_apply, Pi.add_apply, Function.comp, a]
        rw [← abs_mul]
        ring_nf
    _ ≤ ‖WithLp.toLp 2 (a ∘ T - a)‖ * ‖WithLp.toLp 2 (a ∘ T + a)‖ :=
        sum_abs_mul_abs_le_norm_toLp_mul _ _
    _ ≤ ‖WithLp.toLp 2 (leftTranslate t F - F)‖ * (2 * ‖WithLp.toLp 2 F‖) :=
        mul_le_mul hd hs (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖WithLp.toLp 2 (leftTranslate t F - F)‖ * ‖WithLp.toLp 2 F‖ := by ring

/-- **Relative property (T) for the plane over $\mathbb{Z}/p\mathbb{Z}$, uniformly in $p$.** Let $p$
be a positive integer, $P = (\mathbb{Z}/p\mathbb{Z})^2$, $G$ a finite group and $\varphi : P \to G$
with $\varphi(v + w) = \varphi(v) \varphi(w)$ for all $v, w \in P$. Let $t_1, t_2 \in G$ with
$t_1 \varphi(x, y) = \varphi(x + y, y)\, t_1$ and $t_2 \varphi(x, y) = \varphi(x, y + x)\, t_2$ for
all $(x, y) \in P$. For $F : G \to \mathbb{C}$ and $s \in G$ let $F_s(g) = F(s g)$, and let
$\lVert F \rVert_2 = \bigl(\sum_{g \in G} \lvert F(g) \rvert^2\bigr)^{1/2}$. If
$0 \le \varepsilon \le 1$ and $\lVert F_s - F \rVert_2 \le \varepsilon \lVert F \rVert_2$ for each
of $s = \varphi(1, 0)$, $\varphi(0, 1)$, $t_1$ and $t_2$, then for every $w \in P$,

$$\Vert F_{\varphi(w)} - F \Vert_2^2 \le 116\, \varepsilon\, \Vert F \Vert_2^2.$$

Source: a finite, quantitative form, for the left-regular representation, of the relative
property (T) of the pair $(\mathrm{SL}_2(\mathbb{Z}) \ltimes \mathbb{Z}^2, \mathbb{Z}^2)$, after
M. Burger, *Kazhdan constants for SL(3, ℤ)*, J. reine angew. Math. 413 (1991), 36–67. -/
theorem sq_norm_toLp_leftTranslate_sub_le_of_almost_invariant (φ : ZMod p × ZMod p → G)
    (hφ : ∀ v w, φ (v + w) = φ v * φ w) (t₁ t₂ : G)
    (ht₁ : ∀ v, t₁ * φ v = φ (planeTransvecFst v) * t₁)
    (ht₂ : ∀ v, t₂ * φ v = φ (planeTransvecSnd v) * t₂) (F : G → ℂ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (he₁ : ‖WithLp.toLp 2 (leftTranslate (φ (1, 0)) F - F)‖ ≤ ε * ‖WithLp.toLp 2 F‖)
    (he₂ : ‖WithLp.toLp 2 (leftTranslate (φ (0, 1)) F - F)‖ ≤ ε * ‖WithLp.toLp 2 F‖)
    (hs₁ : ‖WithLp.toLp 2 (leftTranslate t₁ F - F)‖ ≤ ε * ‖WithLp.toLp 2 F‖)
    (hs₂ : ‖WithLp.toLp 2 (leftTranslate t₂ F - F)‖ ≤ ε * ‖WithLp.toLp 2 F‖)
    (w : ZMod p × ZMod p) :
    ‖WithLp.toLp 2 (leftTranslate (φ w) F - F)‖ ^ 2 ≤ 116 * ε * ‖WithLp.toLp 2 F‖ ^ 2 := by
  set b : ZMod p × ZMod p → ℝ := fun ξ => ‖WithLp.toLp 2 (planeComponent φ ξ F)‖ ^ 2
    with hb_def
  set B := ‖WithLp.toLp 2 F‖ ^ 2
  have hb0 : ∀ ξ, 0 ≤ b ξ := fun ξ => sq_nonneg _
  have hF0 := norm_nonneg (WithLp.toLp 2 F)
  -- almost invariance of the masses under both transvections
  have hd₂ : ∑ ξ, |b (planeTransvecSnd ξ) - b ξ| ≤ 2 * ε * B := by
    have h := sum_abs_mass_sub_le φ t₁ planeTransvecFst ht₁ planeTransvecSnd.symm
      (fun ξ v => by
        simp only [planeDot, planeTransvecFst, planeTransvecSnd, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        ring) F
    rw [planeTransvecSnd.sum_abs_comp_symm_sub b] at h
    have : 2 * ‖WithLp.toLp 2 (leftTranslate t₁ F - F)‖ * ‖WithLp.toLp 2 F‖ ≤
        2 * (ε * ‖WithLp.toLp 2 F‖) * ‖WithLp.toLp 2 F‖ := by
      have := mul_le_mul_of_nonneg_right hs₁ hF0
      nlinarith
    simp only [B]
    nlinarith
  have hd₁ : ∑ ξ, |b (planeTransvecFst ξ) - b ξ| ≤ 2 * ε * B := by
    have h := sum_abs_mass_sub_le φ t₂ planeTransvecSnd ht₂ planeTransvecFst.symm
      (fun ξ v => by
        simp only [planeDot, planeTransvecFst, planeTransvecSnd, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk]
        ring) F
    rw [planeTransvecFst.sum_abs_comp_symm_sub b] at h
    have : 2 * ‖WithLp.toLp 2 (leftTranslate t₂ F - F)‖ * ‖WithLp.toLp 2 F‖ ≤
        2 * (ε * ‖WithLp.toLp 2 F‖) * ‖WithLp.toLp 2 F‖ := by
      have := mul_le_mul_of_nonneg_right hs₂ hF0
      nlinarith
    simp only [B]
    nlinarith
  -- small mass far from the origin
  have hfar : ∑ ξ ∈ univ.filter (fun ξ => ¬ IsNearOrigin ξ), b ξ ≤ ε ^ 2 * B := by
    have e1 := sq_norm_toLp_leftTranslate_sub_of_add φ hφ (1, 0) F
    have e2 := sq_norm_toLp_leftTranslate_sub_of_add φ hφ (0, 1) F
    simp only [planeDot, mul_one, mul_zero, add_zero, zero_add] at e1 e2
    have s1 : ‖WithLp.toLp 2 (leftTranslate (φ (1, 0)) F - F)‖ ^ 2 ≤ ε ^ 2 * B := by
      have := pow_le_pow_left₀ (norm_nonneg _) he₁ 2
      simp only [B]
      nlinarith
    have s2 : ‖WithLp.toLp 2 (leftTranslate (φ (0, 1)) F - F)‖ ^ 2 ≤ ε ^ 2 * B := by
      have := pow_le_pow_left₀ (norm_nonneg _) he₂ 2
      simp only [B]
      nlinarith
    have hpt : ∀ ξ ∈ univ.filter (fun ξ => ¬ IsNearOrigin ξ),
        b ξ ≤ (‖ZMod.stdAddChar ξ.1 - 1‖ ^ 2 * b ξ + ‖ZMod.stdAddChar ξ.2 - 1‖ ^ 2 * b ξ) / 2 := by
      intro ξ hξ
      have hξ' : ¬ IsNearOrigin ξ := (Finset.mem_filter.mp hξ).2
      unfold IsNearOrigin at hξ'
      have n1 := mul_nonneg (sq_nonneg ‖ZMod.stdAddChar ξ.1 - 1‖) (hb0 ξ)
      have n2 := mul_nonneg (sq_nonneg ‖ZMod.stdAddChar ξ.2 - 1‖) (hb0 ξ)
      rcases not_and_or.mp hξ' with h | h
      · have := mul_le_mul_of_nonneg_right (two_le_sq_norm_stdAddChar_sub_one ξ.1 h) (hb0 ξ)
        linarith
      · have := mul_le_mul_of_nonneg_right (two_le_sq_norm_stdAddChar_sub_one ξ.2 h) (hb0 ξ)
        linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have t1 : ∑ ξ ∈ univ.filter (fun ξ => ¬ IsNearOrigin ξ), ‖ZMod.stdAddChar ξ.1 - 1‖ ^ 2 * b ξ ≤
        ∑ ξ, ‖ZMod.stdAddChar ξ.1 - 1‖ ^ 2 * b ξ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ξ _ _ =>
        mul_nonneg (sq_nonneg _) (hb0 ξ)
    have t2 : ∑ ξ ∈ univ.filter (fun ξ => ¬ IsNearOrigin ξ), ‖ZMod.stdAddChar ξ.2 - 1‖ ^ 2 * b ξ ≤
        ∑ ξ, ‖ZMod.stdAddChar ξ.2 - 1‖ ^ 2 * b ξ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ξ _ _ =>
        mul_nonneg (sq_nonneg _) (hb0 ξ)
    have : ∑ ξ, ‖ZMod.stdAddChar ξ.1 - 1‖ ^ 2 * b ξ ≤ ε ^ 2 * B := by rw [← e1]; exact s1
    have : ∑ ξ, ‖ZMod.stdAddChar ξ.2 - 1‖ ^ 2 * b ξ ≤ ε ^ 2 * B := by rw [← e2]; exact s2
    linarith
  have hpp := sum_filter_ne_zero_le_of_almost_invariant b hb0 hd₁ hd₂ hfar
  -- the displacement by `φ w`
  rw [sq_norm_toLp_leftTranslate_sub_of_add φ hφ w F]
  have hle : ∑ ξ, ‖ZMod.stdAddChar (planeDot ξ w) - 1‖ ^ 2 *
        ‖WithLp.toLp 2 (planeComponent φ ξ F)‖ ^ 2 ≤
      ∑ ξ ∈ univ.filter (· ≠ 0), 4 * b ξ := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun ξ _ => ?_
    by_cases h : ξ = 0
    · simp [h, planeDot]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (sq_norm_stdAddChar_sub_one_le _) (hb0 ξ)
  rw [← Finset.mul_sum] at hle
  have hB : 0 ≤ B := sq_nonneg _
  have : ε ^ 2 * B ≤ ε * B := by
    have : ε ^ 2 ≤ ε := by nlinarith
    exact mul_le_mul_of_nonneg_right this hB
  nlinarith

end MathlibExt.GroupTheory.PropertyT

end
