/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HarvestingFeedback
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The constrained harvesting HJB equation

The preprint's Eq. (7) gives the controlled expression. Its Eq. (10) uses the
unrestricted quadratic value; maximizing Eq. (7) over the bounded effort set of
Proposition 4 instead gives the reduced expression proved here.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4 and Proposition 4.
-/

@[expose] public section

open Set

namespace Domains.Biology.Ecology.StochasticHarvesting

/-- The generator applied to a spatial derivative and second derivative.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4 before Eq. (7). -/
noncomputable def generator (p : Params) (f : ℝ → ℝ) (x e vx vxx : ℝ) : ℝ :=
  drift p f x e * vx + (diffusion p x) ^ 2 / 2 * vxx

/-- The right-hand side of the HJB before maximization, evaluated at an effort.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (7). -/
noncomputable def controlledRhs (p : Params) (f : ℝ → ℝ) (x v vx vxx e : ℝ) : ℝ :=
  profit p x e + generator p f x e vx vxx - p.discount * v

/-- The local right-hand side after maximizing over bounded efforts.

Derived here by replacing the unrestricted quadratic term of Eq. (10) by the
actual maximum of Eq. (7) with the interval of Proposition 4.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>,
Eqs. (7), (10) and Proposition 4. -/
noncomputable def reducedRhs (p : Params) (f : ℝ → ℝ) (x v vx vxx : ℝ) : ℝ :=
  generator p f x 0 vx vxx - p.discount * v + maxHamiltonian p (marginal p x vx)

private theorem controlledRhs_split (p : Params) (f : ℝ → ℝ) (x v vx vxx e : ℝ) :
    controlledRhs p f x v vx vxx e = generator p f x 0 vx vxx - p.discount * v +
      effortHamiltonian p (marginal p x vx) e := by
  unfold controlledRhs generator profit drift marginal effortHamiltonian
  ring

/-- Substitution of the feedback exactly maximizes the controlled HJB over the
admissible efforts, resulting in `reducedRhs`.

Derived here by splitting off the effort-independent terms of Eq. (7).

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (7) and Proposition 4. -/
theorem reducedRhs_isGreatest (p : Params) (f : ℝ → ℝ) (x v vx vxx : ℝ) :
    IsGreatest (controlledRhs p f x v vx vxx '' efforts p) (reducedRhs p f x v vx vxx) := by
  refine ⟨⟨feedback p x vx, projected_mem _ _, ?_⟩, ?_⟩
  · rw [controlledRhs_split]
    rfl
  · rintro _ ⟨e, he, rfl⟩
    rw [controlledRhs_split, reducedRhs]
    exact add_le_add_right ((bounded_argmax p (marginal p x vx)).1.2 ⟨e, he, rfl⟩) _

/-- At any point satisfying the reduced HJB, the Itô drift bracket plus profit
is nonpositive for admissible effort, and is zero exactly at the feedback.

Derived here from the bounded argmax. It is a pointwise identity; it does not
in itself prove stochastic verification or well-posedness.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 3
(Itô bracket) and Proposition 4 (bounded feedback). -/
theorem verification_bracket (p : Params) (f : ℝ → ℝ) (x v vt vx vxx e : ℝ)
    (hH : -vt = reducedRhs p f x v vx vxx) (he : e ∈ efforts p) :
    vt + controlledRhs p f x v vx vxx e ≤ 0 ∧
      (vt + controlledRhs p f x v vx vxx e = 0 ↔ e = feedback p x vx) := by
  have h := (reducedRhs_isGreatest p f x v vx vxx).2 ⟨e, he, rfl⟩
  rw [← hH] at h
  refine ⟨by linarith, ?_⟩
  rw [controlledRhs_split, feedback, ← (bounded_argmax p (marginal p x vx)).2 e he]
  unfold reducedRhs at hH
  constructor <;> intro h <;> linarith

/-- Wherever the current marginal revenue is below linear cost, the zero candidate
satisfies the HJB identity at that point with no harvest. This does not assert
that the zero function solves the terminal-value problem on the full stock domain.

Derived here by substituting the zero value and derivatives into the reduced HJB.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (7) and Proposition 4. -/
theorem zero_candidate_rhs (p : Params) (f : ℝ → ℝ) (x : ℝ)
    (hx : p.price * p.catchability * x ≤ p.linearCost) :
    reducedRhs p f x 0 0 0 = 0 ∧ feedback p x 0 = 0 := by
  have ha : marginal p x 0 ≤ 0 := by unfold marginal; linarith
  obtain ⟨he, hR⟩ := no_harvest p ha
  exact ⟨by simp [reducedRhs, generator, hR], he⟩

/-- The interval projection is non-expansive in the effort variable.

Derived here from the non-expansiveness of each one-sided truncation.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 4. -/
theorem clampEffort_nonexpansive (cap x y : ℝ) :
    |clampEffort cap x - clampEffort cap y| ≤ |x - y| := by
  unfold clampEffort
  rcases le_total x y with hxy | hyx
  · have hmono : min cap (max 0 x) ≤ min cap (max 0 y) :=
      min_le_min le_rfl (max_le_max le_rfl hxy)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
    rcases le_total (max 0 y) cap with hcap | hcap
    · rw [min_eq_right hcap, min_eq_right ((max_le_max le_rfl hxy).trans hcap)]
      rcases le_total y 0 with hy | hy
      · rw [max_eq_left hy, max_eq_left (hxy.trans hy)]
        linarith
      · rw [max_eq_right hy]
        linarith [le_max_right (0 : ℝ) x]
    · rw [min_eq_left hcap]
      rcases le_total cap (max 0 x) with hxc | hxc
      · rw [min_eq_left hxc]
        linarith
      · rw [min_eq_right hxc]
        have hmax : max 0 y - max 0 x ≤ y - x := by
          rcases le_total y 0 with hy | hy
          · rw [max_eq_left hy, max_eq_left (hxy.trans hy)]
            linarith
          · rw [max_eq_right hy]; linarith [le_max_right (0 : ℝ) x]
        linarith
  · have hmono : min cap (max 0 y) ≤ min cap (max 0 x) :=
      min_le_min le_rfl (max_le_max le_rfl hyx)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hyx)]
    rcases le_total (max 0 x) cap with hcap | hcap
    · rw [min_eq_right hcap, min_eq_right ((max_le_max le_rfl hyx).trans hcap)]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_left hx, max_eq_left (hyx.trans hx)]
        linarith
      · rw [max_eq_right hx]
        linarith [le_max_right (0 : ℝ) y]
    · rw [min_eq_left hcap]
      rcases le_total cap (max 0 y) with hyc | hyc
      · rw [min_eq_left hyc]
        linarith
      · rw [min_eq_right hyc]
        have hmax : max 0 x - max 0 y ≤ x - y := by
          rcases le_total x 0 with hx | hx
          · rw [max_eq_left hx, max_eq_left (hyx.trans hx)]
            linarith
          · rw [max_eq_right hx]; linarith [le_max_right (0 : ℝ) y]
        linarith

/-- The projection gives a spatial Lipschitz bound for the effort when the shadow
price is bounded and Lipschitz. The stock factor is bounded by the radius `R`.

Derived here with the explicit Lipschitz constant for the feedback on `[0,R]`.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, proof of Proposition 4. -/
theorem feedback_lipschitz_of_slopeBounds (p : Params) {R C K x y u v : ℝ}
    (hx : x ∈ Icc 0 R) (hy : y ∈ Icc 0 R) (hv : |v| ≤ C)
    (huv : |u - v| ≤ K * |x - y|) :
    |feedback p x u - feedback p y v| ≤
      (p.price * p.catchability + p.catchability * (R * K + C)) /
        (2 * p.quadraticCost) * |x - y| := by
  have hp : |x * u - y * v| ≤ (R * K + C) * |x - y| := calc
    _ = |x * (u - v) + (x - y) * v| := by congr 1; ring
    _ ≤ |x * (u - v)| + |(x - y) * v| := abs_add_le _ _
    _ = x * |u - v| + |x - y| * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    _ ≤ R * (K * |x - y|) + |x - y| * C := by
      apply add_le_add
      · exact mul_le_mul hx.2 huv (abs_nonneg _) (hy.1.trans hy.2)
      · exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ = _ := by ring
  have hA : |marginal p x u - marginal p y v| ≤
      (p.price * p.catchability + p.catchability * (R * K + C)) * |x - y| := calc
    _ = |p.price * p.catchability * (x - y) - p.catchability * (x * u - y * v)| := by
      unfold marginal
      congr 1
      ring
    _ ≤ |p.price * p.catchability * (x - y)| + |p.catchability * (x * u - y * v)| := by
      simpa [sub_eq_add_neg] using abs_add_le (p.price * p.catchability * (x - y))
        (-(p.catchability * (x * u - y * v)))
    _ ≤ p.price * p.catchability * |x - y| + p.catchability * ((R * K + C) * |x - y|) := by
      simp only [abs_mul, abs_of_pos p.price_pos, abs_of_pos p.catchability_pos]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hp p.catchability_pos.le) _
    _ = _ := by ring
  have hc : 0 < 2 * p.quadraticCost := by linarith [p.quadraticCost_pos]
  unfold feedback projected
  apply (clampEffort_nonexpansive _ _ _).trans
  rw [← sub_div, abs_div, abs_of_pos hc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hA hc.le

/-- A linear-growth bound on the uncontrolled stock drift also controls the
sum of the magnitudes of the controlled drift and diffusion for bounded effort.

Derived here from the bound `q e x ≤ q cap x` for nonnegative stocks.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4
(controlled drift and growth estimates).
-/
theorem controlled_growth (p : Params) (f : ℝ → ℝ) {C x e : ℝ}
    (hx : 0 ≤ x) (hf : |f x * x| ≤ C * (1 + x)) (he : e ∈ efforts p) :
    |drift p f x e| + |diffusion p x| ≤ (C + p.catchability * p.cap + p.volatility) * (1 + x) := by
  have hcatch : 0 ≤ p.catchability * e * x :=
    mul_nonneg (mul_nonneg p.catchability_pos.le he.1) hx
  have he' : p.catchability * e * x ≤ p.catchability * p.cap * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.2 p.catchability_pos.le) hx
  unfold drift diffusion
  have hd : |f x * x - p.catchability * e * x| ≤ |f x * x| + p.catchability * e * x := by
    simpa [sub_eq_add_neg, abs_of_nonneg hcatch] using
      abs_add_le (f x * x) (-(p.catchability * e * x))
  rw [abs_of_nonneg (mul_nonneg p.volatility_pos.le hx)]
  nlinarith [mul_nonneg p.catchability_pos.le p.cap_pos.le, p.volatility_pos]

end Domains.Biology.Ecology.StochasticHarvesting
