/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

@[expose] public section

/-!
# The safe location has the shorter queue

In Kircher's two-location planning problem with two applications, a fraction `r ∈ (0, 1)` of
firms sits at location 2, the high queue is `μ₂ = g₂ / (v r)`, the low queue is
`μ₁ = (g₁ + g₂ − g₂ p₂) / (v (1 − r))` with `p₂ = (1 − e^{−μ₂}) / μ₂`, and output is
`M̃(r) = (1 − r) v (1 − e^{−μ₁}) + r v (1 − e^{−μ₂})`. With
`h(μ) = 1 − e^{−μ} − μ e^{−μ}`, this module proves:

* `hasDerivAt_planOutput`: `M̃'(r) = v (−h(μ₁) + h(μ₂)(1 − e^{−μ₁}))` on `(0, 1)`;
* `hasDerivAt_zero_iff`: `r` is a critical point exactly when the profits `P₁ = h(μ₁)` and
  `P₂ = h(μ₂)(1 − e^{−μ₁})` are equal;
* `queueLow_lt_queueHigh`, `queueLow_lt_queueHigh_of_isLocalMax`: at every interior critical
  point, and so at every interior local maximum, `h(μ₁) = h(μ₂)(1 − e^{−μ₁})` and `μ₁ < μ₂`.

The definitions restate those of `MathlibExt.Economics.TwoLocationPlanningWanted` concretely on
interior splits; at `μ₂ = 0` the offer-probability quotient is Lean's totalized `0`, not the
source's `1`, which never matters here since `μ₂ > 0` on interior splits. The profit expressions are
taken as given, as on the page.

## References

* P. Kircher, "Efficiency of simultaneous search", Journal of Political Economy 117 (2009),
  861–913: Eqs. (2)–(5); §III, the objective (7) and its queue substitutions, pp. 873–874, and
  Eq. (8) with fn. 12, p. 874; §IV, Proposition 3 with the profits (27) and (29), p. 887.
-/

open Real Set Filter
open scoped Topology

namespace Domains.Economics.Labor.SafeLocationQueue

/-- The marginal match probability `h(μ) = 1 − e^{−μ} − μ e^{−μ}`.

Source: P. Kircher, "Efficiency of simultaneous search", Journal of Political Economy 117 (2009),
861–913, §III, just after Eq. (8), p. 874. -/
noncomputable def h (μ : ℝ) : ℝ := 1 - exp (-μ) - μ * exp (-μ)

/-- The high queue `μ₂(r) = g₂ / (v r)` at location 2.

Source: P. Kircher, Journal of Political Economy 117 (2009), Eqs. (2)–(5) and the queue
substitutions in §III, pp. 873–874. -/
noncomputable def queueHigh (v g₂ r : ℝ) : ℝ := g₂ / (v * r)

/-- The low queue `μ₁(r) = (g₁ + g₂ − g₂ p₂) / (v (1 − r))` at location 1, with
`p₂ = (1 − e^{−μ₂}) / μ₂`. At `μ₂ = 0` the quotient is Lean's totalized `0` (the convention of
`MathlibExt.Economics.TwoLocationPlanningWanted.offerProbHigh`), whereas Kircher's Eq. (4) sets the
offer probability to `1` there; on interior splits `μ₂ > 0`, so this does not affect any theorem
below. Outside `0 < r < 1` the expression is not part of the planning problem.

Source: P. Kircher, Journal of Political Economy 117 (2009), Eqs. (2)–(5) and the queue
substitutions in §III, pp. 873–874. -/
noncomputable def queueLow (v g₁ g₂ r : ℝ) : ℝ :=
  (g₁ + g₂ - g₂ * ((1 - exp (-queueHigh v g₂ r)) / queueHigh v g₂ r)) / (v * (1 - r))

/-- The planner's output
`M̃(r) = (1 − r) v (1 − e^{−μ₁(r)}) + r v (1 − e^{−μ₂(r)})`.

Source: P. Kircher, Journal of Political Economy 117 (2009), §III, the objective in (7) and its
queue substitutions, pp. 873–874, restricted to interior splits `0 < r < 1`; off that interval
the expression is not part of the planning problem. -/
noncomputable def planOutput (v g₁ g₂ r : ℝ) : ℝ :=
  (1 - r) * v * (1 - exp (-queueLow v g₁ g₂ r)) + r * v * (1 - exp (-queueHigh v g₂ r))

/-- `h` has derivative `μ e^{−μ}`.

Derived here. -/
theorem hasDerivAt_h (μ : ℝ) : HasDerivAt h (μ * exp (-μ)) μ := by
  have h1 : HasDerivAt (fun μ : ℝ => exp (-μ)) (-exp (-μ)) μ := by
    simpa using (hasDerivAt_neg μ).exp
  have h2 := ((hasDerivAt_const μ (1 : ℝ)).sub h1).sub ((hasDerivAt_id μ).mul h1)
  convert h2 using 1
  · ext x; simp [h]
  · simp

/-- `h` is strictly increasing on `[0, ∞)`.

Derived here. -/
theorem strictMonoOn_h : StrictMonoOn h (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (hasDerivAt_h x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_h x).deriv]
  exact mul_pos hx (exp_pos _)

theorem h_zero : h 0 = 0 := by simp [h]

/-- `h(μ) > 0` for `μ > 0`.

Derived here. -/
theorem h_pos {μ : ℝ} (hμ : 0 < μ) : 0 < h μ := by
  rw [← h_zero]; exact strictMonoOn_h (show (0 : ℝ) ∈ Ici 0 from le_refl 0) hμ.le hμ

/-- On interior splits the low queue is `(g₁ + g₂ − v r (1 − e^{−μ₂})) / (v (1 − r))`.

Derived here, from `μ₂ = g₂ / (v r)`. -/
theorem queueLow_eq {v g₁ g₂ r : ℝ} (hv : 0 < v) (hg₂ : 0 < g₂) (hr : r ∈ Ioo (0 : ℝ) 1) :
    queueLow v g₁ g₂ r =
      (g₁ + g₂ - v * (r * (1 - exp (-queueHigh v g₂ r)))) / (v * (1 - r)) := by
  unfold queueLow
  congr 2
  unfold queueHigh
  have : v * r ≠ 0 := (mul_pos hv hr.1).ne'
  field_simp

theorem queueHigh_pos {v g₂ r : ℝ} (hv : 0 < v) (hg₂ : 0 < g₂) (hr : 0 < r) :
    0 < queueHigh v g₂ r :=
  div_pos hg₂ (mul_pos hv hr)

/-- The low queue is positive on interior splits.

Derived here: `v r (1 − e^{−μ₂}) < v r μ₂ = g₂`. -/
theorem queueLow_pos {v g₁ g₂ r : ℝ} (hv : 0 < v) (hg₁ : 0 ≤ g₁) (hg₂ : 0 < g₂)
    (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < queueLow v g₁ g₂ r := by
  rw [queueLow_eq hv hg₂ hr]
  have hu := queueHigh_pos hv hg₂ hr.1
  have hlt : 1 - exp (-queueHigh v g₂ r) < queueHigh v g₂ r := by
    have := add_one_lt_exp (x := -queueHigh v g₂ r) (by linarith)
    linarith
  have hvr : 0 < v * r := mul_pos hv hr.1
  have hr0 : r ≠ 0 := hr.1.ne'
  have hv0 : v ≠ 0 := hv.ne'
  have hg : v * r * queueHigh v g₂ r = g₂ := by
    unfold queueHigh; field_simp
  have : v * (r * (1 - exp (-queueHigh v g₂ r))) < g₂ :=
    calc v * (r * (1 - exp (-queueHigh v g₂ r))) = v * r * (1 - exp (-queueHigh v g₂ r)) :=
          (mul_assoc _ _ _).symm
      _ < v * r * queueHigh v g₂ r := mul_lt_mul_of_pos_left hlt hvr
      _ = g₂ := hg
  exact div_pos (by linarith) (mul_pos hv (by linarith [hr.2]))

/-- **Marginal output of moving firms between locations.** On interior splits `0 < r < 1`,
`M̃` is differentiable with `M̃'(r) = v (−h(μ₁) + h(μ₂)(1 − e^{−μ₁}))`.

Derived here, by differentiation.

Source: P. Kircher, "Efficiency of simultaneous search", Journal of Political Economy 117 (2009),
861–913, §III, Eq. (8) and fn. 12, p. 874 (the derivative of the objective (7)). -/
theorem hasDerivAt_planOutput {v g₁ g₂ r : ℝ} (hv : 0 < v) (hg₂ : 0 < g₂)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (planOutput v g₁ g₂)
      (v * (-h (queueLow v g₁ g₂ r) +
        h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r)))) r := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have hr1 : (1 : ℝ) - r ≠ 0 := by linarith [hr.2]
  have hv0 : v ≠ 0 := hv.ne'
  have hvr : v * r ≠ 0 := mul_ne_zero hv0 hr0
  have hvr1 : v * (1 - r) ≠ 0 := mul_ne_zero hv0 hr1
  -- the closed form of the output on interior splits
  set F : ℝ → ℝ := fun s =>
    (1 - s) * v * (1 - exp (-((g₁ + g₂ - v * (s * (1 - exp (-(g₂ / (v * s)))))) /
      (v * (1 - s))))) + s * v * (1 - exp (-(g₂ / (v * s)))) with hFdef
  have hu : HasDerivAt (fun s : ℝ => g₂ / (v * s)) ((0 * (v * r) - g₂ * (v * 1)) / (v * r) ^ 2)
      r := (hasDerivAt_const r g₂).div ((hasDerivAt_id r).const_mul v) hvr
  have hE2 := hu.neg.exp
  have hA := (hasDerivAt_id r).mul ((hasDerivAt_const r (1 : ℝ)).sub hE2)
  have hN := (hasDerivAt_const r (g₁ + g₂)).sub (hA.const_mul v)
  have hD := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul v
  have hμ₁ := hN.div hD (by simpa using hvr1)
  have hE1 := hμ₁.neg.exp
  have hB := (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).mul_const v).mul
    ((hasDerivAt_const r (1 : ℝ)).sub hE1)
  have hC := ((hasDerivAt_id r).mul_const v).mul ((hasDerivAt_const r (1 : ℝ)).sub hE2)
  have hF := hB.add hC
  have heq : planOutput v g₁ g₂ =ᶠ[𝓝 r] F := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    simp only [hFdef, planOutput]
    rw [queueLow_eq hv hg₂ hs]
    simp [queueHigh]
  refine (hF.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [queueLow_eq hv hg₂ hr]
  simp only [h, queueHigh, id, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.div_apply]
  generalize exp (-((g₁ + g₂ - v * (r * (1 - exp (-(g₂ / (v * r)))))) / (v * (1 - r)))) = e₁
  generalize exp (-(g₂ / (v * r))) = e₂
  field_simp
  ring

/-- The profit `P₁ = h(μ₁)` of a firm at location 1 (single and low applications).

Source: P. Kircher, Journal of Political Economy 117 (2009), §IV, the profit (27) of low-wage
firms, p. 887, taken as given. -/
noncomputable def profitLow (v g₁ g₂ r : ℝ) : ℝ := h (queueLow v g₁ g₂ r)

/-- The profit `P₂ = h(μ₂)(1 − e^{−μ₁})` of a firm at location 2.

Source: P. Kircher, Journal of Political Economy 117 (2009), §IV, the profit (29) of high-wage
firms, p. 887, taken as given. -/
noncomputable def profitHigh (v g₁ g₂ r : ℝ) : ℝ :=
  h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r))

/-- **Critical points are exactly the splits with equal profits.** On interior splits, `r` is a
critical point of `M̃` exactly when `h(μ₁) = h(μ₂)(1 − e^{−μ₁})`, that is, when `P₁ = P₂`.

Derived here, from `hasDerivAt_planOutput`.

Source: P. Kircher, "Efficiency of simultaneous search", Journal of Political Economy 117 (2009),
861–913, §III, Eq. (8) and fn. 12, p. 874, and §IV, Proposition 3 with the profits (27) and
(29), p. 887. -/
theorem hasDerivAt_zero_iff {v g₁ g₂ r : ℝ} (hv : 0 < v) (hg₂ : 0 < g₂)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (planOutput v g₁ g₂) 0 r ↔ profitLow v g₁ g₂ r = profitHigh v g₁ g₂ r := by
  have hd := hasDerivAt_planOutput (g₁ := g₁) hv hg₂ hr
  unfold profitLow profitHigh
  constructor
  · intro h0
    have := h0.unique hd
    have h1 : -h (queueLow v g₁ g₂ r) +
        h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r)) = 0 := by
      rcases mul_eq_zero.mp this.symm with h2 | h2
      · exact absurd h2 hv.ne'
      · exact h2
    linarith
  · intro he
    have : v * (-h (queueLow v g₁ g₂ r) +
        h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r))) = 0 := by
      rw [he]; ring
    rwa [this] at hd

/-- **The safe location has the shorter queue.** At every interior critical point of `M̃`,
`h(μ₁) = h(μ₂)(1 − e^{−μ₁})` and `μ₁ < μ₂`.

Derived here: `h` is strictly increasing, `h(μ₂) > 0` and `0 < 1 − e^{−μ₁} < 1`.

Source: P. Kircher, "Efficiency of simultaneous search", Journal of Political Economy 117 (2009),
861–913, §III, Eq. (8) and fn. 12, p. 874, and §IV, Proposition 3 with the profits (27) and
(29), p. 887. -/
theorem queueLow_lt_queueHigh {v g₁ g₂ r : ℝ} (hv : 0 < v) (hg₁ : 0 ≤ g₁) (hg₂ : 0 < g₂)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hcrit : HasDerivAt (planOutput v g₁ g₂) 0 r) :
    h (queueLow v g₁ g₂ r) = h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r)) ∧
      queueLow v g₁ g₂ r < queueHigh v g₂ r := by
  have he := (hasDerivAt_zero_iff hv hg₂ hr).mp hcrit
  unfold profitLow profitHigh at he
  refine ⟨he, ?_⟩
  have h1 := queueLow_pos hv hg₁ hg₂ hr
  have h2 := queueHigh_pos hv hg₂ hr.1
  have hh2 := h_pos h2
  have hlt1 : 1 - exp (-queueLow v g₁ g₂ r) < 1 := by
    have := exp_pos (-queueLow v g₁ g₂ r); linarith
  have hlt : h (queueLow v g₁ g₂ r) < h (queueHigh v g₂ r) := by
    rw [he]
    calc h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r)) < h (queueHigh v g₂ r) * 1 :=
          mul_lt_mul_of_pos_left hlt1 hh2
      _ = h (queueHigh v g₂ r) := mul_one _
  exact (strictMonoOn_h.lt_iff_lt (show (0 : ℝ) ≤ _ from h1.le)
    (show (0 : ℝ) ≤ _ from h2.le)).mp hlt

/-- **At an interior maximizer the safe location has the shorter queue.** If `r ∈ (0, 1)` is a
local maximum of `M̃`, then `h(μ₁) = h(μ₂)(1 − e^{−μ₁})` and `μ₁ < μ₂`.

Derived here, by Fermat's theorem.

Source: P. Kircher, "Efficiency of simultaneous search", Journal of Political Economy 117 (2009),
861–913, §III, Eq. (8) and fn. 12, p. 874, and §IV, Proposition 3 with the profits (27) and
(29), p. 887. -/
theorem queueLow_lt_queueHigh_of_isLocalMax {v g₁ g₂ r : ℝ} (hv : 0 < v) (hg₁ : 0 ≤ g₁)
    (hg₂ : 0 < g₂) (hr : r ∈ Ioo (0 : ℝ) 1) (hmax : IsLocalMax (planOutput v g₁ g₂) r) :
    h (queueLow v g₁ g₂ r) = h (queueHigh v g₂ r) * (1 - exp (-queueLow v g₁ g₂ r)) ∧
      queueLow v g₁ g₂ r < queueHigh v g₂ r := by
  have hd := hasDerivAt_planOutput (g₁ := g₁) hv hg₂ hr
  have h0 := hmax.hasDerivAt_eq_zero hd
  rw [h0] at hd
  exact queueLow_lt_queueHigh hv hg₁ hg₂ hr hd

end Domains.Economics.Labor.SafeLocationQueue
