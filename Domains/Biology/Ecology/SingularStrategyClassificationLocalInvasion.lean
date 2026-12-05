/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.NhdsWithin
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest

/-!
# Local ESS-stability and invasion potential of singular strategies

For a `C²` invasion fitness `s : ℝ → ℝ → ℝ` with `s x x = 0` and singular strategy `x*`
(`D(x*) = ∂s/∂y (x*, x*) = 0`), the strict second-derivative test applied to the mutant slice
`y ↦ s x* y` gives ESS-stability when `s_yy(x*, x*) < 0` and local invadability when
`s_yy(x*, x*) > 0`. Differentiating `t ↦ s t t = 0` along the diagonal shows `∂s/∂x (x*, x*) = 0`,
so the same test applied to the resident slice `x ↦ s x x*` gives local invasion of nearby
residents when `s_xx(x*, x*) > 0`.

## Main results

* `uninvadable_of_syy_neg_and_invadable_of_syy_pos`: ESS-stability / local invadability from the
  sign of `s_yy` at `(x*, x*)`.
* `invades_nearby_residents`: local invasion of nearby residents from `s_xx > 0` at `(x*, x*)`.
* `mul_neg_of_fitnessGradient_ne_zero`: away from singular strategies, for `s` differentiable at
  `(x, x)` and vanishing on the diagonal near `x`, `s(x, y)` and `s(y, x)` have opposite signs for
  `y ≠ x` near `x`.
* `exists_radius_neg_of_deriv_deriv_neg`: a function vanishing with its derivative at `x*` and
  with negative second derivative there is negative near `x*`.

## References

* S. A. H. Geritz, É. Kisdi, G. Meszéna and J. A. J. Metz, *Evolutionarily singular strategies and
  the adaptive growth and branching of the evolutionary tree*, Evolutionary Ecology **12** (1998),
  35–57, eqs. (5) and (9) and Table 1. https://doi.org/10.1023/a:1006554906681
* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15, Appendix B.
  https://doi.org/10.1007/s00285-022-01782-8
-/

@[expose] public section

namespace Domains.Biology.Ecology.SingularStrategyClassification

open Filter Topology
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
  (IsSingular fitnessGradient sxx syy)

private lemma exists_radius_pos_of_deriv_deriv_pos {f : ℝ → ℝ} {xs : ℝ}
    (hf0 : f xs = 0) (hf1 : deriv f xs = 0) (hf2 : 0 < deriv (deriv f) xs)
    (hc : ContinuousAt f xs) :
    ∃ δ > 0, ∀ z, 0 < |z - xs| → |z - xs| < δ → 0 < f z := by
  have hmin := isStrictLocalMin_of_deriv_deriv_pos hf2 hf1 hc
  simp only [IsStrictLocalMin, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ, hδ, hmin⟩ := hmin
  refine ⟨δ, hδ, fun z hz0 hzδ => ?_⟩
  have hne : z ≠ xs := fun heq => by simp [heq] at hz0
  have hlt := hmin (by rwa [Real.dist_eq]) (by simpa using hne)
  simpa [hf0] using hlt

/-- **Negativity near a zero with vanishing first and negative second derivative.** Let
`f : ℝ → ℝ` be continuous at `x*`, with `f(x*) = 0`, `f'(x*) = 0` and `f''(x*) < 0` (a derivative
that does not exist is read as `0`). Then there is `δ > 0` such that `f(z) < 0` for every `z` with
`0 < |z - x*| < δ`.

Source: derived here from the strict second-derivative test
`isStrictLocalMax_of_deriv_deriv_neg`. -/
public lemma exists_radius_neg_of_deriv_deriv_neg {f : ℝ → ℝ} {xs : ℝ}
    (hf0 : f xs = 0) (hf1 : deriv f xs = 0) (hf2 : deriv (deriv f) xs < 0)
    (hc : ContinuousAt f xs) :
    ∃ δ > 0, ∀ z, 0 < |z - xs| → |z - xs| < δ → f z < 0 := by
  have hmax := isStrictLocalMax_of_deriv_deriv_neg hf2 hf1 hc
  simp only [IsStrictLocalMax, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  obtain ⟨δ, hδ, hmax⟩ := hmax
  refine ⟨δ, hδ, fun z hz0 hzδ => ?_⟩
  have hne : z ≠ xs := fun heq => by simp [heq] at hz0
  have hlt := hmax (by rwa [Real.dist_eq]) (by simpa using hne)
  simpa [hf0] using hlt

private lemma deriv_resident_eq_zero {s : ℝ → ℝ → ℝ} {xs : ℝ} (h : IsSingular s xs) :
    deriv (fun x => s x xs) xs = 0 := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) :=
    h.contDiff.differentiable (by simp) (xs, xs)
  have hfst : HasDerivAt (fun x : ℝ => s x xs)
      (fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (1, 0)) xs :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, xs)) xs
      ((hasDerivAt_id xs).prodMk (hasDerivAt_const xs xs))
  have hsnd : HasDerivAt (fun y : ℝ => s xs y)
      (fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (0, 1)) xs :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (xs, y)) xs
      ((hasDerivAt_const xs xs).prodMk (hasDerivAt_id xs))
  have hdiag : HasDerivAt (fun t : ℝ => s t t)
      (fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (1, 1)) xs :=
    hdiff.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) xs
      ((hasDerivAt_id xs).prodMk (hasDerivAt_id xs))
  have hdiag0 : HasDerivAt (fun t : ℝ => s t t) 0 xs := by
    simpa only [h.diag] using hasDerivAt_const xs (0 : ℝ)
  have h11 : fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (1, 1) = 0 :=
    hdiag.unique hdiag0
  have h01 : fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (xs, xs) (0, 1) = 0 := by
    rw [← hsnd.deriv]
    exact h.gradient_eq_zero
  have hsplit : ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (1 : ℝ)) - ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hfst.deriv, hsplit, map_sub, h11, h01, sub_zero]

/-- **ESS-stability and local invadability** (Geritz et al. 1998, eq. (5)). For an invasion fitness
`s : ℝ → ℝ → ℝ` with singular strategy `xs : ℝ` (`IsSingular s xs`, i.e., `s` is `C²`, `s x x = 0`
for all `x`, and `fitnessGradient s xs = 0`):
- if `syy s xs xs < 0`, there exists `δ > 0` such that `s xs y < 0` for every `y : ℝ` with
  `0 < |y - xs|` and `|y - xs| < δ`;
- if `0 < syy s xs xs`, there exists `δ > 0` such that `0 < s xs y` for every `y : ℝ` with
  `0 < |y - xs|` and `|y - xs| < δ`.

Source: Geritz et al. (1998), eq. (5). -/
public theorem uninvadable_of_syy_neg_and_invadable_of_syy_pos {s : ℝ → ℝ → ℝ} {xs : ℝ}
    (h : IsSingular s xs) :
    (syy s xs xs < 0 → ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → s xs y < 0) ∧
      (0 < syy s xs xs → ∃ δ > 0, ∀ y, 0 < |y - xs| → |y - xs| < δ → 0 < s xs y) := by
  have hc : ContinuousAt (fun y : ℝ => s xs y) xs :=
    ((h.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).continuous.continuousAt
  exact ⟨fun hyy => exists_radius_neg_of_deriv_deriv_neg (h.diag xs) h.gradient_eq_zero hyy hc,
    fun hyy => exists_radius_pos_of_deriv_deriv_pos (h.diag xs) h.gradient_eq_zero hyy hc⟩

/-- **Invasion potential** (Geritz et al. 1998, eq. (9)). For an invasion fitness `s : ℝ → ℝ → ℝ`
with singular strategy `xs : ℝ` (`IsSingular s xs`, i.e., `s` is `C²`, `s x x = 0` for all `x`, and
`fitnessGradient s xs = 0`), if `0 < sxx s xs xs`, then there exists `δ > 0` such that `0 < s x xs`
for every resident `x : ℝ` with `0 < |x - xs|` and `|x - xs| < δ`.

Source: Geritz et al. (1998), eq. (9). -/
public theorem invades_nearby_residents {s : ℝ → ℝ → ℝ} {xs : ℝ}
    (h : IsSingular s xs) (hxx : 0 < sxx s xs xs) :
    ∃ δ > 0, ∀ x, 0 < |x - xs| → |x - xs| < δ → 0 < s x xs := by
  have hc : ContinuousAt (fun x : ℝ => s x xs) xs :=
    ((h.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)).continuous.continuousAt
  exact exists_radius_pos_of_deriv_deriv_pos (h.diag xs) (deriv_resident_eq_zero h) hxx hc

/-- **A nearby mutant that invades cannot be invaded back.** Let `s : ℝ → ℝ → ℝ` be an invasion
fitness, `s(x, y)` the per-capita growth rate of a rare mutant `y` in a resident population `x`,
that is differentiable at `(x, x)`, vanishes on the diagonal near `x` (`s(t, t) = 0` for `t` near
`x`) and has a nonzero selection gradient `∂s/∂y(x, x) ≠ 0`. Then there is `δ > 0` such that
`s(x, y) s(y, x) < 0` whenever `0 < |y - x| < δ`: a nearby mutant that invades the resident cannot
be invaded by it.

Source: derived here. Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access
version (PMC9309463), Appendix B, eqs. (39)–(40), argue this way for the invasion fitnesses of a
host–pathogen model. -/
public theorem mul_neg_of_fitnessGradient_ne_zero {s : ℝ → ℝ → ℝ} {x : ℝ}
    (hs : DifferentiableAt ℝ (fun p : ℝ × ℝ => s p.1 p.2) (x, x))
    (hdiag : ∀ᶠ t in 𝓝 x, s t t = 0) (hD : fitnessGradient s x ≠ 0) :
    ∃ δ > 0, ∀ y, 0 < |y - x| → |y - x| < δ → s x y * s y x < 0 := by
  have hF := hs.hasFDerivAt
  set L := fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (x, x)
  have hy : HasDerivAt (fun y => s x y) (L (0, 1)) x :=
    hF.comp_hasDerivAt (f := fun y : ℝ => (x, y)) x
      ((hasDerivAt_const x x).prodMk (hasDerivAt_id x))
  have hr : HasDerivAt (fun t => s t x) (L (1, 0)) x :=
    hF.comp_hasDerivAt (f := fun t : ℝ => (t, x)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x x))
  have hd : HasDerivAt (fun t => s t t) (L (1, 1)) x :=
    hF.comp_hasDerivAt (f := fun t : ℝ => (t, t)) x ((hasDerivAt_id x).prodMk (hasDerivAt_id x))
  have hd0 : HasDerivAt (fun t => s t t) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hdiag.mono fun t ht => ht)
  have h11 : L (1, 1) = 0 := hd.unique hd0
  have hsplit : L (1, 0) = -L (0, 1) := by
    have e : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
    rw [e, map_add] at h11
    linarith
  have hD' : L (0, 1) ≠ 0 := by
    have : fitnessGradient s x = L (0, 1) := hy.deriv
    rwa [this] at hD
  have hsx : s x x = 0 := hdiag.self_of_nhds
  have hneg : L (0, 1) * L (1, 0) < 0 := by
    rw [hsplit]
    have := pow_pos (abs_pos.2 hD') 2
    rw [sq_abs] at this
    nlinarith
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hy).mul (hasDerivAt_iff_tendsto_slope.1 hr)
  have hev := hlim.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ'⟩ := hev
  refine ⟨δ, hδ, fun y hy0 hyδ => ?_⟩
  have hne : y ≠ x := fun h => by simp [h] at hy0
  have h1 := hδ' (by rwa [Real.dist_eq]) hne
  simp only [slope_def_field, hsx, sub_zero] at h1
  have hyx : y - x ≠ 0 := sub_ne_zero.2 hne
  have e : s x y * s y x = s x y / (y - x) * (s y x / (y - x)) * (y - x) ^ 2 := by
    field_simp
  rw [e]
  exact mul_neg_of_neg_of_pos h1 (by positivity)

end Domains.Biology.Ecology.SingularStrategyClassification
