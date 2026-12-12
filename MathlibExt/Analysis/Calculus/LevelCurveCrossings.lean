/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Crossing signs on a regular planar level curve

A regular velocity tangent to a regular level set fixes a continuous choice of normal
orientation. Thus the Jacobian sign at a transverse crossing differs from the sign of the
restricted derivative by a factor of constant sign, even when the curve is not a graph.
-/

@[expose] public noncomputable section

open Set Filter Topology
open MathlibExt.Analysis.Calculus

namespace PlanarLevelCurve

/-- The coordinate determinant of the derivatives of two real functions on the real plane at `z`:
`fₓ gᵧ − fᵧ gₓ`, using the Fréchet derivative (zero when the derivative does not exist).

Sources: W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., Chapter 9. -/
def jacobian (f g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (1, 0) * fderiv ℝ g z (0, 1) - fderiv ℝ f z (0, 1) * fderiv ℝ g z (1, 0)

private theorem expand (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  calc
    L v = L (v.1 • (1, 0) + v.2 • (0, 1) : ℝ × ℝ) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private theorem same_sign {s : Set ℝ} (hs : IsPreconnected s) {h : ℝ → ℝ}
    (hc : ContinuousOn h s) (hn : ∀ t ∈ s, h t ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    0 < h x * h y := by
  have disjoint {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (hu' : h u < 0) (hv' : 0 < h v) : False := by
    obtain ⟨t, ht, he⟩ := hs.intermediate_value hu hv hc (show (0 : ℝ) ∈ Icc (h u) (h v) from
      ⟨hu'.le, hv'.le⟩)
    exact hn t ht he
  rcases lt_or_gt_of_ne (hn x hx) with h₁ | h₁ <;> rcases lt_or_gt_of_ne (hn y hy) with h₂ | h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  · exact (disjoint hx hy h₁ h₂).elim
  · exact (disjoint hy hx h₂ h₁).elim
  · exact mul_pos h₁ h₂

/-- If `a < b` are zeros of a function continuous on `(a,b)` with no intervening zero, and the
function has nonzero derivatives `A,B` at the respective endpoints, then `A * B < 0`.

Sources: derived here by the intermediate value theorem and the one-sided signs at a simple zero. -/
theorem mul_deriv_neg_of_consecutive_zeros {h : ℝ → ℝ} {a b A B : ℝ} (hab : a < b)
    (hc : ContinuousOn h (Ioo a b)) (ha : h a = 0) (hb : h b = 0)
    (hn : ∀ t ∈ Ioo a b, h t ≠ 0) (hA : HasDerivAt h A a) (hB : HasDerivAt h B b)
    (hna : A ≠ 0) (hnb : B ≠ 0) : A * B < 0 := by
  have impossible {k : ℝ → ℝ} (hk : ContinuousOn k (Ioo a b)) (hnk : ∀ t ∈ Ioo a b, k t ≠ 0)
      (hp : ∀ᶠ t in 𝓝[>] a, 0 < k t) (hm : ∀ᶠ t in 𝓝[<] b, k t < 0) : False := by
    obtain ⟨x, hpx, hx⟩ := (hp.and (Ioo_mem_nhdsGT hab : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b)).exists
    obtain ⟨y, hmy, hy⟩ := (hm.and (Ioo_mem_nhdsLT hab : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo a b)).exists
    exact (same_sign isPreconnected_Ioo hk hnk hx hy).not_gt (mul_neg_of_pos_of_neg hpx hmy)
  rcases lt_or_gt_of_ne hna with h₁ | h₁ <;> rcases lt_or_gt_of_ne hnb with h₂ | h₂
  · apply False.elim
    apply impossible hc.neg (fun t ht => neg_ne_zero.mpr (hn t ht))
    · simpa [ha] using (eventually_lt_of_hasDerivAt_neg hA h₁).1
    · simpa [hb] using (eventually_lt_of_hasDerivAt_neg hB h₂).2
  · exact mul_neg_of_neg_of_pos h₁ h₂
  · exact mul_neg_of_pos_of_neg h₁ h₂
  · apply False.elim
    apply impossible hc hn
    · simpa [ha] using (eventually_lt_of_hasDerivAt_pos hA h₁).1
    · simpa [hb] using (eventually_lt_of_hasDerivAt_pos hB h₂).2

private theorem speed_pos (v : ℝ × ℝ) (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := fun h => hv (Prod.ext hx h)
    positivity
  · positivity

private theorem normal_ne_zero (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (hL : L ≠ 0)
    (hv : v ≠ 0) (ht : L v = 0) : L (v.2, -v.1) ≠ 0 := by
  intro he
  rw [expand L v] at ht
  rw [expand L (v.2, -v.1)] at he
  dsimp only at he
  have hpos := (speed_pos v hv).ne'
  have hx : (v.1 ^ 2 + v.2 ^ 2) * L (1, 0) = 0 := by linear_combination v.1 * ht + v.2 * he
  have hy : (v.1 ^ 2 + v.2 ^ 2) * L (0, 1) = 0 := by linear_combination v.2 * ht - v.1 * he
  apply hL
  apply ContinuousLinearMap.ext
  intro w
  rw [expand L w, (mul_eq_zero.mp hx).resolve_left hpos, (mul_eq_zero.mp hy).resolve_left hpos]
  simp

private theorem normal_mul (f g : ℝ × ℝ → ℝ) (z v : ℝ × ℝ) (ht : fderiv ℝ f z v = 0) :
    (v.1 ^ 2 + v.2 ^ 2) * jacobian f g z =
      fderiv ℝ f z (v.2, -v.1) * fderiv ℝ g z v := by
  rw [expand _ v] at ht
  rw [jacobian, expand _ (v.2, -v.1), expand _ v]
  dsimp only
  linear_combination (fderiv ℝ g z (0, 1) * v.1 - fderiv ℝ g z (1, 0) * v.2) * ht

/-- Along a `C¹` planar parametrization `γ` with `f ∘ γ = 0`, let `a < b` be consecutive
zeros of `g ∘ γ`. Assume `f` and `g` are `C¹`, the velocity and `Df` are nowhere zero on `[a,b]`,
and the two endpoint Jacobians are nonzero. Then the endpoint Jacobians have opposite signs.
Global injectivity is unnecessary: the regular level set supplies the coorientation on this arc.

Sources: derived here for the regular-level case of C. Mian et al., *Dynamics of Two Species
with Density-Dependent Interactions and Application to Mutualism*, §3,
doi:10.1007/s11538-026-01724-1. -/
theorem jacobian_mul_neg_of_consecutive_zeros {f g : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hγ : ContDiff ℝ 1 γ) (hab : a < b)
    (hlevel : ∀ t, f (γ t) = 0) (hreg : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (hnorm : ∀ t ∈ Icc a b, fderiv ℝ f (γ t) ≠ 0) (ha : g (γ a) = 0) (hb : g (γ b) = 0)
    (hn : ∀ t ∈ Ioo a b, g (γ t) ≠ 0) (hta : jacobian f g (γ a) ≠ 0)
    (htb : jacobian f g (γ b) ≠ 0) : jacobian f g (γ a) * jacobian f g (γ b) < 0 := by
  let w := deriv γ
  let R := fun t => fderiv ℝ f (γ t) ((w t).2, -(w t).1)
  let D := fun t => fderiv ℝ g (γ t) (w t)
  have hw (t : ℝ) := ((hγ.differentiable one_ne_zero) t).hasDerivAt
  have tan (t : ℝ) : fderiv ℝ f (γ t) (w t) = 0 := by
    have e := (((hf.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hw t)).deriv
    rw [show f ∘ γ = fun _ => 0 from funext hlevel, deriv_const] at e
    exact e.symm
  have cR : Continuous R := (hf.continuous_fderiv_apply one_ne_zero).comp
    (hγ.continuous.prodMk (hγ.continuous_deriv_one.snd.prodMk hγ.continuous_deriv_one.fst.neg))
  have nz t (ht : t ∈ Icc a b) : R t ≠ 0 := normal_ne_zero _ _ (hnorm t ht) (hreg t ht) (tan t)
  have eqn t : ((w t).1 ^ 2 + (w t).2 ^ 2) * jacobian f g (γ t) = R t * D t :=
    normal_mul _ _ _ _ (tan t)
  have A := left_mem_Icc.mpr hab.le
  have B := right_mem_Icc.mpr hab.le
  have ds (t : ℝ) : HasDerivAt (g ∘ γ) (D t) t :=
    ((hg.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hw t)
  have nonzero {t : ℝ} (ht : t ∈ Icc a b) (h : jacobian f g (γ t) ≠ 0) : D t ≠ 0 := by
    intro he
    exact mul_ne_zero (speed_pos _ (hreg t ht)).ne' h (by rw [eqn, he, mul_zero])
  have hD := mul_deriv_neg_of_consecutive_zeros hab (hg.continuous.comp hγ.continuous).continuousOn
    ha hb hn (ds a) (ds b) (nonzero A hta) (nonzero B htb)
  have hR := same_sign isPreconnected_Icc cR.continuousOn nz A B
  have hneg := mul_neg_of_pos_of_neg hR hD
  rw [mul_mul_mul_comm (R a) (R b) (D a) (D b), ← eqn, ← eqn,
    mul_mul_mul_comm ((w a).1 ^ 2 + (w a).2 ^ 2)] at hneg
  exact (mul_neg_iff.mp hneg).resolve_right (fun h => h.1.not_gt
    (mul_pos (speed_pos _ (hreg a A)) (speed_pos _ (hreg b B)))) |>.2

end PlanarLevelCurve
