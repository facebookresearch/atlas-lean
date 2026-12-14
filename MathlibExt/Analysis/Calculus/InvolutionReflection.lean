/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Reflection coordinates for decreasing involutions of the line -/

public section

open Function Filter Set
open scoped Topology NNReal

namespace Real

private lemma separation {f : ℝ → ℝ} (ha : Antitone f) (x y : ℝ) :
    dist (x - f x) (y - f y) = dist x y + dist (f x) (f y) := by
  wlog h : y ≤ x generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge h)
  have hf := ha h
  rw [Real.dist_eq, Real.dist_eq x y, Real.dist_eq (f x) (f y), abs_of_nonneg (by linarith),
    abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr hf)]; ring

/-- **Reflection coordinate for a decreasing real involution.** Suppose $f:\mathbb R\to\mathbb R$
is nonincreasing and $f(f(x))=x$ for every $x$. Then $h(x)=x-f(x)$ is an increasing bijection
onto $\mathbb R$ with $h(f(x))=-h(x)$, and its inverse is $1$-Lipschitz. Wherever $f$ has
derivative $d$ at $x$, the inverse of $h$ has derivative $1/(1-d)$ at $h(x)$.

Source: proved here. -/
theorem exists_involution_reflection_coordinate {f : ℝ → ℝ} (ha : Antitone f) (hi : Involutive f) :
    ∃ h : ℝ ≃o ℝ, (∀ x, h x = x - f x) ∧ Semiconj h f Neg.neg ∧ LipschitzWith 1 h.symm ∧
      ∀ x d, HasDerivAt f d x → HasDerivAt h.symm (1 - d)⁻¹ (h x) := by
  let g (x : ℝ) := x - f x
  have hneg : Continuous (fun x => -f x) := ha.neg.continuous_of_surjective fun y =>
    ⟨f (-y), by simp [hi (-y)]⟩
  have hg : Continuous g := by
    simpa only [g, sub_eq_add_neg, id_eq] using continuous_id.fun_add hneg
  have he : StrictMono g := by
    intro x y h; dsimp only [g]; linarith [ha h.le]
  have htop : Tendsto g atTop atTop := by
    rw [tendsto_atTop]; intro b
    filter_upwards [eventually_ge_atTop (max 0 (b + f 0))] with x hx
    have h₁ := ha ((le_max_left ..).trans hx); have h₂ := (le_max_right ..).trans hx
    dsimp [g]; linarith
  have hbot : Tendsto g atBot atBot := by
    rw [tendsto_atBot]; intro b
    filter_upwards [eventually_le_atBot (min 0 (b + f 0))] with x hx
    have h₁ := ha (hx.trans (min_le_left ..)); have h₂ := hx.trans (min_le_right ..)
    dsimp [g]; linarith
  let h := he.orderIsoOfSurjective g (hg.surjective htop hbot)
  have e (x : ℝ) : h x = x - f x := rfl
  refine ⟨h, e, fun x => by change f x - f (f x) = -(x - f x); rw [hi]; ring, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul; intro x y
    have H := separation ha (h.symm x) (h.symm y)
    rw [← e, ← e, h.apply_symm_apply, h.apply_symm_apply] at H
    simp only [NNReal.coe_one, one_mul]
    linarith [show 0 ≤ dist (f (h.symm x)) (f (h.symm y)) from dist_nonneg]
  · intro x d hd
    have dh : HasDerivAt h (1 - d) x := (hasDerivAt_id' x).fun_sub hd
    have hnp : d ≤ 0 := hd.deriv ▸ ha.deriv_nonpos
    apply HasDerivAt.of_local_left_inverse h.symm.continuous.continuousAt
      (by simpa only [h.symm_apply_apply] using dh) (by linarith)
    exact Eventually.of_forall h.apply_symm_apply

/-- **Sharp balanced Lipschitz bound for conjugacy to reflection.** Let $f$ be a nonincreasing
involution of the real line and $D>0$. The function $f$ is $D^2$-Lipschitz if and only if
there is an increasing bijection $h:\mathbb R\to\mathbb R$ with $h(f(x))=-h(x)$ for all $x$
such that both $h$ and its inverse are $D$-Lipschitz.

Source: proved here. -/
theorem lipschitz_involution_iff_reflection {f : ℝ → ℝ} (ha : Antitone f) (hi : Involutive f)
    {D : ℝ≥0} (hD : 0 < D) : LipschitzWith (D ^ 2) f ↔
      ∃ h : ℝ ≃o ℝ, Semiconj h f Neg.neg ∧ LipschitzWith D h ∧ LipschitzWith D h.symm := by
  have hpos : 0 < (D : ℝ) := hD
  constructor
  · intro H
    obtain ⟨g, eg, sg, -, -⟩ := exists_involution_reflection_coordinate ha hi
    let t : ℝ := D / (1 + (D : ℝ)^2)
    have ht : 0 < t := div_pos hpos (by positivity)
    let h := g.trans (OrderIso.mulLeft₀ t ht)
    have eh (x : ℝ) : h x = t * g x := rfl
    have e (x y : ℝ) : dist (h x) (h y) = t * (dist x y + dist (f x) (f y)) := by
      rw [eh, eh, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ht, ← Real.dist_eq, eg, eg,
        separation ha]
    have b (x y : ℝ) : dist (f x) (f y) ≤ (D : ℝ)^2 * dist x y := H.dist_le_mul x y
    refine ⟨h, fun x => by change t * g (f x) = -(t * g x); rw [sg x]; ring, ?_, ?_⟩
    · apply LipschitzWith.of_dist_le_mul; intro x y; rw [e]
      calc t * (dist x y + dist (f x) (f y)) ≤ t * (dist x y + D^2 * dist x y) := by
             gcongr; exact b x y
           _ = D * dist x y := by dsimp [t]; field_simp
    · apply LipschitzWith.of_dist_le_mul; intro x y
      obtain ⟨a,rfl⟩ := h.surjective x; obtain ⟨b',rfl⟩ := h.surjective y
      simp only [h.symm_apply_apply, e]
      have hb := b (f a) (f b')
      rw [hi a, hi b'] at hb
      have hlow : dist a b' / (D : ℝ)^2 ≤ dist (f a) (f b') :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc dist a b' = D * (t * (dist a b' + dist a b' / (D : ℝ)^2)) := by
             dsimp [t]; field_simp; ring
           _ ≤ _ := by gcongr
  · rintro ⟨h,s,hl,hr⟩; apply LipschitzWith.of_dist_le_mul; intro x y
    have H := hr.dist_le_mul (h (f x)) (h (f y))
    rw [h.symm_apply_apply, h.symm_apply_apply, s x, s y, dist_neg_neg] at H
    calc dist (f x) (f y) ≤ D * dist (h x) (h y) := H
         _ ≤ D * (D * dist x y) := mul_le_mul_of_nonneg_left (hl.dist_le_mul x y) hpos.le
         _ = _ := by push_cast; ring

end Real
