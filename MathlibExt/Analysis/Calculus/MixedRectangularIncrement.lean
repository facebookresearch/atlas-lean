/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mixed second derivatives from four function values

Apply the one-dimensional mean value theorem twice to the alternating sum at the corners of a
parallelogram. Independent nonzero steps in its two directions may approach zero at unrelated
rates: division by their product recovers the mixed derivative.
-/

public section

open Set Filter Metric
open scoped Topology

namespace MixedRectangularIncrement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {f : E → ℝ} {x : E}

private abbrev rect (x u v : E) (h k s t : ℝ) := x + s • (h • u) + t • (k • v)

private theorem unit_mvt {g d : ℝ → ℝ} (hg : ∀ s ∈ Icc 0 1, HasDerivAt g (d s) s) :
    ∃ s ∈ Ioo 0 1, g 1 - g 0 = d s := by
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg s (Ioo_subset_Icc_self hs))
  exact ⟨s, hs, by simpa only [sub_zero, div_one] using he.symm⟩

/-- **Mixed mean value formula at the four corners of a parallelogram.**
Let $f$ be real-valued and $C^2$ on an open set in a real normed space. If the parallelogram
$x+shu+tkv$, $0\le s,t\le1$, is contained in that set, its alternating corner increment equals
$hk$ times the derivative in direction $v$ of the $u$-directional derivative, evaluated at a
point $x+shu+tkv$ with $0<s,t<1$. Directions may coincide and steps may have either sign.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Proposition
8.6.2 (p. 60), proof on p. 61: two mean value arguments give the intermediate-point identity for
the four-corner quotient with positive coordinate steps. Exercise 8.6.1, p. 62, asks for the
value-only formula. The extension to signed steps and arbitrary directions in a real normed space
is derived here. -/
theorem exists_mixed_increment_point (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (u v : E)
    (h k : ℝ) (hr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, x + s • (h • u) + t • (k • v) ∈ U) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      f (x + h • u + k • v) - f (x + h • u) - f (x + k • v) + f x =
      h * k * fderiv ℝ (fun q => fderiv ℝ f q u) (x + s • (h • u) + t • (k • v)) v := by
  let R := rect x u v h k
  let A := fun q => fderiv ℝ f q u
  have hA : ContDiffOn ℝ 1 A U := (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hR₁ (s t : ℝ) : HasDerivAt (fun a => R a t) (h • u) s := by
    simpa [R, rect] using
      (((hasDerivAt_id' s).smul_const (h • u)).const_add x).add_const (t • (k • v))
  have hR₂ (s t : ℝ) : HasDerivAt (R s) (k • v) t := by
    simpa [R, rect] using ((hasDerivAt_id' t).smul_const (k • v)).const_add (x + s • (h • u))
  have hx₁ (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun a => f (R a t)) (h * A (R s t)) s := by
    have H := (hf.differentiableOn (by decide) _ (hr s hs t ht)).differentiableAt
      (hU.mem_nhds (hr s hs t ht))
    simpa [Function.comp_def, A] using H.hasFDerivAt.comp_hasDerivAt s (hR₁ s t)
  obtain ⟨s, hs, H⟩ := unit_mvt (fun a ha =>
    (hx₁ a 1 ha (by norm_num)).sub (hx₁ a 0 ha (by norm_num)))
  have hx₂ (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun b => A (R s b)) (k * fderiv ℝ A (R s t) v) t := by
    have hm := hr s (Ioo_subset_Icc_self hs) t ht
    have hd := (hA.differentiableOn one_ne_zero _ hm).differentiableAt (hU.mem_nhds hm)
    simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t (hR₂ s t)
  obtain ⟨t, ht, H'⟩ := unit_mvt hx₂
  refine ⟨s, hs, t, ht, ?_⟩
  simp only [Pi.sub_apply, R, rect, one_smul, zero_smul, add_zero] at H H'
  change _ = h * k * fderiv ℝ A _ v
  linear_combination H + h * H'

private theorem eventually_rect_mem (u v : E) {S : Set E} (hS : S ∈ 𝓝 x) :
    ∀ᶠ d : ℝ × ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      rect x u v d.1 d.2 s t ∈ S := by
  obtain ⟨δ, hδ, hin⟩ := Metric.mem_nhds_iff.mp hS
  have hC : Continuous (fun d : ℝ × ℝ => ‖d.1‖ * ‖u‖ + ‖d.2‖ * ‖v‖) := by fun_prop
  filter_upwards [hC.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : ℝ × ℝ).1‖ * ‖u‖ + ‖(0 : ℝ × ℝ).2‖ * ‖v‖ < δ by simpa)] with d hd
  intro s hs t ht
  apply hin
  rw [mem_ball, dist_eq_norm]
  have hnorm (a b : ℝ) (w : E) (ha : a ∈ Icc 0 1) : ‖a • (b • w)‖ ≤ ‖b‖ * ‖w‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1]
    exact mul_le_of_le_one_left (by positivity) ha.2
  calc ‖rect x u v d.1 d.2 s t - x‖ = ‖s • (d.1 • u) + t • (d.2 • v)‖ := by
         congr 1; unfold rect; abel
       _ ≤ _ := norm_add_le _ _
       _ < δ := (add_le_add (hnorm _ _ _ hs) (hnorm _ _ _ ht)).trans_lt hd

/-- **Two independent step sizes recover the mixed directional derivative.**
For a real-valued $C^2$ function on an open set, fix a point $x$ of that set and directions
$u,v$. The alternating sum at $x,x+hu,x+kv,x+hu+kv$, divided by $hk$, tends to the derivative
in direction $v$ of $Df(\cdot)u$ at $x$ as $(h,k)\to(0,0)$ through pairs with $hk\ne0$.
There is no bound on the ratio of the two step sizes.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, proof of
Proposition 8.6.2, p. 61, takes the joint limit of the four-corner quotient for independently
varying positive coordinate steps; Exercise 8.6.1, p. 62, asks for the value-only formula.
Signed steps and arbitrary directions in a real normed space are derived here. -/
theorem tendsto_mixed_increment (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) (u v : E) :
    Tendsto (fun d : ℝ × ℝ => (f (x + d.1 • u + d.2 • v) - f (x + d.1 • u) - f (x + d.2 • v) +
      f x) / (d.1 * d.2)) (𝓝[{d : ℝ × ℝ | d.1 * d.2 ≠ 0}] 0)
      (𝓝 (fderiv ℝ (fun q => fderiv ℝ f q u) x v)) := by
  let A := fun q => fderiv ℝ f q u
  let D := fun q => fderiv ℝ A q v
  have hA : ContDiffOn ℝ 1 A U := (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hD : ContDiffOn ℝ 0 D U := (hA.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : U ∩ D ⁻¹' ball (D x) ε ∈ 𝓝 x := inter_mem (hU.mem_nhds hx)
    ((hD.continuousOn.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds _ hε))
  filter_upwards [(eventually_rect_mem u v hm).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d H hd
  have hd' : d.1 * d.2 ≠ 0 := hd
  obtain ⟨s, hs, t, ht, heq⟩ := exists_mixed_increment_point hU hf u v d.1 d.2
    (fun a ha b hb => (H a ha b hb).1)
  rw [heq, mul_div_cancel_left₀ _ hd']
  exact (H s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)).2

/-- **Four sampled values recover the mixed second coordinate partial.**
Let $f$ be $C^2$ on an open subset of $\mathbb R^n$, let $x$ be in that set, and let $i,j$ be
coordinate indices, possibly equal. Subtract the two single-coordinate increments from the
increment using both steps, then divide by their product. As the two nonzero steps vanish,
this quotient tends to $\partial_j(\partial_i f)(x)$.

Source: Finding this value-only formula is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise 8.6.1, p. 62. The proof
of Proposition 8.6.2, p. 61, gives the four-corner quotient and its limit for independent positive
coordinate steps. The extension to signed steps is derived here. -/
theorem tendsto_coordinate_quotient {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    {x : Fin n → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) (i j : Fin n) :
    let u : Fin n → ℝ := Pi.single i (1 : ℝ)
    let v : Fin n → ℝ := Pi.single j (1 : ℝ)
    Tendsto (fun d : ℝ × ℝ => (f (x + d.1 • u + d.2 • v) - f (x + d.1 • u) - f (x + d.2 • v) +
      f x) / (d.1 * d.2)) (𝓝[{d : ℝ × ℝ | d.1 * d.2 ≠ 0}] 0)
      (𝓝 (lineDeriv ℝ (fun q => lineDeriv ℝ f q u) x v)) := by
  let u : Fin n → ℝ := Pi.single i (1 : ℝ)
  let v : Fin n → ℝ := Pi.single j (1 : ℝ)
  let A := fun q => fderiv ℝ f q u
  have hA : ContDiffOn ℝ 1 A U := (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have H : (fun q => lineDeriv ℝ f q u) =ᶠ[𝓝 x] A := by
    filter_upwards [hU.mem_nhds hx] with q hq
    exact ((hf.differentiableOn (by decide) _ hq).differentiableAt
      (hU.mem_nhds hq)).lineDeriv_eq_fderiv
  have ha := (hA.differentiableOn one_ne_zero _ hx).differentiableAt (hU.mem_nhds hx)
  have hD : lineDeriv ℝ (fun q => lineDeriv ℝ f q u) x v = fderiv ℝ A x v := by
    apply Eq.trans (DifferentiableAt.lineDeriv_eq_fderiv (ha.congr_of_eventuallyEq H))
    rw [H.fderiv_eq]
  simpa only [u, v, A, hD] using tendsto_mixed_increment hU hf hx u v

end MixedRectangularIncrement
