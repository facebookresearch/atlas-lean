/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Set ProbabilityTheory MeasureTheory

/-- **The centered Gaussian interval gives the exact cost of removing a horizontal cdf shift.**
Write $\Phi$ for the standard normal cdf, let $h\ge0$ and $K=2\Phi(h/2)-1$. The greatest
value of $\Phi(x+h)-\Phi(x)$ over real $x$ (the Gaussian mass of a window of width $h$) is
$K$. For every function $G:\mathbb R\to\mathbb R$ and every real $e$ (neither $G$ being a
cdf nor $e\ge0$ is assumed), if $\Phi(x-h)-e\le G(x)\le\Phi(x+h)+e$ for every real $x$, then
$|G(x)-\Phi(x)|\le K+e$ for every real $x$. The bound is sharp: every $c$ with
$|\Phi(x+h)-\Phi(x)|\le c$ for all $x$ satisfies $K\le c$. At zero slack the upper
translation $G(x)=\Phi(x+h)$ satisfies the hypothesis and $G(-h/2)-\Phi(-h/2)=K$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollaries 11.61–11.62 and the intervening Gaussian interval estimate,
p. 357. The book uses a density upper bound to remove a horizontal cdf shift. The exact largest
interval mass for each width and its attainment, together with the resulting deterministic cdf
comparison, are proved here; no Berry–Esseen theorem is reproved. -/
theorem gaussian_shift_window_cost (h : ℝ) (hh : 0 ≤ h) :
    let F := fun t : ℝ => cdf (gaussianReal 0 1) t
    let K := 2*F (h/2)-1
    IsGreatest {r | ∃ x : ℝ,r=F (x+h)-F x} K ∧
      (∀ (G : ℝ → ℝ) (e : ℝ), (∀ x,F (x-h)-e≤G x ∧ G x≤F (x+h)+e) →
        ∀ x, |G x-F x|≤K+e) ∧
      (∀ c : ℝ,(∀ x, |F (x+h)-F x|≤c) → K≤c) := by
  intro F K
  let W x := F (x+h)-F x
  have center : W (-(h/2))=K := by
    dsimp only [W,F,K]; rw [show -(h/2)+h=h/2 by ring,cdf_gaussianReal_neg]; ring
  have der x : HasDerivAt W (gaussianPDFReal 0 1 (x+h)-gaussianPDFReal 0 1 x) x := by
    simpa only [W, F, Function.comp_def, Pi.sub_def, id_eq, mul_one] using
      ((hasDerivAt_stdNormal_cdf (x+h)).comp x ((hasDerivAt_id x).add_const h)).sub
      (hasDerivAt_stdNormal_cdf x)
  have compare (x y : ℝ) (sq : x^2≤y^2) : gaussianPDFReal 0 1 y≤gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]; gcongr
  have left : MonotoneOn W (Iic (-(h/2))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · exact fun x _ => (der x).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(der x).deriv]; apply sub_nonneg.mpr; apply compare
      have z : x≤ -(h/2) := interior_subset hx; nlinarith only [mul_nonneg hh (sub_nonneg.mpr z)]
  have right : AntitoneOn W (Ici (-(h/2))) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x _ => (der x).continuousAt.continuousWithinAt
    · exact fun x _ => (der x).differentiableAt.differentiableWithinAt
    · intro x hx; rw [(der x).deriv]; apply sub_nonpos.mpr; apply compare
      have z : -(h/2)≤x := interior_subset hx; nlinarith only [mul_nonneg hh (sub_nonneg.mpr z)]
  have maxW x : W x≤K := by
    rw [← center]; rcases le_total x (-(h/2)) with l|r
    · exact left l le_rfl l
    · exact right le_rfl r r
  refine ⟨⟨⟨-(h/2),center.symm⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact maxW x
  · intro G e sand x; apply abs_le.mpr; have l := maxW (x-h); have r := maxW x
    dsimp only [W] at l r; rw [sub_add_cancel] at l
    constructor <;> linarith only [(sand x).1,(sand x).2,l,r]
  · intro c all; have e := all (-(h/2)); exact center ▸ (le_abs_self _).trans e

end MathlibExt.Complexity
