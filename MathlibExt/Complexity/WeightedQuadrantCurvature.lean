/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open ProbabilityTheory Real Filter Set
open scoped Topology

private lemma quantDeriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let μ := gaussianReal 0 1
    HasDerivAt (cdfQuantile μ) (gaussianPDFReal 0 1 (cdfQuantile μ p))⁻¹ p := by
  intro μ; let Q := cdfQuantile μ; let F := fun x : ℝ => cdf μ x
  have inv {v : ℝ} (hv : v∈Ioo (0 : ℝ) 1) : F (Q v)=v :=
    cdf_cdfQuantile_eq_of_continuous μ (continuous_cdf_gaussianReal 0 one_ne_zero) hv
  have inc : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
  have interior : ∀ᶠ t in 𝓝 p,t∈Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hp
  have cont : ContinuousAt Q p := by
    apply tendsto_order.mpr; constructor
    · intro y hy; have lt := inc hy; rw [inv hp] at lt
      filter_upwards [interior,lt_mem_nhds lt] with v hv h; apply inc.lt_iff_lt.mp; rwa [inv hv]
    · intro y hy; have lt := inc hy; rw [inv hp] at lt
      filter_upwards [interior,gt_mem_nhds lt] with v hv h; apply inc.lt_iff_lt.mp; rwa [inv hv]
  exact HasDerivAt.of_local_left_inverse cont (hasDerivAt_stdNormal_cdf (Q p))
    (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (interior.mono fun v hv => inv hv)

/-- **The correlation-weighted derivative matrix of the Gaussian quadrant slopes is rank one.**
Write $F, Q, g$ for the standard normal CDF, quantile and density. Let $0 < r < 1$, put
$s = \sqrt{1-r^2}$, and let $u, v$ be interior probabilities, $0 < u < 1$ and $0 < v < 1$.
Consider the two conditional-CDF formulas $a(p,q) = F((Q(q) - rQ(p))/s)$ and
$b(p,q) = F((Q(p) - rQ(q))/s)$ in marginal-probability coordinates. Put
$m = g((Q(v) - rQ(u))/s)/(s\,g(Q(v)))$ and $h = g(Q(v))/g(Q(u))$. Then at $(u,v)$ the partial
derivatives are $\partial_p a = -rmh$, $\partial_q a = m$, $\partial_q b = -rm/h$ and
$\partial_p b = m$, so the two mixed derivatives share the coefficient $m$, and $m > 0$. For all
real $x, y$, the weighted form $-rmh\,x^2 + 2rm\,xy - (rm/h)\,y^2$ equals $-(rm/h)(hx - y)^2$,
and it vanishes exactly when $y = hx$. These are derivatives of the two formulas $a$ and $b$, not
of the quadrant probability itself: the identification of $a$ and $b$ with the first partial
derivatives of the quadrant probability is not proved or assumed here.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.28(a–d), p. 376, which asks for second partials and
correlation-weighted concavity of the Gaussian quadrant probability; parts (a–b) there cover
every correlation in $(-1,1)$. This theorem is a supporting result for $0 < r < 1$ only.
Starting with the two explicit conditional CDF slopes from Exercise 11.19(d), p. 374, their
derivatives in marginal-probability coordinates, the rank-one negative quadratic form and its
exact null direction are derived here. The integral-to-first-derivative identity is not
reproved. -/
theorem weighted_quadrant_curvature {r u v : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    let μ := gaussianReal 0 1
    let Q := cdfQuantile μ
    let g := gaussianPDFReal 0 1
    let s := sqrt (1-r^2)
    let A := fun p q => cdf μ ((Q q-r*Q p)/s)
    let m := g ((Q v-r*Q u)/s)/(s*g (Q v))
    let h := g (Q v)/g (Q u)
    HasDerivAt (fun p => A p v) (-r*m*h) u ∧ HasDerivAt (A u) m v ∧
      HasDerivAt (fun q => A q u) (-r*m/h) v ∧ HasDerivAt (A v) m u ∧ 0<m ∧
      ∀ x y : ℝ, (-r*m*h)*x^2+2*r*m*x*y+(-r*m/h)*y^2 = -(r*m/h)*(h*x-y)^2 ∧
        (-(r*m/h)*(h*x-y)^2=0 ↔ y=h*x) := by
  intro μ Q g s A m h
  have sv : 0<1-r^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hr.2) (show 0<1+r by linarith [hr.1])]
  have sp : 0<s := sqrt_pos.mpr sv
  have gp (x : ℝ) : 0<g x := gaussianPDFReal_pos _ _ _ one_ne_zero
  have mp : 0<m := div_pos (gp _) (mul_pos sp (gp _)); have hp : 0<h := div_pos (gp _) (gp _)
  have balance (x y : ℝ) : g ((y-r*x)/s)*g x = g ((x-r*y)/s)*g y := by
    have sq : s^2=1-r^2 := sq_sqrt sv.le
    have e : -(((y-r*x)/s)^2/2) + -(x^2/2) = -(((x-r*y)/s)^2/2) + -(y^2/2) := by
      field_simp [sp.ne']
      nlinarith only [congrArg (fun t : ℝ => t*x^2) sq,congrArg (fun t : ℝ => t*y^2) sq]
    have pdf t : g t=(sqrt (2*π))⁻¹*exp (-(t^2/2)) := by simp [g,gaussianPDFReal,neg_div]
    have expE := congrArg exp e; simp only [exp_add] at expE
    simp_rw [pdf]; linear_combination (sqrt (2*π))⁻¹^2 * expE
  have mixed : g ((Q u-r*Q v)/s)/(s*g (Q u))=m := by
    dsimp only [m]; field_simp [sp.ne',(gp _).ne']
    simpa only [mul_comm] using balance (Q v) (Q u)
  have qp {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) : HasDerivAt Q ((g (Q t))⁻¹) t := quantDeriv ht
  have same p q (ht : p∈Ioo (0 : ℝ) 1) := (hasDerivAt_stdNormal_cdf ((Q q-r*Q p)/s)).comp p
    ((((qp ht).const_mul r).const_sub (Q q)).div_const s)
  have swap p q (ht : q∈Ioo (0 : ℝ) 1) := (hasDerivAt_stdNormal_cdf ((Q q-r*Q p)/s)).comp q
    (((qp ht).sub_const (r*Q p)).div_const s)
  refine ⟨(same u v hu).congr_deriv ?_,(swap u v hv).congr_deriv ?_,(same v u hv).congr_deriv ?_,
    (swap v u hu).congr_deriv ?_,mp,?_⟩
  · change g _*_ = _; dsimp only [m,h]; field_simp [sp.ne',(gp _).ne']
  · dsimp [m,g]; ring
  · rw [← mixed]; dsimp [h]; change g _*_ = _; field_simp [(gp _).ne',sp.ne']
  · rw [← mixed]; change g _*_ = _; ring
  · intro x y; constructor
    · field_simp [hp.ne']; ring
    · have nz : -(r*m/h)≠0 := neg_ne_zero.mpr (div_ne_zero (mul_pos hr.1 mp).ne' hp.ne')
      rw [mul_eq_zero,or_iff_right nz,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero,eq_comm]

end MathlibExt.Complexity
