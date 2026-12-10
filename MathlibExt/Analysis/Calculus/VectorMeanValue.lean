/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Interior witnesses for vector-valued mean value inequalities

A scalar projection that norms the endpoint displacement lets one apply the scalar mean value
theorem without choosing coordinates in the target.
-/

public section

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Two-curve mean value inequality.** Let $a<b$. Suppose that $f$ takes values in a real
normed space and $g$ is real-valued, both are continuous on $[a,b]$, and they have derivatives
$v(t)$ and $w(t)$, respectively, for every $a<t<b$. At some $c$ strictly between $a$ and $b$,
$|w(c)|\,\|f(b)-f(a)\|\le |g(b)-g(a)|\,\|v(c)\|$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Lemma 8.4.1, p.
46, treats the identity scalar curve and a Euclidean target. The two-curve comparison is derived
here from its projection argument. -/
theorem exists_abs_mul_norm_sub_le_of_hasDerivAt {a b : ℝ} {f v : ℝ → E} {g w : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hv : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t) (hw : ∀ t ∈ Ioo a b, HasDerivAt g (w t) t) :
    ∃ c ∈ Ioo a b, |w c| * ‖f b - f a‖ ≤ |g b - g a| * ‖v c‖ := by
  obtain ⟨L, hL, hLf⟩ := exists_dual_vector'' ℝ (f b - f a)
  obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (L ∘ f) (L ∘ v) hab
    (L.continuous.comp_continuousOn hf)
    (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hv t ht)) g w hg hw
  change (g b - g a) * L (v c) = (L (f b) - L (f a)) * w c at heq
  rw [← map_sub, hLf, RCLike.ofReal_real_eq_id, id_eq] at heq
  refine ⟨c, hc, ?_⟩
  calc
    |w c| * ‖f b - f a‖ = |‖f b - f a‖ * w c| := by simp [abs_mul, mul_comm]
    _ = |g b - g a| * |L (v c)| := by rw [← heq, abs_mul]
    _ ≤ |g b - g a| * ‖v c‖ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa [Real.norm_eq_abs] using L.le_of_opNorm_le hL (v c)

/-- **Interior speed bound for a chord.** Let $a<b$ and let $f$ be a curve in a real normed
space, continuous on $[a,b]$ and having derivative $v(t)$ for every $a<t<b$. For some $c$ in
$(a,b)$ one has $\|f(b)-f(a)\|\le (b-a)\|v(c)\|$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, Lemma 8.4.1, p.
46, states the Euclidean case; the normed-space form is derived here. -/
theorem exists_norm_sub_le_mul_norm_of_hasDerivAt {a b : ℝ} {f v : ℝ → E} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hv : ∀ t ∈ Ioo a b, HasDerivAt f (v t) t) :
    ∃ c ∈ Ioo a b, ‖f b - f a‖ ≤ (b - a) * ‖v c‖ := by
  simpa [abs_of_pos (sub_pos.mpr hab)] using
    exists_abs_mul_norm_sub_le_of_hasDerivAt (g := id) (w := fun _ => 1) hab hf continuousOn_id
      hv (fun t _ => hasDerivAt_id t)

/-- **Directional mean value inequality on a segment.** Let $x,y$ belong to a real normed space,
and let $f$ take values in another real normed space. Suppose $f$ is continuous on the closed
segment from $x$ to $y$ and has Fréchet derivative $A(z)$ at each point of its open segment.
There exists $0<t<1$ such that, writing $z=(1-t)x+ty$, one has
$\|f(y)-f(x)\|\le\|A(z)(y-x)\|$. When $x=y$, both segments mean the singleton $\{x\}$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.4, proof of
Proposition 8.4.2, p. 46. The normed-space conclusion is derived here from its segment argument. -/
theorem exists_norm_sub_le_norm_fderiv_apply_lineMap {x y : E} {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f (segment ℝ x y))
    (hA : ∀ z ∈ openSegment ℝ x y, HasFDerivAt f (A z) z) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ‖f y - f x‖ ≤ ‖A (AffineMap.lineMap x y t) (y - x)‖ := by
  let γ := (AffineMap.lineMap x y : ℝ → E)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun _ =>
    AffineMap.hasDerivAt_lineMap.continuousAt
  have hc : ContinuousOn (f ∘ γ) (Icc 0 1) :=
    hf.comp hγ.continuousOn (fun t ht => lineMap_mem_segment ℝ x y ht)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt (f ∘ γ) (A (γ t) (y - x)) t :=
    (hA _ (lineMap_mem_openSegment ℝ x y ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  simpa [γ] using exists_norm_sub_le_mul_norm_of_hasDerivAt zero_lt_one hc hd
