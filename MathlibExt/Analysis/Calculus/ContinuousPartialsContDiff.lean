/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Continuous partial derivatives and continuous differentiability

For a function on an open subset of $\mathbb{R}^n$, existence and continuity of all first-order
partial derivatives is equivalent to continuous differentiability. The partial derivative along
the $i$-th coordinate axis is the derivative along the standard basis vector $e_i$, that is,
`lineDeriv ℝ f x (Pi.single i 1)`.

The key step is pointwise: partial derivatives that exist near a point and are continuous at it
give a Fréchet derivative there, namely the linear map $h \mapsto \sum_i h_i\,\partial_i f(x)$.
The proof splits the increment $f(x+h)-f(x)$ into $n$ steps along the coordinate axes and
bounds each step by the mean value inequality.

## Main statements

* `MetaMathlibExt.hasFDerivAt_of_hasLineDerivAt_single`: continuous partial derivatives give a
  Fréchet derivative at a point.
* `MetaMathlibExt.contDiffOn_one_iff_lineDeriv_single`: a function on an open set is `C¹` if and
  only if its partial derivatives exist and are continuous there.
* `MetaMathlibExt.contDiffOn_one_iff_lineDeriv_single_apply`: the same criterion for maps into
  $\mathbb{R}^m$, stated with the partial derivatives of the components.

## References

* Jiří Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, version 6.3, 2026,
  Proposition 8.4.6, §8.4.2, https://www.jirka.org/ra/
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace MetaMathlibExt

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

-- The vector keeping the coordinates of `h` with index below `k`, and zero elsewhere.
private def truncCoord (k : ℕ) (h : Fin n → ℝ) : Fin n → ℝ :=
  fun j => if (j : ℕ) < k then h j else 0

private theorem truncCoord_zero (h : Fin n → ℝ) : truncCoord 0 h = 0 := by
  funext j
  simp [truncCoord]

private theorem truncCoord_n (h : Fin n → ℝ) : truncCoord n h = h := by
  funext j
  simp [truncCoord, j.isLt]

private theorem truncCoord_succ (h : Fin n → ℝ) (i : Fin n) :
    truncCoord ((i : ℕ) + 1) h = truncCoord i h + h i • Pi.single i (1 : ℝ) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [truncCoord]
  · have hne : (j : ℕ) ≠ i := fun h' => hji (Fin.ext h')
    simp only [truncCoord, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hji, ite_false,
      smul_eq_mul, mul_zero, add_zero]
    by_cases hlt : (j : ℕ) < i
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have : ¬ (j : ℕ) < (i : ℕ) + 1 := by omega
      simp [hlt, this]

private theorem norm_truncCoord_le (k : ℕ) (h : Fin n → ℝ) : ‖truncCoord k h‖ ≤ ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun j => ?_
  by_cases hj : (j : ℕ) < k
  · simpa [truncCoord, hj] using norm_le_pi_norm h j
  · simp [truncCoord, hj]

/-- **Continuous partial derivatives give a Fréchet derivative.** Let $F$ be a real normed
space, $f : \mathbb{R}^n \to F$ and $x \in \mathbb{R}^n$, and let $e_1, \dots, e_n$ be the
standard basis of $\mathbb{R}^n$. Suppose that for some vectors $g_i(y) \in F$ the following
hold: for every $y$ in a neighbourhood of $x$ and every $i$, the function
$t \mapsto f(y + t e_i)$ of one real variable has derivative $g_i(y)$ at $t = 0$ (that is, the
partial derivative $\partial_i f(y)$ exists and equals $g_i(y)$); and each $g_i$ is continuous
at $x$. Then $f$ is differentiable at $x$, and its derivative is the linear map
$h \mapsto \sum_{i} h_i\, g_i(x)$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §8.4.2, Proposition 8.4.6, p. 48, treats maps
from an open subset of $\mathbb R^n$ to $\mathbb R^m$. The pointwise version for an arbitrary
real normed target is proved here. -/
theorem hasFDerivAt_of_hasLineDerivAt_single {f : (Fin n → ℝ) → F}
    {g : Fin n → (Fin n → ℝ) → F} {x : Fin n → ℝ}
    (hd : ∀ᶠ y in 𝓝 x, ∀ i, HasLineDerivAt ℝ f (g i y) y (Pi.single i 1))
    (hc : ∀ i, ContinuousAt (g i) x) :
    HasFDerivAt f (∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (g i x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' : ℝ := ε / (n + 1) with hε'_def
  have hε' : 0 < ε' := by positivity
  -- a ball around `x` on which the partial derivatives exist and are `ε'`-close to `g i x`
  have hev : ∀ᶠ y in 𝓝 x,
      (∀ i, HasLineDerivAt ℝ f (g i y) y (Pi.single i 1)) ∧ ∀ i, ‖g i y - g i x‖ ≤ ε' := by
    refine hd.and (eventually_all.2 fun i => ?_)
    have := (hc i).eventually (closedBall_mem_nhds (g i x) hε')
    filter_upwards [this] with y hy
    simpa [dist_eq_norm] using hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ : 0 < r / 2 := by positivity
  filter_upwards [ball_mem_nhds (0 : Fin n → ℝ) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  -- each coordinate step changes `f` by `h i • g i x` up to `ε' * ‖h‖`
  have step : ∀ i : Fin n,
      ‖f (x + truncCoord ((i : ℕ) + 1) h) - f (x + truncCoord i h) - h i • g i x‖ ≤
        ε' * ‖h‖ := by
    intro i
    set z := x + truncCoord i h with hz
    set e : Fin n → ℝ := Pi.single i (1 : ℝ) with he
    have he_norm : ‖e‖ ≤ 1 := by simp [he, Pi.norm_single]
    let φ : ℝ → F := fun t => f (z + t • e) - t • g i x
    have hmem : ∀ t ∈ ball (0 : ℝ) (r / 2), dist (z + t • e) x < r := by
      intro t ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      have h1 : ‖truncCoord i h‖ ≤ ‖h‖ := norm_truncCoord_le _ _
      have h2 : ‖t • e‖ ≤ |t| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg t) he_norm
      calc dist (z + t • e) x = ‖truncCoord i h + t • e‖ := by
            rw [dist_eq_norm, hz]; congr 1; abel
        _ ≤ ‖truncCoord i h‖ + ‖t • e‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt (h1.trans hh.le) (h2.trans_lt ht)
        _ = r := by ring
    have hderiv : ∀ t ∈ ball (0 : ℝ) (r / 2),
        HasDerivWithinAt φ (g i (z + t • e) - g i x) (ball (0 : ℝ) (r / 2)) t := by
      intro t ht
      have hP := hball (hmem t ht)
      have hline : HasDerivAt (fun s : ℝ => f (z + t • e + s • e)) (g i (z + t • e)) 0 :=
        hP.1 i
      have hshift : HasDerivAt (fun s : ℝ => f (z + t • e + (s - t) • e)) (g i (z + t • e)) t :=
        HasDerivAt.comp_sub_const t t (by simpa using hline)
      have hfun : (fun s : ℝ => f (z + t • e + (s - t) • e)) = fun s => f (z + s • e) := by
        funext s
        congr 1
        rw [sub_smul]
        abel
      rw [hfun] at hshift
      have hlin : HasDerivAt (fun s : ℝ => s • g i x) (g i x) t := by
        simpa using (hasDerivAt_id t).smul_const (g i x)
      exact (hshift.sub hlin).hasDerivWithinAt
    have hbound : ∀ t ∈ ball (0 : ℝ) (r / 2), ‖g i (z + t • e) - g i x‖ ≤ ε' :=
      fun t ht => (hball (hmem t ht)).2 i
    have h0 : (0 : ℝ) ∈ ball (0 : ℝ) (r / 2) := mem_ball_self hδ
    have hhi : h i ∈ ball (0 : ℝ) (r / 2) := by
      rw [mem_ball_zero_iff]
      exact (norm_le_pi_norm h i).trans_lt hh
    have key := (convex_ball (0 : ℝ) (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound h0 hhi
    have hφ : φ (h i) - φ 0 =
        f (x + truncCoord ((i : ℕ) + 1) h) - f (x + truncCoord i h) - h i • g i x := by
      simp only [φ, zero_smul, add_zero, sub_zero, truncCoord_succ, hz, he]
      abel_nf
    rw [← hφ]
    calc ‖φ (h i) - φ 0‖ ≤ ε' * ‖h i - 0‖ := key
      _ ≤ ε' * ‖h‖ := by
        gcongr
        simpa using norm_le_pi_norm h i
  -- telescoping over the coordinates
  have htel : f (x + h) - f x - (∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (g i x)) h =
      ∑ i : Fin n,
        (f (x + truncCoord ((i : ℕ) + 1) h) - f (x + truncCoord i h) - h i • g i x) := by
    have hsum : ∑ i : Fin n, (f (x + truncCoord ((i : ℕ) + 1) h) - f (x + truncCoord i h)) =
        f (x + h) - f x := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => f (x + truncCoord (k + 1) h) - f (x + truncCoord k h)) n,
        Finset.sum_range_sub (fun k => f (x + truncCoord k h)) n, truncCoord_n, truncCoord_zero,
        add_zero]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  rw [htel]
  calc ‖∑ i : Fin n,
        (f (x + truncCoord ((i : ℕ) + 1) h) - f (x + truncCoord i h) - h i • g i x)‖
      ≤ ∑ i : Fin n,
        ‖f (x + truncCoord ((i : ℕ) + 1) h) - f (x + truncCoord i h) - h i • g i x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ε' * ‖h‖ := Finset.sum_le_sum fun i _ => step i
    _ = n * ε' * ‖h‖ := by simp [mul_assoc]
    _ ≤ ε * ‖h‖ := by
        gcongr
        rw [hε'_def, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith
/-- **Continuously differentiable maps are those with continuous partial derivatives.** Let $F$
be a real normed space, $U \subseteq \mathbb{R}^n$ an open set and $f : \mathbb{R}^n \to F$, and
let $e_1, \dots, e_n$ be the standard basis of $\mathbb{R}^n$. Then $f$ is continuously
differentiable on $U$ if and only if, for every $i$, the partial derivative $\partial_i f(x)$
(the derivative at $t = 0$ of $t \mapsto f(x + t e_i)$) exists at every $x \in U$ and
$x \mapsto \partial_i f(x)$ is continuous on $U$.

Source: Lebl, *Basic Analysis II*, v6.3, §8.4.2, Proposition 8.4.6, p. 48, states this for $F =
\mathbb{R}^m$, with the partial derivatives of the components; this form, for an arbitrary real
normed space $F$, is derived here. -/
theorem contDiffOn_one_iff_lineDeriv_single {f : (Fin n → ℝ) → F} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) :
    ContDiffOn ℝ 1 f U ↔ ∀ i : Fin n,
      (∀ x ∈ U, LineDifferentiableAt ℝ f x (Pi.single i 1)) ∧
        ContinuousOn (fun x => lineDeriv ℝ f x (Pi.single i 1)) U := by
  constructor
  · intro hf i
    have hdiff : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx =>
      (hf.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    refine ⟨fun x hx => (hdiff x hx).lineDifferentiableAt, ?_⟩
    refine ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := (Pi.single i (1 : ℝ) : Fin n → ℝ)))).congr ?_
    intro x hx
    exact (hdiff x hx).lineDeriv_eq_fderiv
  · intro h
    set g : Fin n → (Fin n → ℝ) → F := fun i x => lineDeriv ℝ f x (Pi.single i 1) with hg
    set L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] F := fun x =>
      ∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (g i x)
      with hL
    have hder : ∀ x ∈ U, HasFDerivAt f (L x) x := by
      intro x hx
      refine hasFDerivAt_of_hasLineDerivAt_single ?_ fun i => (h i).2.continuousAt (hU.mem_nhds hx)
      filter_upwards [hU.mem_nhds hx] with y hy i
      exact ((h i).1 y hy).hasLineDerivAt
    have hLc : ContinuousOn L U := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ) i)).continuous.comp_continuousOn
          (h i).2
    rw [← zero_add 1, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hLc.congr fun x hx => (hder x hx).fderiv

/-- **Continuous differentiability of maps into $\mathbb{R}^m$ through partial derivatives of the
components.** Let $U \subseteq \mathbb{R}^n$ be open and $f = (f_1, \dots, f_m) : \mathbb{R}^n \to
\mathbb{R}^m$, and let $e_1, \dots, e_n$ be the standard basis of $\mathbb{R}^n$. Then $f$ is
continuously differentiable on $U$ if and only if, for all $k$ and $j$, the partial derivative
$\frac{\partial f_k}{\partial x_j}(x)$ (the derivative at $t = 0$ of $t \mapsto f_k(x + t e_j)$)
exists at every $x \in U$ and $x \mapsto \frac{\partial f_k}{\partial x_j}(x)$ is continuous on
$U$.

Source: Lebl, *Basic Analysis II*, v6.3, §8.4.2, Proposition 8.4.6, p. 48. -/
theorem contDiffOn_one_iff_lineDeriv_single_apply {m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) :
    ContDiffOn ℝ 1 f U ↔ ∀ (k : Fin m) (j : Fin n),
      (∀ x ∈ U, LineDifferentiableAt ℝ (fun y => f y k) x (Pi.single j 1)) ∧
        ContinuousOn (fun x => lineDeriv ℝ (fun y => f y k) x (Pi.single j 1)) U := by
  rw [contDiffOn_pi]
  exact forall_congr' fun k => contDiffOn_one_iff_lineDeriv_single hU

end MetaMathlibExt
