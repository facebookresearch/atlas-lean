/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Between consecutive critical points

A nonvanishing derivative cannot change sign on an interval, even when it is not continuous.
For a polynomial, the gap between consecutive critical points therefore contains at most one
root. The endpoint values determine whether such a root exists.
-/

public section

open Set

namespace Real

/-- **A nonvanishing derivative positive at one point is positive throughout an interval.**
Suppose $f$ is differentiable on $(a,b)$, its derivative is nonzero there, and $f'(c)>0$ for
some $c\in(a,b)$. Then $f'(x)>0$ at every $x\in(a,b)$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.7, p. 169. -/
theorem deriv_pos_on_Ioo_of_nonvanishing {a b : ℝ} {f : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) (hn : ∀ x ∈ Ioo a b, deriv f x ≠ 0)
    (hp : ∃ c ∈ Ioo a b, 0 < deriv f c) : ∀ x ∈ Ioo a b, 0 < deriv f x := by
  obtain ⟨c, hc, hpos⟩ := hp
  have him := (inferInstance : (Ioo a b).OrdConnected).image_deriv hd
  intro x hx
  by_contra! h
  have hzero : 0 ∈ deriv f '' Ioo a b := him.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hc)
    ⟨h, hpos.le⟩
  obtain ⟨z, hz, he⟩ := hzero
  exact hn z hz he

/-- **A nonvanishing interior derivative forces strict monotonicity up to the endpoints.**
Let $f$ be continuous on $[a,b]$, differentiable on $(a,b)$, and have nonzero derivative
throughout $(a,b)$. On $[a,b]$ it is either strictly increasing or strictly decreasing.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.7, p. 169; strict monotonicity on the closed interval is derived here. -/
theorem strictMonoOn_or_strictAntiOn_Icc_of_deriv_nonvanishing {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hn : ∀ x ∈ Ioo a b, deriv f x ≠ 0) : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  by_cases hp : ∃ c ∈ Ioo a b, 0 < deriv f c
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    simpa only [interior_Icc] using deriv_pos_on_Ioo_of_nonvanishing hd hn hp
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hc
    rw [interior_Icc]
    exact fun x hx => lt_of_le_of_ne (le_of_not_gt (fun h => hp ⟨x, hx, h⟩)) (hn x hx)

end Real

namespace Polynomial

variable {p : ℝ[X]} {a b : {x : ℝ // p.derivative.IsRoot x}}

private theorem critical_gap_mono (hab : a ⋖ b) :
    StrictMonoOn p.eval (Icc (a : ℝ) b) ∨ StrictAntiOn p.eval (Icc (a : ℝ) b) := by
  apply Real.strictMonoOn_or_strictAntiOn_Icc_of_deriv_nonvanishing p.continuousOn
    (fun x _ => (p.hasDerivAt x).differentiableAt)
  intro x hx hzero
  rw [p.deriv] at hzero
  exact hab.2 (c := ⟨x, hzero⟩) hx.1 hx.2

/-- **At most one real polynomial root lies between consecutive derivative roots.**
Let $a<b$ be real roots of $p'$ with no root of $p'$ strictly between them. Then the open
interval $(a,b)$ contains at most one distinct real root of $p$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.11, p. 170. -/
theorem subsingleton_roots_between_consecutive_critical_points (hab : a ⋖ b) :
    {x : ℝ | x ∈ Ioo (a : ℝ) b ∧ p.IsRoot x}.Subsingleton := by
  have hi : InjOn p.eval (Icc (a : ℝ) b) := (critical_gap_mono hab).elim
    StrictMonoOn.injOn StrictAntiOn.injOn
  rintro x ⟨hx, hpx⟩ y ⟨hy, hpy⟩
  exact hi (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (hpx.trans hpy.symm)

/-- **Endpoint signs decide whether a gap between critical points contains a root.**
Let $a<b$ be consecutive real roots of the derivative of a real polynomial $p$. There is
exactly one real root of $p$ in $(a,b)$ if and only if $p(a)p(b)<0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.11, p. 170, asks for at most one root; the sign criterion for existence is
derived here. -/
theorem existsUnique_root_between_critical_points_iff (hab : a ⋖ b) :
    (∃! x : ℝ, x ∈ Ioo (a : ℝ) b ∧ p.IsRoot x) ↔ p.eval (a : ℝ) * p.eval (b : ℝ) < 0 := by
  have hle : (a : ℝ) ≤ b := hab.1.le
  constructor
  · rintro ⟨x, ⟨hx, hpx⟩, _⟩
    have hmem := Ioo_subset_Icc_self hx
    change p.eval x = 0 at hpx
    rcases critical_gap_mono hab with hm | hm
    · exact mul_neg_of_neg_of_pos (hpx ▸ hm (left_mem_Icc.mpr hle) hmem hx.1)
        (hpx ▸ hm hmem (right_mem_Icc.mpr hle) hx.2)
    · exact mul_neg_of_pos_of_neg (hpx ▸ hm (left_mem_Icc.mpr hle) hmem hx.1)
        (hpx ▸ hm hmem (right_mem_Icc.mpr hle) hx.2)
  · intro hs
    have hzero : 0 ∈ p.eval '' Ioo (a : ℝ) b := by
      rcases mul_neg_iff.mp hs with h | h
      · exact intermediate_value_Ioo' hle p.continuousOn ⟨h.2, h.1⟩
      · exact intermediate_value_Ioo hle p.continuousOn ⟨h.1, h.2⟩
    obtain ⟨x, hx, he⟩ := hzero
    exact ⟨x, ⟨hx, he⟩, fun y hy => subsingleton_roots_between_consecutive_critical_points hab
      hy ⟨hx, he⟩⟩

end Polynomial
