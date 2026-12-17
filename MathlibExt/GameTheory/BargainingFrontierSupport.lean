/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# A supporting line for the Nash bargaining frontier

Utilities are gains relative to the threat point $(0,0)$. The graph of $f$ is the upper frontier
on $[0,1]$. At a corner, a supporting line need not be the graph of a derivative.

Source: Bernhard von Stengel, [*Game Theory
Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
8 September 2016 notes, §5.6, Proposition 5.4, pp. 143–144, characterizes the bargaining point
by its supporting line, including at a corner.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BargainingFrontier

open Set

/-- **Support at the reflected radial slope.** At abscissa $0<u\le1$, the line through
$(u,f(u))$ of slope $-f(u)/u$ lies on or above the entire graph of $f$ over $[0,1]$.

Source: Bernhard von Stengel, [*Game Theory
Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
8 September 2016 notes, §5.6, Proposition 5.4, pp. 143–144, gives the geometric condition.
Here the supporting-line inequality is a predicate on $0<u\le 1$. -/
def HasNashSupport (f : ℝ → ℝ) (u : ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ ∀ x ∈ Icc 0 1, f x ≤ f u + (-f u / u) * (x - u)

private theorem support_of_max {f : ℝ → ℝ} {u : ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hu : u ∈ Ioc 0 1) (hm : IsMaxOn (fun x => x * f x) (Icc 0 1) u) : HasNashSupport f u := by
  refine ⟨hu.1, hu.2, ?_⟩
  intro x hx
  let S := {z : ℝ × ℝ | z.1 ∈ Icc 0 1 ∧ z.2 ≤ f z.1}
  have hmax : IsMaxOn (fun z : ℝ × ℝ => z.1 * z.2) S (u, f u) := by
    refine isMaxOn_iff.mpr fun z hz => ?_
    exact (mul_le_mul_of_nonneg_left hz.2 hz.1.1).trans (isMaxOn_iff.mp hm _ hz.1)
  have hseg : segment ℝ (u, f u) (x, f x) ⊆ S :=
    hf.convex_hypograph.segment_subset ⟨⟨hu.1.le, hu.2⟩, le_rfl⟩ ⟨hx, le_rfl⟩
  have hD := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hasFDerivAt_fst.mul hasFDerivAt_snd).hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  change u * (f x - f u) + f u * (x - u) ≤ 0 at hD
  have hle : (f x - f u) * u ≤ (-f u) * (x - u) := by nlinarith only [hD]
  have := (le_div_iff₀ hu.1).2 hle
  rw [div_mul_eq_mul_div]
  linarith only [this]

private theorem support_of_derivative {f : ℝ → ℝ} {u : ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hu : u ∈ Ioo 0 1) (hd : HasDerivAt f (-f u / u) u) : HasNashSupport f u := by
  have hu' : u ∈ Icc 0 1 := ⟨hu.1.le, hu.2.le⟩
  refine ⟨hu.1, hu.2.le, fun x hx => ?_⟩
  rcases lt_trichotomy u x with h | rfl | h
  · have hs := hf.neg.le_slope_of_hasDerivAt hu' hx h hd.neg
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    simp only [Pi.neg_apply] at this
    linarith only [this]
  · simp
  · have hs := hf.neg.slope_le_of_hasDerivAt hx hu' h hd.neg
    rw [slope_def_field] at hs
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    simp only [Pi.neg_apply] at this
    linarith only [this]

private theorem product_bound {f : ℝ → ℝ} {u x v : ℝ} (h : HasNashSupport f u)
    (hx : x ∈ Icc 0 1) (hv : v ≤ f x) :
    x * v ≤ u * f u - (f u / u) * (x - u) ^ 2 := calc
  x * v ≤ x * (f u + (-f u / u) * (x - u)) :=
    mul_le_mul_of_nonneg_left (hv.trans (h.2.2 x hx)) hx.1
  _ = u * f u - (f u / u) * (x - u) ^ 2 := by field_simp [h.1.ne']; ring

/-- **Supporting-line characterization of Nash bargaining.** Suppose the frontier $v=f(u)$ over
$[0,1]$ is continuous, nonincreasing and concave, with $f(0)=1$ and $f(1)=0$, and the threat
point is $(0,0)$. There is an interior point $(U,f(U))$ with $f(U)>0$. It uniquely maximizes
$uv$ for $0\le u\le1$ and $0\le v\le f(u)$. The line through $(u,f(u))$ of slope $-f(u)/u$
supports the frontier exactly when $u=U$. At any differentiable interior point, the equation
$f'(u)=-f(u)/u$ likewise holds exactly when $u=U$.

Source: Bernhard von Stengel, [*Game Theory
Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
8 September 2016 notes, §5.6, Proposition 5.4, pp. 143–144, characterizes the Nash product
maximizer by support. Here the derivative condition is stated at each differentiable interior
point, without assuming differentiability elsewhere. -/
theorem exists_unique_nash_support {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hc : ContinuousOn f (Icc 0 1)) (hd : AntitoneOn f (Icc 0 1)) (h₀ : f 0 = 1) (h₁ : f 1 = 0) :
    ∃ U ∈ Ioo 0 1, 0 < f U ∧
      (∀ u, HasNashSupport f u ↔ u = U) ∧
      (∀ u ∈ Icc 0 1, ∀ v ∈ Icc 0 (f u), u * v ≤ U * f U ∧
        (u * v = U * f U ↔ u = U ∧ v = f U)) ∧
      (∀ u ∈ Ioo 0 1, DifferentiableAt ℝ f u → (deriv f u = -f u / u ↔ u = U)) := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hnonneg (x) (hx : x ∈ Icc 0 1) : 0 ≤ f x := h₁ ▸ hd hx ho hx.2
  obtain ⟨U, hU, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hz⟩ (continuousOn_id.mul hc)
  have hhalf : (1 / 2 : ℝ) ≤ f (1 / 2) := by
    simpa [h₀, h₁, smul_eq_mul] using hf.2 hz ho
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hprod : 0 < U * f U := by
    have h := isMaxOn_iff.mp hm (1 / 2) (by constructor <;> norm_num)
    change 1 / 2 * f (1 / 2) ≤ U * f U at h
    linarith
  have hUpos := pos_of_mul_pos_left hprod (hnonneg U hU)
  have hVpos := pos_of_mul_pos_right hprod hU.1
  have hUlt : U < 1 := lt_of_le_of_ne hU.2 (fun e => by simp [e, h₁] at hVpos)
  have hsupport := support_of_max hf ⟨hUpos, hU.2⟩ hm
  have hopt (x) (hx : x ∈ Icc 0 1) (v) (hv : v ∈ Icc 0 (f x)) :
      x * v ≤ U * f U ∧ (x * v = U * f U ↔ x = U ∧ v = f U) := by
    have hb := product_bound hsupport hx hv.2
    have hc' : 0 < f U / U := div_pos hVpos hUpos
    refine ⟨by nlinarith [mul_nonneg hc'.le (sq_nonneg (x - U))], ⟨fun e => ?_, ?_⟩⟩
    · have ex : x = U := by
        by_contra hne
        have := mul_pos hc' (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        linarith
      exact ⟨ex, mul_left_cancel₀ hUpos.ne' (ex ▸ e)⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  have huniq (u : ℝ) : HasNashSupport f u ↔ u = U := by
    refine ⟨fun hs => ?_, fun e => e ▸ hsupport⟩
    have hu : u ∈ Icc 0 1 := ⟨hs.1.le, hs.2.1⟩
    have hb := product_bound hs hU (le_refl (f U))
    have hle := sub_le_self (u * f u) (mul_nonneg (div_nonneg (hnonneg u hu) hs.1.le)
      (sq_nonneg (U - u)))
    obtain ⟨h, he⟩ := hopt u hu (f u) ⟨hnonneg u hu, le_rfl⟩
    exact (he.mp (le_antisymm h (hb.trans hle))).1
  refine ⟨U, ⟨hUpos, hUlt⟩, hVpos, huniq, hopt, ?_⟩
  intro u hu hdiff
  constructor
  · intro heq
    exact (huniq u).mp (support_of_derivative hf hu (heq ▸ hdiff.hasDerivAt))
  · intro e
    subst u
    have hloc := hm.isLocalMax (Icc_mem_nhds hUpos hUlt)
    have h := hloc.hasDerivAt_eq_zero ((hasDerivAt_id U).mul hdiff.hasDerivAt)
    apply (eq_div_iff hUpos.ne').2
    change 1 * f U + U * deriv f U = 0 at h
    linarith [mul_comm U (deriv f U)]

end MathlibExt.GameTheory.BargainingFrontier
