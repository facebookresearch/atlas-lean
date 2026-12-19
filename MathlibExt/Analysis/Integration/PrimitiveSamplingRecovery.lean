/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Order.ProjIcc

/-! # Recovering a continuous integrand from samples of its primitive

At a limit of distinct sample points, the primitive determines its derivative. Elsewhere a
smooth perturbation can prescribe the derivative while preserving every sample.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace intervalIntegral

/-- **A smooth invisible perturbation at a nonaccumulation point.** Let $S\subseteq\mathbb R$
be a sample set, $a$ a base point, and $x$ a point that is not an accumulation point of $S$.
For any real $v$ there is a smooth real function $f$ of compact support with $f(x)=v$ and
$\int_a^t f=0$ for every $t\in S$. This includes the case of an isolated sample $x\in S$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.3, Exercise 5.3.9, p. 205, asks to recover the zero integrand from zero primitive
values at rational points. The smooth obstruction for general sample sets is derived here. -/
theorem exists_smooth_zero_primitive_samples {s : Set ℝ} {x : ℝ} (hx : ¬ AccPt x (𝓟 s))
    (a v : ℝ) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f x = v ∧
      ∀ t ∈ s, (∫ y in a..t, f y) = 0 := by
  have hsep : ∀ᶠ t in 𝓝 x, t ∈ s → t = x := by
    rw [accPt_iff_frequently, not_frequently] at hx
    filter_upwards [hx] with t ht hts
    by_contra hn; exact ht ⟨hn, hts⟩
  have hbase : ∀ᶠ t in 𝓝 x, t = a → t = x := by
    by_cases h : x = a
    · subst a; exact Eventually.of_forall fun _ h => h
    · filter_upwards [compl_singleton_mem_nhds h] with t ht he
      exact (ht he).elim
  let U := {t : ℝ | t ∈ insert a s → t = x}
  have hU : U ∈ 𝓝 x := by
    filter_upwards [hsep, hbase] with t ht hb h
    exact h.elim hb ht
  obtain ⟨φ, hφU, hcompact, hφ, _, hxφ⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  let F (t : ℝ) := (v * (t - x)) * φ t
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul hφ
  have hc : HasCompactSupport F := hcompact.mul_left (f := fun t => v * (t - x))
  have hzero (t : ℝ) (ht : t ∈ insert a s) : F t = 0 := by
    by_cases he : t = x
    · simp [F, he]
    · have hnot : t ∉ tsupport φ := fun h => he (hφU h ht)
      simp [F, image_eq_zero_of_notMem_tsupport hnot]
  have hD := contDiff_infty_iff_deriv.mp hF
  refine ⟨deriv F, hD.2, hc.deriv, ?_, ?_⟩
  · have hh := (((hasDerivAt_id x).sub_const x).const_mul v).mul
      ((hφ.differentiable (by simp) x).hasDerivAt)
    change deriv ((fun t : ℝ => v * (t - x)) * φ) x = v
    simpa [hxφ] using hh.deriv
  · intro t ht
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => (hD.1 y).hasDerivAt)
      (hD.2.continuous.intervalIntegrable _ _), hzero t (mem_insert_of_mem a ht),
      hzero a (mem_insert a s), sub_self]

-- Extend only for differentiation at the ends: the integral on the original interval is unchanged.
private lemma extend_primitive {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) : ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ x ∈ Icc a b, HasDerivAt F (f x) x) ∧ EqOn F (fun x => ∫ t in a..x, f t) (Icc a b) := by
  let g := IccExtend hab ((Icc a b).domRestrict f)
  have hg : Continuous g := continuous_IccExtend_iff.mpr hc.domRestrict
  have he (t : ℝ) (ht : t ∈ Icc a b) : g t = f t := IccExtend_of_mem hab _ ht
  refine ⟨fun x => ∫ t in a..x, g t, continuous_iff_continuousAt.mpr
    (fun x => (hg.integral_hasStrictDerivAt a x).hasDerivAt.continuousAt), ?_, ?_⟩
  · intro x hx; rw [← he x hx]; exact (hg.integral_hasStrictDerivAt a x).hasDerivAt
  · intro x hx; apply integral_congr; rw [uIcc_of_le hx.1]
    exact fun t ht => he t ⟨ht.1, ht.2.trans hx.2⟩

/-- **Where primitive samples determine an integrand.** Let $a\le b$, $S\subseteq[a,b]$, and
$x\in[a,b]$. The values $\int_a^t f$ for $t\in S$ determine $f(x)$ among continuous real
functions on $[a,b]$ exactly when $x$ is an accumulation point of $S$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.3, Exercise 5.3.9, p. 205, asks for the zero-data implication for rational sample
points. The pointwise criterion and the converse for arbitrary samples are derived here. -/
theorem accPt_iff_primitive_samples_determine {a b x : ℝ} {s : Set ℝ}
    (hs : s ⊆ Icc a b) (hx : x ∈ Icc a b) :
    AccPt x (𝓟 s) ↔ ∀ f g : ℝ → ℝ, ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
      (∀ t ∈ s, (∫ y in a..t, f y) = ∫ y in a..t, g y) → f x = g x := by
  constructor
  · intro h f g hf hg hdata
    obtain ⟨F, hF, hdF, heF⟩ := extend_primitive (hx.1.trans hx.2) hf
    obtain ⟨G, hG, hdG, heG⟩ := extend_primitive (hx.1.trans hx.2) hg
    have he : EqOn F G s := fun t ht => (heF (hs ht)).trans ((hdata t ht).trans (heG (hs ht)).symm)
    have hcx := mem_closure_iff_clusterPt.mpr h.clusterPt
    have hD : HasDerivWithinAt F (g x) s x :=
      (hdG x hx).hasDerivWithinAt.congr (fun t ht => he ht) (he.closure hF hG hcx)
    exact ((hdF x hx).hasDerivWithinAt.derivWithin h.uniqueDiffWithinAt).symm.trans
      (hD.derivWithin h.uniqueDiffWithinAt)
  · intro h; by_contra hnot
    obtain ⟨f, hsm, _, hval, hzero⟩ := exists_smooth_zero_primitive_samples hnot a 1
    have he := h f (fun _ => 0) hsm.continuous.continuousOn continuousOn_const
      (fun t ht => by simpa using hzero t ht)
    exact one_ne_zero (hval.symm.trans he)

/-- **Which primitive samples determine the entire continuous integrand?** For $a<b$ and a
set $S\subseteq[a,b]$, equality of the integrals from $a$ to each point of $S$ forces any two
continuous real functions on $[a,b]$ to be equal throughout $[a,b]$ exactly when the closure
of $S$ is $[a,b]$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.3, Exercise 5.3.9, p. 205, asks to prove the zero-data implication for rational
sample points in the interval. The criterion for all sample sets is derived here. -/
theorem closure_eq_Icc_iff_primitive_samples_determine {a b : ℝ} (hab : a < b) {s : Set ℝ}
    (hs : s ⊆ Icc a b) : closure s = Icc a b ↔
      ∀ f g : ℝ → ℝ, ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
        (∀ t ∈ s, (∫ y in a..t, f y) = ∫ y in a..t, g y) → EqOn f g (Icc a b) := by
  constructor
  · intro h f g hf hg he x hx
    have hd : x ∈ derivedSet (Icc a b) := ((uniqueDiffOn_Icc hab) x hx).accPt
    rw [← h, derivedSet_closure] at hd
    exact (accPt_iff_primitive_samples_determine hs hx).mp hd f g hf hg he
  · intro h
    refine Subset.antisymm (closure_minimal hs isClosed_Icc) (fun x hx => ?_)
    have hd := (accPt_iff_primitive_samples_determine hs hx).mpr
      (fun f g hf hg he => h f g hf hg he hx)
    exact mem_closure_iff_clusterPt.mpr hd.clusterPt

end intervalIntegral
