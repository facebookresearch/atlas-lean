/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# The cardinality of a continuous restriction fiber

Let $w\ge0$ be continuous and $U=\{w>0\}$. A continuous real function on $U$ can be encoded
reversibly as a continuous function on $X$ that vanishes off $U$. For extendable data on a
subset $S$ of a pseudometric space $X$, the extension fiber has cardinality
$|C(X\setminus\overline S,\mathbb R)|$.
-/

public section

open Set Topology TopologicalSpace Cardinal Metric Filter

namespace ContinuousMap

variable {X : Type*}

private abbrev J := Ioo (-1 : ℝ) 1

private noncomputable def pasteBounded [TopologicalSpace X] (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x)
    (g : C(↥{x | 0 < w x}, J)) : C(X, ℝ) := by
  classical
  let U := {x | 0 < w x}
  let h (x : X) := if hx : x ∈ U then w x * (g ⟨x, hx⟩ : ℝ) else 0
  have hU : IsOpen U := isOpen_lt continuous_const w.continuous
  have hpos : ContinuousOn h U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : U.domRestrict h = fun t : U ↦ w t * (g t : ℝ) :=
      funext fun t ↦ dite_eq_left t.property
    rw [eq]; exact (w.continuous.comp continuous_subtype_val).mul
      (continuous_subtype_val.comp g.continuous)
  refine ⟨h, continuous_iff_continuousAt.mpr (fun x ↦ ?_)⟩
  by_cases hx : x ∈ U
  · exact hpos.continuousAt (hU.mem_nhds hx)
  · have he : w x = 0 := (le_of_not_gt hx).antisymm (hw x)
    have hlim := w.continuous.continuousAt (x := x)
    change Tendsto w (𝓝 x) (𝓝 (w x)) at hlim
    rw [he] at hlim
    change Tendsto h (𝓝 x) (𝓝 (h x))
    rw [show h x = 0 from dite_eq_right hx]
    have hb (t : X) : |h t| ≤ w t := by
      by_cases ht : t ∈ U
      · have hband : |(g ⟨t, ht⟩ : ℝ)| < 1 := abs_lt.mpr (g ⟨t, ht⟩).property
        simp only [h, dite_eq_left ht, abs_mul, abs_of_nonneg (hw t)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hband.le (hw t)
      · simpa [h, ht] using hw t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using hlim.neg)
      hlim (fun t ↦ (abs_le.mp (hb t)).1) (fun t ↦ (abs_le.mp (hb t)).2)

/-- **A bijection for perturbations under a vanishing continuous envelope.**
Let $w$ be continuous and nonnegative on a topological space $X$, and let $U=\{w>0\}$.
Continuous real functions on $U$ correspond bijectively to continuous real functions $h$
on $X$ with $h=0$ where $w=0$ and $|h|<w$ on $U$. At $x\in U$ the forward map sends $g$
to $w(x)e(g(x))$, where $e$ is the standard order isomorphism from the line onto $(-1,1)$.

Source: proved here. -/
theorem exists_strict_envelope_equiv [TopologicalSpace X] (w : C(X, ℝ)) (hw : ∀ x, 0 ≤ w x) :
    ∃ e : C(↥{x | 0 < w x}, ℝ) ≃ {h : C(X, ℝ) // (∀ x, w x = 0 → h x = 0) ∧
      ∀ x, 0 < w x → |h x| < w x},
      ∀ g (x : ↥{x | 0 < w x}), (e g).val x = w x * (orderIsoIooNegOneOne ℝ (g x) : ℝ) := by
  classical
  let U := {x | 0 < w x}
  let B := {h : C(X, ℝ) // (∀ x, w x = 0 → h x = 0) ∧ ∀ x, 0 < w x → |h x| < w x}
  let φ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let enc (g : C(U, ℝ)) : C(X, ℝ) := pasteBounded w hw ⟨_, φ.continuous.comp g.continuous⟩
  have inside (g : C(U, ℝ)) (x : U) : enc g x = w x * (φ (g x) : ℝ) := dite_eq_left x.property
  have outside (g : C(U, ℝ)) (x : X) (hx : w x = 0) : enc g x = 0 :=
    dite_eq_right (show x ∉ U from fun h ↦ (show 0 < w x from h).ne' hx)
  let F (g : C(U, ℝ)) : B := ⟨enc g, outside g, fun x hx ↦ by
    rw [inside g ⟨x, hx⟩, abs_mul, abs_of_pos hx]
    simpa using mul_lt_mul_of_pos_left (abs_lt.mpr (φ (g ⟨x, hx⟩)).property) hx⟩
  have hg (b : B) (x : U) : b.val x / w x ∈ J := by
    apply abs_lt.mp
    have hpos : 0 < w x := x.property
    rw [abs_div, abs_of_pos hpos, div_lt_one hpos]; exact b.property.2 x hpos
  let G (b : B) : C(U, ℝ) := (ContinuousMap.mk φ.symm φ.symm.continuous).comp
    ⟨fun x ↦ ⟨b.val x / w x, hg b x⟩, ((b.val.continuous.comp continuous_subtype_val).div
      (w.continuous.comp continuous_subtype_val) (fun x : U ↦ (show 0 < w x from x.property).ne')
      ).subtype_mk _⟩
  have left (g : C(U, ℝ)) : G (F g) = g := by
    ext x
    apply φ.injective
    change φ (φ.symm _) = φ (g x)
    rw [φ.apply_symm_apply]; apply Subtype.ext
    change enc g x / w x = (φ (g x) : ℝ)
    rw [inside]; field_simp [(show 0 < w x from x.property).ne']
  have right (b : B) : F (G b) = b := by
    apply Subtype.ext; ext x
    by_cases hx : x ∈ U
    · rw [show (F (G b)).val x = _ from inside (G b) ⟨x, hx⟩]
      change w x * (φ (φ.symm _) : ℝ) = b.val x
      rw [φ.apply_symm_apply]; change w x * (b.val x / w x) = b.val x
      field_simp [(show 0 < w x from hx).ne']
    · have he := (le_of_not_gt hx).antisymm (hw x)
      exact (outside _ x he).trans (b.property.1 x he).symm
  exact ⟨⟨F, G, left, right⟩, inside⟩

/-- **Cardinality of all continuous real functions agreeing on a prescribed set.**
In a pseudometric space $X$, let $S\subseteq X$ and let $f:X\to\mathbb R$ be continuous.
The continuous functions agreeing with $f$ on $S$ have the same cardinality as all continuous
real functions on the open complement of the closure of $S$.

Source: proved here. -/
theorem mk_eqOn_fiber_eq_complement [PseudoMetricSpace X] (S : Set X) (f : C(X, ℝ)) :
    #({g : C(X, ℝ) // EqOn g f S}) = #C(↥(closure S)ᶜ, ℝ) := by
  classical
  let U := (closure S)ᶜ
  let F := {g : C(X, ℝ) // EqOn g f S}
  have upper : Function.Injective (fun g : F ↦ g.val.restrict U) := by
    intro g h he
    apply Subtype.ext; ext x
    by_cases hx : x ∈ closure S
    · exact (g.property.closure g.val.continuous f.continuous hx).trans
        (h.property.closure h.val.continuous f.continuous hx).symm
    · exact DFunLike.congr_fun he ⟨x, hx⟩
  refine (mk_le_of_injective upper).antisymm ?_
  obtain ⟨w, hw, hU⟩ : ∃ w : C(X, ℝ), (∀ x, 0 ≤ w x) ∧ {x | 0 < w x} = U := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨const X 1, fun _ ↦ zero_le_one, by ext; simp [U]⟩
    · exact ⟨⟨_, continuous_infDist_pt S⟩, fun _ ↦ infDist_nonneg,
        Set.ext fun _ ↦ (infDist_pos_iff_notMem_closure hS).symm⟩
  obtain ⟨e, _⟩ := exists_strict_envelope_equiv w hw
  have hz (x : X) (hx : x ∈ S) : w x = 0 := by
    apply le_antisymm _ (hw _); apply le_of_not_gt; intro h
    exact (show x ∈ U from hU ▸ (show x ∈ {x | 0 < w x} from h)) (subset_closure hx)
  let φ (g : C(↥{x | 0 < w x}, ℝ)) : F := ⟨f + (e g).val, fun x hx ↦ by
    change f x + (e g).val x = f x; rw [(e g).property.1 x (hz x hx), add_zero]⟩
  have hinj : Function.Injective φ := by
    intro g h he; apply e.injective; apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val he : f + (e g).val = f + (e h).val)
  have H := mk_le_of_injective hinj
  change #C(↥U, ℝ) ≤ #F
  rwa [← hU]

private theorem count_maps [TopologicalSpace X] [SeparableSpace X] [Nonempty X] : #C(X, ℝ) = 𝔠 := by
  let a := denseSeq X
  have hi : Function.Injective (fun g : C(X, ℝ) ↦ (g ∘ a : ℕ → ℝ)) := by
    intro g h he; exact DFunLike.coe_injective ((denseRange_denseSeq X).equalizer
      g.continuous h.continuous he)
  have hupper := lift_mk_le_lift_mk_of_injective hi
  have hconst : Function.Injective (const X : ℝ → C(X, ℝ)) := by
    intro r s he; obtain ⟨x⟩ := ‹Nonempty X›; exact DFunLike.congr_fun he x
  exact le_antisymm (by simpa [mk_arrow, mk_real] using hupper)
    (by simpa [mk_real] using lift_mk_le_lift_mk_of_injective hconst)

/-- **One extension or continuum many on a separable pseudometric space.**
Fix a continuous real function $f$ on a separable pseudometric space and prescribe its
values on a subset $S$. If $S$ is dense there is one continuous function with those
values; otherwise the set of such functions has the cardinality of the real line.

Source: proved here. -/
theorem mk_eqOn_fiber_dense_dichotomy [PseudoMetricSpace X] [SeparableSpace X] (S : Set X)
    (f : C(X, ℝ)) : (Dense S → #({g : C(X, ℝ) // EqOn g f S}) = 1) ∧
      (¬ Dense S → #({g : C(X, ℝ) // EqOn g f S}) = 𝔠) := by
  rw [mk_eqOn_fiber_eq_complement]
  constructor
  · intro h
    rw [h.closure_eq, compl_univ]
    exact mk_eq_one _
  · intro h
    have hne : (closure S)ᶜ.Nonempty := by
      by_contra! he; exact h (dense_iff_closure_eq.mpr (compl_empty_iff.mp he))
    let : Nonempty (↥(closure S)ᶜ) := hne.to_subtype
    exact count_maps

end ContinuousMap
