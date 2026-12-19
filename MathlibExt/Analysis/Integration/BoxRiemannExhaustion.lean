/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
public import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exhaustion by rectangles for tagged Riemann integrals

Covering a closed box by increasing closed subboxes forces stabilization. Covering only the
interior allows a genuine limit; for bounded integrands the uncovered volume controls the error.
-/

public section

open BoxIntegral Filter Set MeasureTheory
open scoped Topology

namespace BoxRiemannExhaustion

variable {ι : Type*} {I : Box ι} {J : ℕ → Box ι}

/-- **An increasing closed-box cover of a closed rectangle stabilizes.**
Let $a\le b$ in a preordered set. Suppose $[u_n,v_n]$ are increasing subintervals of $[a,b]$
whose union covers $[a,b]$. Then $[u_n,v_n]=[a,b]$ for all sufficiently large $n$. For vectors
ordered coordinatewise this includes closed rectangles with degenerate sides.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.12, p. 102, poses Riemann integrability and convergence for an increasing closed-rectangle
cover. Eventual equality, including the formulation for preordered sets, is derived here. -/
theorem eventually_eq_of_closed_cover {α : Type*} [Preorder α] {a b : α} (hab : a ≤ b)
    {u v : ℕ → α} (hm : Monotone (fun n => Icc (u n) (v n)))
    (hs : ∀ n, Icc (u n) (v n) ⊆ Icc a b) (hc : Icc a b ⊆ ⋃ n, Icc (u n) (v n)) :
    ∀ᶠ n in atTop, Icc (u n) (v n) = Icc a b := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (left_mem_Icc.mpr hab))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hc (right_mem_Icc.mpr hab))
  filter_upwards [eventually_ge_atTop (max i j)] with n hn
  exact Subset.antisymm (hs n) (Icc_subset_Icc (hm ((le_max_left _ _).trans hn) hi).1
    (hm ((le_max_right _ _).trans hn) hj).2)

variable [Fintype ι] {f : (ι → ℝ) → ℝ}
local notation "RI" => IntegrationParams.Riemann
local notation "vol" => BoxAdditiveMap.volume

private theorem ae_good (B : Box ι) (hi : BoxIntegral.Integrable B RI f vol) :
    ∀ᵐ x ∂volume, x ∈ Box.Icc B → ContinuousAt f x := by
  filter_upwards [compl_mem_ae_iff.mpr
    (volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hi), B.Ioo_ae_eq_Icc]
    with x hx hio hxb
  have hi' : x ∈ Box.Ioo B := hio.mpr hxb
  have hn : Box.Icc B ∈ 𝓝 x := mem_of_superset
    ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds hi') B.Ioo_subset_Icc
  exact (show ContinuousWithinAt f (Box.Icc B) x from by
    by_contra h; exact hx ⟨hxb, h⟩).continuousAt hn

private theorem lebesgue (B : Box ι) (hi : BoxIntegral.Integrable B RI f vol) :
    IntegrableOn f (B : Set (ι → ℝ)) volume ∧
      integral B RI f vol = ∫ x in B, f x := by
  let V := {x | ContinuousAt f x}
  have hc : ContinuousOn f V := fun _ h => h.continuousWithinAt
  have hmeas := hc.aestronglyMeasurable (μ := volume) (measurableSet_of_continuousAt f)
  have hsub : (B : Set (ι → ℝ)) ≤ᵐ[volume] V := (ae_good B hi).mono
    fun x h hx => h (B.coe_subset_Icc hx)
  have hfin : IsFiniteMeasure (volume.restrict (B : Set (ι → ℝ))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_lt_top_of_subset B.coe_subset_Icc B.isCompact_Icc.measure_lt_top.ne⟩
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_integrable_riemann hi
  have hl : IntegrableOn f (B : Set (ι → ℝ)) volume := Integrable.of_bound
    (hmeas.mono_measure (Measure.restrict_mono_ae hsub)) C <|
      (ae_restrict_mem B.measurableSet_coe).mono (fun x hx => hC x (B.coe_subset_Icc hx))
  exact ⟨hl, (hi.hasIntegral.mono bot_le).unique (hl.hasBoxIntegral ⊥ rfl)⟩

/-- **Error from integrating a bounded Riemann integrand on a subbox.**
Let $J\subseteq I$ be nondegenerate boxes in finite-dimensional real coordinate space and $f$
a real tagged Riemann integrable function on $I$ with $|f|\le C$ on the closed box. The
absolute difference between its tagged integrals on $I$ and $J$ is at most $C$ times the
Lebesgue volume of $I\setminus J$. Here the boxes for volume are half-open at the lower sides;
tags may lie on the closed cells.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.12, p. 102, asks for convergence under exhaustion by closed rectangles. The explicit
finite-stage error bound is derived here. -/
theorem integral_subbox_error {K : Box ι} (hK : K ≤ I) (hi : BoxIntegral.Integrable I RI f vol)
    {C : ℝ} (hb : ∀ x ∈ Box.Icc I, |f x| ≤ C) :
    |integral I RI f vol - integral K RI f vol| ≤ C * volume.real ((I : Set (ι → ℝ)) \ K) := by
  obtain ⟨hl, hI⟩ := lebesgue I hi
  rw [hI, (lebesgue K (hi.to_subbox hK)).2, ← setIntegral_sdiff K.measurableSet_coe hl
    (Box.coe_subset_coe.mpr hK)]
  exact norm_setIntegral_le_of_norm_le_const (f := f) (C := C) (measure_lt_top_of_subset
    (sdiff_subset.trans I.coe_subset_Icc) I.isCompact_Icc.measure_lt_top.ne)
    (fun x hx => hb x (I.coe_subset_Icc hx.1))

/-- **Tagged Riemann integrability and convergence under an interior box exhaustion.**
Let $J_n$ be increasing nondegenerate subboxes of a nondegenerate box $I$ in finitely many real
coordinates. Suppose their interiors cover the interior of $I$. If a real function is bounded
on the closed $I$ and tagged Riemann integrable on each $J_n$, it is tagged Riemann integrable
on $I$ and the tagged integrals on $J_n$ converge to its tagged integral on $I$. No boundary
point of $I$ has to belong to the union.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.1, Exercise 10.1.12, p. 102, for closed rectangles whose union is the entire rectangle.
The interior-only cover and tagged-box formulation are derived here. -/
theorem integrable_tendsto_of_interior_cover (hm : Monotone J) (hs : ∀ n, J n ≤ I)
    (hc : Box.Ioo I ⊆ ⋃ n, Box.Ioo (J n)) (hb : ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C)
    (hi : ∀ n, BoxIntegral.Integrable (J n) RI f vol) :
    BoxIntegral.Integrable I RI f vol ∧
      Tendsto (fun n => integral (J n) RI f vol) atTop (𝓝 (integral I RI f vol)) := by
  have hg := ae_all_iff.mpr (fun n => ae_good (J n) (hi n))
  have hI : BoxIntegral.Integrable I RI f vol := by
    apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero hb).mpr
    apply compl_mem_ae_iff.mp
    filter_upwards [I.Ioo_ae_eq_Icc, hg] with x he hh
    rintro ⟨hx, hn⟩
    obtain ⟨n, hn'⟩ := mem_iUnion.mp (hc (he.mpr hx))
    exact hn ((hh n ((J n).Ioo_subset_Icc hn')).continuousWithinAt)
  obtain ⟨hl, hval⟩ := lebesgue I hI
  let S := fun n => (J n : Set (ι → ℝ))
  have hsub : (⋃ n, S n) ⊆ I := iUnion_subset fun n => Box.coe_subset_coe.mpr (hs n)
  have heq : (⋃ n, S n) =ᵐ[volume] (I : Set (ι → ℝ)) := by
    filter_upwards [I.Ioo_ae_eq_Icc] with x he
    constructor
    · exact fun h => hsub h
    · intro hx; obtain ⟨n, h⟩ := mem_iUnion.mp (hc (he.mpr (I.coe_subset_Icc hx)))
      exact mem_iUnion.mpr ⟨n, (J n).Ioo_subset_coe h⟩
  refine ⟨hI, ?_⟩
  simp_rw [fun n => (lebesgue (J n) (hi n)).2, hval]
  rw [← setIntegral_congr_set (f := f) heq]
  exact tendsto_setIntegral_of_monotone (fun n => (J n).measurableSet_coe)
    (fun i j hij => Box.coe_subset_coe.mpr (hm hij)) (hl.mono_set hsub)

end BoxRiemannExhaustion
