/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion

/-!
# Scalar postcomposition and Riemann integrability

Continuity of an outer scalar function can be tested on any one box of positive dimension.
A discontinuity gives a single bounded input, constant outside a countable set, that is Riemann
integrable on every box while the composite is Riemann integrable on none of them.
-/

public section

open BoxIntegral Set Filter MeasureTheory TopologicalSpace Metric
open scoped Topology

namespace RiemannPostcomposition

variable {ι : Type*} [Fintype ι]

private theorem separated_sequence {g : ℝ → ℝ} {a : ℝ} (h : ¬ ContinuousAt g a) :
    ∃ ε > 0, ∃ b : ℕ → ℝ, (∀ n, dist (b n) a < 1 / (n + 1 : ℝ)) ∧
      ∀ n, ε ≤ dist (g (b n)) (g a) := by
  rw [Metric.continuousAt_iff] at h; push Not at h
  obtain ⟨ε, hε, h⟩ := h
  choose b hb hb' using fun n : ℕ => h (1 / (n + 1 : ℝ)) (by positivity)
  exact ⟨ε, hε, b, hb, hb'⟩

/-- **A countable perturbation detects a scalar discontinuity on every box.**
Let $g:\mathbb R\to\mathbb R$ be discontinuous at $a$ and $d>0$ be finite. There is a bounded
function $f:\mathbb R^d\to\mathbb R$ equal to $a$ outside a countable set, such that on every
nondegenerate coordinate box $f$ is Riemann integrable but $g\circ f$ is not.

Source: proved here. -/
theorem countable_witness [Nonempty ι] {g : ℝ → ℝ} {a : ℝ} (ha : ¬ ContinuousAt g a) :
    ∃ f : (ι → ℝ) → ℝ, (∀ x, |f x - a| ≤ 1) ∧ {x | f x ≠ a}.Countable ∧
      ∀ I : Box ι, Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume ∧
        ¬ Integrable I IntegrationParams.Riemann (g ∘ f) BoxAdditiveMap.volume := by
  classical
  obtain ⟨ε, hε, b, hb, hsep⟩ := separated_sequence ha
  let q := denseSeq (ι → ℝ)
  let f (x : ι → ℝ) := if h : x ∈ range q then b h.choose else a
  have off {x} (hx : x ∉ range q) : f x = a := dite_eq_right hx
  have on {x} (hx : x ∈ range q) : f x = b hx.choose := dite_eq_left hx
  have bound (x) : |f x - a| ≤ 1 := by
    by_cases hx : x ∈ range q
    · rw [on hx, ← Real.dist_eq]
      have hden : 1 ≤ (hx.choose : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      exact (hb _).le.trans (div_le_self zero_le_one hden)
    · simp [off hx]
  have ct {x} (hx : x ∉ range q) : ContinuousAt f x := by
    apply Metric.continuousAt_iff'.mpr; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    let S := (Finset.range N).image q
    have hs : x ∉ S := fun hm => hx (by obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm; exact ⟨i, hi⟩)
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hs] with y hy
    rw [off hx]; by_cases h : y ∈ range q
    · rw [on h]; have hn : N ≤ h.choose := by
        by_contra! hh; exact hy (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hh, h.choose_spec⟩)
      have hd : (N : ℝ) + 1 ≤ (h.choose : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      exact (hb _).trans_le ((one_div_le_one_div_of_le (by positivity) hd).trans hN.le)
    · simp [off h, hδ]
  have hnull : volume (range q) = 0 := (countable_range q).measure_zero _
  refine ⟨f, bound, (countable_range q).mono (fun _ hx => by by_contra hy; exact hx (off hy)), ?_⟩
  intro I; constructor
  · apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero ?_).mpr
    · exact measure_mono_null (fun x hx => by
        by_contra h; exact hx.2 (ct h).continuousWithinAt) hnull
    · exact ⟨1 + |a|, fun x _ => by linarith [abs_sub_abs_le_abs_sub (f x) a, bound x]⟩
  · intro hc
    let B := {x ∈ Box.Icc I | ¬ ContinuousWithinAt (g ∘ f) (Box.Icc I) x}
    have hB : volume B = 0 := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hc
    have ho : IsOpen (Box.Ioo I) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hne : (Box.Ioo I).Nonempty := by
      choose z hz using fun i => exists_between (I.lower_lt_upper i)
      exact ⟨z, fun i _ => hz i⟩
    have hsub : ¬ Box.Ioo I ⊆ B ∪ range q := fun h =>
      (ho.measure_pos volume hne).ne' (measure_mono_null h (measure_union_null hB hnull))
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hsub
    have hxr : x ∉ range q := fun h => hn (Or.inr h)
    have hct : ContinuousWithinAt (g ∘ f) (Box.Icc I) x := by
      by_contra h; exact hn (Or.inl ⟨I.Ioo_subset_Icc hx, h⟩)
    have hv := Metric.continuousAt_iff'.mp
      (hct.continuousAt (mem_of_superset (ho.mem_nhds hx) I.Ioo_subset_Icc)) ε hε
    obtain ⟨i, hi⟩ := (denseRange_denseSeq (ι → ℝ)).mem_nhds hv
    have hiq : q i ∈ range q := mem_range_self _
    change dist (g (f (q i))) (g (f x)) < ε at hi
    rw [on hiq, off hxr] at hi; exact (hsep _).not_gt hi

/-- **Continuous scalar maps are exactly those preserving Riemann integrability on one box.**
Fix a nondegenerate closed coordinate box $I$ of positive dimension and let $g:\mathbb R\to
\mathbb R$. Then $g$ is continuous if and only if $g\circ f$ is Riemann integrable on $I$
for every real-valued function $f$ that is Riemann integrable there.

Source: proved here. -/
theorem preserves_iff [Nonempty ι] (I : Box ι) (g : ℝ → ℝ) :
    Continuous g ↔ ∀ f : (ι → ℝ) → ℝ,
      Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume →
        Integrable I IntegrationParams.Riemann (g ∘ f) BoxAdditiveMap.volume := by
  constructor
  · intro hg f hf
    obtain ⟨M, hM⟩ := exists_forall_abs_le_of_integrable_riemann hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hg.continuousOn
    apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
      ⟨C, fun x hx => hC _ (abs_le.mp (hM x hx))⟩).mpr
    apply measure_mono_null (t := {x ∈ Box.Icc I | ¬ ContinuousWithinAt f (Box.Icc I) x})
      _ (volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf)
    exact fun _ hx => ⟨hx.1, fun h => hx.2 (hg.continuousAt.comp_continuousWithinAt h)⟩
  · intro h; rw [continuous_iff_continuousAt]; intro a; by_contra ha
    obtain ⟨f, -, -, hf⟩ := countable_witness (ι := ι) ha
    exact (hf I).2 (h f (hf I).1)

end RiemannPostcomposition
