/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Exceptional sets for Riemann integrability

A bounded function on a closed box that is continuous off a set with null closure is Riemann
integrable. In positive dimension this condition on the exceptional set is sharp, even when
one tests only indicators of countable subsets. The closure is taken after intersecting the
exceptional set with the closed box.
-/

public section

open Set Filter MeasureTheory BoxIntegral
open scoped Topology

namespace RiemannExceptionalSets

variable {ι : Type*} [Fintype ι] {I : Box ι} {E : Set (ι → ℝ)}
local notation "RI" => BoxIntegral.IntegrationParams.Riemann
local notation "V" => BoxIntegral.BoxAdditiveMap.volume

/-- **Riemann integrability from continuity away from an exceptional set with null closure.**
Let $K$ be a closed nondegenerate box in a finite real coordinate space. Suppose $f$ is
real-valued and bounded on $K$, its restriction to $K\setminus E$ is continuous, and the
closure of $K\cap E$ has Lebesgue measure zero. Then $f$ is tagged Riemann integrable on the
box, with volume weights and tags in the closed cells. No condition is imposed outside $K$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.5(a), p. 121, poses the problem for a closed null exceptional set. The null-closure
form for nondegenerate boxes follows from the box Lebesgue criterion. -/
theorem integrable_of_null_closure {f : (ι → ℝ) → ℝ} (hb : ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C)
    (hc : ContinuousOn f (Box.Icc I \ E)) (hnull : volume (closure (Box.Icc I ∩ E)) = 0) :
    BoxIntegral.Integrable I RI f V := by
  apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero hb).mpr
  refine measure_mono_null ?_ hnull; rintro x ⟨hx, hbad⟩; by_contra h
  have hE : x ∉ E := fun hE => h (subset_closure ⟨hx, hE⟩)
  apply hbad; apply (hc x ⟨hx, hE⟩).mono_of_mem_nhdsWithin
  have hn : (closure (Box.Icc I ∩ E))ᶜ ∈ 𝓝[Box.Icc I] x :=
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h)
  filter_upwards [self_mem_nhdsWithin, hn] with y hy hy'
  exact ⟨hy, fun hE => hy' (subset_closure ⟨hy, hE⟩)⟩

omit [Fintype ι] in
private theorem spike_bound (D : Set (ι → ℝ)) (x : ι → ℝ) :
    |D.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [hx]

omit [Fintype ι] in
private theorem spike_off {D E K : Set (ι → ℝ)} (h : D ⊆ E) :
    ContinuousOn (D.indicator (fun _ => (1 : ℝ))) (K \ E) := by
  apply (continuousOn_const (c := (0 : ℝ))).congr; intro x hx
  exact indicator_of_notMem (fun hD => hx.2 (h hD)) _

/-- **One countable indicator tests the exceptional set of a box.**
Let $K$ be a closed nondegenerate box in a positive finite-dimensional real coordinate space,
let $E$ be any subset of the ambient space, and take Lebesgue measure. There is a countable
$D\subseteq K\cap E$ with $\overline D=\overline{K\cap E}$ for which the indicator of $D$
is tagged Riemann integrable on the box exactly when $\overline{K\cap E}$ is null.

Source: proved here. -/
theorem countable_test [Nonempty ι] (I : Box ι) (E : Set (ι → ℝ)) :
    ∃ D ⊆ Box.Icc I ∩ E, D.Countable ∧ closure D = closure (Box.Icc I ∩ E) ∧
      (BoxIntegral.Integrable I RI (D.indicator (fun _ => (1 : ℝ))) V ↔
        volume (closure (Box.Icc I ∩ E)) = 0) := by
  obtain ⟨D, hc, hsub, hd⟩ := TopologicalSpace.exists_countable_dense_subset (Box.Icc I ∩ E)
  have he := (closure_mono hsub).antisymm (closure_minimal hd isClosed_closure)
  have hK : D ⊆ Box.Icc I := hsub.trans inter_subset_left
  have hbd := I.isCompact_Icc.isBounded.subset hK
  refine ⟨D, hsub, hc, he, ?_⟩
  constructor
  · intro hf
    have H := (exists_integrable_riemann_indicator_iff_volume_frontier_eq_zero hbd).mp ⟨I, hK, hf⟩
    rw [frontier, volume.interior_eq_empty_of_null (hc.measure_zero volume), sdiff_empty, he] at H
    exact H
  · intro hn; exact integrable_of_null_closure ⟨1, fun x _ => spike_bound D x⟩
      (spike_off (hsub.trans inter_subset_right)) hn

/-- **Sharp criterion for allowing arbitrary bounded values on an exceptional set.**
Let $K$ be a closed nondegenerate box in a positive finite-dimensional real coordinate space
and $E$ any subset of that space. Every bounded real function on $K$ whose restriction to
$K\setminus E$ is continuous is tagged Riemann integrable on the box if and only if the
closure of $K\cap E$ has Lebesgue measure zero. In the integrability condition the tags lie
in the closed cells and the weights are their volumes.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.4, Exercise
10.4.5(a,b), p. 121, asks for sufficiency for closed null sets and a counterexample without
closedness. The necessity and sufficiency for a specified exceptional set are derived here. -/
theorem universal_iff [Nonempty ι] (I : Box ι) (E : Set (ι → ℝ)) :
    (∀ f : (ι → ℝ) → ℝ, (∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C) → ContinuousOn f (Box.Icc I \ E) →
      BoxIntegral.Integrable I RI f V) ↔ volume (closure (Box.Icc I ∩ E)) = 0 := by
  constructor
  · intro h; obtain ⟨D, hD, -, -, he⟩ := countable_test I E
    exact he.mp (h _ ⟨1, fun x _ => spike_bound D x⟩ (spike_off (hD.trans inter_subset_right)))
  · intro hn f hb hc; exact integrable_of_null_closure hb hc hn

end RiemannExceptionalSets
