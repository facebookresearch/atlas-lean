/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.WindingNumber
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure

/-!
# Planar sets bounded by piecewise smooth paths

A curve can be regarded as a planar map that ignores its second argument. Restricted to the
horizontal axis it takes a null set onto the trace of the curve.
-/

public section

open Set MeasureTheory Bornology
open scoped unitInterval

namespace PlanarCurve

/-- **Planar area of a differentiable curve image.**
Let $s\subseteq\mathbb R$ and $\gamma:\mathbb R\to\mathbb R^2$. If $\gamma$ is differentiable
within $s$ at every point of $s$, then $\gamma(s)$ has two-dimensional Lebesgue outer measure
zero. The parameter set need not be measurable, and the derivative may vanish.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, proof of
Proposition 10.6.3, p. 129. The source proves that the image of a smooth planar arc is null; the
statement for arbitrary parameter sets and relative derivatives is derived here. -/
theorem volume_image_eq_zero_of_differentiableOn {s : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : DifferentiableOn ℝ γ s) : volume (γ '' s) = 0 := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let T := s ×ˢ ({0} : Set ℝ)
  have hd : DifferentiableOn ℝ (γ ∘ Prod.fst) T :=
    hγ.comp differentiableOn_fst (fun _ h => h.1)
  have hnull : volume T = 0 := by simp [T, Measure.volume_eq_prod, Measure.prod_prod]
  have h := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hnull
  apply measure_mono_null (t := (γ ∘ Prod.fst) '' T) _ h
  rintro y ⟨t, ht, rfl⟩
  exact ⟨(t,0), ⟨ht, mem_singleton _⟩, rfl⟩

/-- **Planar area of a piecewise differentiable path.**
Let $\gamma:[0,1]\to\mathbb R^2$ be a continuous path. Suppose a finite nondecreasing
subdivision from zero to one makes $\gamma$ continuously differentiable on each closed piece,
using one-sided derivatives at its ends. Its image has planar Lebesgue outer measure zero.
The path need not be simple, closed, or of nonzero speed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, proof of
Proposition 10.6.3, p. 129, with Definition 9.2.1, p. 71. The source uses smooth pieces with
nonzero velocity; the version permitting stops and repeated subdivision points is derived here. -/
theorem volume_range_eq_zero_of_isPiecewiseC1 {a b : ℝ × ℝ} {γ : Path a b} (hγ : γ.IsPiecewiseC1) :
    volume (range γ) = 0 := by
  obtain ⟨n, p, hm, h0, h1, hc⟩ := hγ
  have haux (k : ℕ) (hk : k ≤ n) : volume (γ.extend '' Icc (p 0) (p k)) = 0 := by
    induction k with
    | zero => simp [Measure.volume_eq_prod]
    | succ k ih =>
      rw [← Icc_union_Icc_eq_Icc (hm (Nat.zero_le k)) (hm (Nat.le_succ k)), image_union]
      exact measure_union_null (ih (by omega))
        (volume_image_eq_zero_of_differentiableOn ((hc k hk).differentiableOn one_ne_zero))
  apply measure_mono_null _ (haux n le_rfl)
  rintro y ⟨t, rfl⟩
  exact ⟨t, h0 ▸ h1 ▸ t.property, γ.extend_apply t.property⟩

/-- **Null boundary for a set enclosed by piecewise differentiable paths.**
Let $S\subseteq\mathbb R^2$. If its boundary is contained in the union of the images of a
countable family of continuous planar paths, each continuously differentiable on the closed
pieces of a finite subdivision of the unit interval, then the boundary of $S$ has planar Lebesgue
outer measure zero. Neither injectivity nor nonzero velocity is required.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.6, Proposition
10.6.3, p. 129, and Proposition 10.5.1, p. 123. The source proves Jordan measurability of a
bounded domain with piecewise smooth boundary, using a finite union of regular arcs. The
countable-cover formulation of its boundary estimate is derived here. -/
theorem volume_frontier_eq_zero_of_path_cover {S : Set (ℝ × ℝ)} {ι : Type*} [Countable ι]
    {a b : ι → ℝ × ℝ} (γ : ∀ i, Path (a i) (b i)) (hγ : ∀ i, (γ i).IsPiecewiseC1)
    (hS : frontier S ⊆ ⋃ i, range (γ i)) : volume (frontier S) = 0 :=
  measure_mono_null hS (measure_iUnion_null fun i => volume_range_eq_zero_of_isPiecewiseC1 (hγ i))

end PlanarCurve
