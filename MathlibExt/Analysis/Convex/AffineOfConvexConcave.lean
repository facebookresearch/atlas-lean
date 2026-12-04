/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine extension of a convex and concave function

The proof is promoted from this repository's formalization in
`FormalizedPapers.GameTheory.LahrNiemeyer2024.Monopoly.Screening`, supporting Patrick Lahr
and Axel Niemeyer's *Extreme Points in Multi-Dimensional Screening* (arXiv:2412.00649v1).
-/

open Set
open scoped BigOperators Topology

namespace ConvexOn

/-- A real-valued function that is convex and concave on an open set in a
finite-dimensional real normed space agrees there with an affine map.

This proof uses openness and the finite-dimensional normed-space structure to
choose an affine basis in the nonempty case and find an interior point of its hull. -/
public theorem exists_affineMap_eqOn_of_concaveOn_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {f : E → ℝ}
    (hc : ConvexOn ℝ U f) (hd : ConcaveOn ℝ U f) (hU : IsOpen U) :
    ∃ A : E →ᵃ[ℝ] ℝ, EqOn f A U := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨s, hsU, hsaff, hspan⟩ := hU.exists_subset_affineIndependent_span_eq_top hne
  let b : AffineBasis s ℝ E := ⟨(↑), hsaff, by simpa only [Subtype.range_coe] using hspan⟩
  have : Finite s := b.finite
  let : Fintype s := Fintype.ofFinite s
  -- Interpolate the values of `f` at the affine basis points.
  let A : E →ᵃ[ℝ] ℝ := ∑ i : s, f i • b.coord i
  have hA (i : s) : A i = f i := by
    let ev : (E →ᵃ[ℝ] ℝ) →+ ℝ := ⟨⟨fun C ↦ C (b i), rfl⟩, fun _ _ ↦ rfl⟩
    change ev (∑ j : s, f j • b.coord j) = f i
    rw [map_sum]
    change (∑ j : s, f j * b.coord j (b i)) = f i
    simp [b.coord_apply]
  have hcomb {x y : E} (hx : x ∈ U) (hy : y ∈ U) {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      f (a • x + b • y) = a • f x + b • f y :=
    le_antisymm (hc.2 hx hy ha hb hab) (hd.2 hx hy ha hb hab)
  -- Agreement is preserved by convex combinations inside `U`.
  have hconv : Convex ℝ {x ∈ U | f x = A x} := by
    intro x hx y hy a b ha hb hab
    refine ⟨hc.1 hx.1 hy.1 ha hb hab, ?_⟩
    rw [hcomb hx.1 hy.1 ha hb hab, Convex.combo_affine_apply hab, hx.2, hy.2]
  have hhull : convexHull ℝ s ⊆ {x ∈ U | f x = A x} :=
    convexHull_min (fun x hx ↦ ⟨hsU hx, (hA ⟨x, hx⟩).symm⟩) hconv
  obtain ⟨q, hq⟩ : (interior (convexHull ℝ s)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  have hqU := hhull (interior_subset hq)
  refine ⟨A, fun y hy ↦ ?_⟩
  -- A short step from `q` toward `y` stays in the hull.
  have hline : ∀ᶠ t : ℝ in 𝓝[>] 0, AffineMap.lineMap q y t ∈ convexHull ℝ s :=
    AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
      (by simpa using mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨t, ht, hm⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hline).exists
  rw [AffineMap.lineMap_apply_module] at hm
  have h := (hhull hm).2
  change f ((1 - t) • q + t • y) = A ((1 - t) • q + t • y) at h
  rw [hcomb hqU.1 hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _),
    Convex.combo_affine_apply (sub_add_cancel (1 : ℝ) t), hqU.2] at h
  exact smul_right_injective _ ht.1.ne' (add_left_cancel h)

end ConvexOn
