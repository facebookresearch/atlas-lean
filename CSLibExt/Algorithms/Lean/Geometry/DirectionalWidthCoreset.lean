/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Coresets for directional width

Directional width is the range of the scalar projections of a nonempty finite point set.
A directional-width coreset is a nonempty subset that retains at least a `1 - ε` fraction of
that range in every unit direction.

## References

* D. M. Mount, [*CMSC 754: Computational Geometry*][mount2020], University of Maryland,
  Spring 2020, Lecture 25, "Directional Width and Coresets".

[mount2020]: https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf
-/

public section

namespace Cslib.Algorithms.Lean.Geometry

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The directional width of a nonempty finite set `P` of points in real Euclidean space is
`max_{p ∈ P} ⟪p, u⟫ - min_{p ∈ P} ⟪p, u⟫`, where `⟪p, u⟫` is the real dot product. The formula
is defined for any vector `u`; when `‖u‖ = 1`, the dot products are signed projection coordinates
along the axis specified by `u`. -/
@[expose] noncomputable def directionalWidth (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.sup' hP (fun p => ⟪p, u⟫) - P.inf' hP (fun p => ⟪p, u⟫)

/-- `C` is an `ε`-coreset for the directional width of `P` if `0 < ε < 1`, `C` is a nonempty
subset of `P`, and its directional width is at least `1 - ε` times that of `P` for every vector
`u` of Euclidean norm `1`. In dimension zero there are no unit directions, so only the
parameter and nonempty-subset conditions apply. -/
@[expose] def IsDirectionalWidthCoreset (P C : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Prop :=
  0 < ε ∧ ε < 1 ∧ ∃ (hC : C.Nonempty) (hCP : C ⊆ P),
    ∀ u, ‖u‖ = 1 → (1 - ε) * directionalWidth P (hC.mono hCP) u ≤ directionalWidth C hC u

/-- The directional width of a nonempty finite set is nonnegative in every direction. -/
lemma directionalWidth_nonneg {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ directionalWidth P hP u := by
  obtain ⟨p, hp⟩ := hP
  exact sub_nonneg.mpr
    ((Finset.inf'_le (fun q => ⟪q, u⟫) hp).trans (Finset.le_sup' (fun q => ⟪q, u⟫) hp))

/-- Restricting to a nonempty subset cannot increase the directional width. -/
lemma directionalWidth_le_of_subset {P C : Finset (EuclideanSpace ℝ (Fin d))}
    (hCP : C ⊆ P) (hC : C.Nonempty) (hP : P.Nonempty) (u : EuclideanSpace ℝ (Fin d)) :
    directionalWidth C hC u ≤ directionalWidth P hP u := by
  exact sub_le_sub (Finset.sup'_mono (fun p => ⟪p, u⟫) hCP hC)
    (Finset.inf'_mono (fun p => ⟪p, u⟫) hCP hC)

/-- The directional width of a singleton is zero. -/
@[simp] lemma directionalWidth_singleton (p u : EuclideanSpace ℝ (Fin d)) :
    directionalWidth {p} (Finset.singleton_nonempty p) u = 0 := by
  simp [directionalWidth]

/-- Any nonempty finite point set is an `ε`-coreset of itself for `0 < ε < 1`. -/
lemma IsDirectionalWidthCoreset.self {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : P.Nonempty) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    IsDirectionalWidthCoreset P P ε := by
  refine ⟨hε₀, hε₁, hP, Finset.Subset.rfl, fun u _ => ?_⟩
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hε₀.le) (directionalWidth_nonneg hP u)

end Cslib.Algorithms.Lean.Geometry
