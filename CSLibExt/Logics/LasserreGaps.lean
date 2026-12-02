/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Integrality gaps at the penultimate Lasserre level

Index cube vertices and squarefree monomials by subsets of the variables. Moment matrices and
shifts use union of index sets because Boolean monomials multiply modulo `xᵢ² = xᵢ`. Moments
and the signed vertex weights of the gap criterion are different coordinates.

Source: Kurpisz, Leppänen and Mastrolilli, *On the hardest problem formulations for the 0/1
Lasserre hierarchy*, arXiv:1510.01891v1, §§2 and 4. The constrained gap uses a feasible vertex
as well as a strict improvement over every feasible vertex; empty integer hulls are not gaps
relative to a finite integral optimum here.
-/

@[expose] public section

namespace Cslib.Logic.LasserreGaps

/-- A vertex consists of the indices of coordinates equal to one. -/
abbrev Vertex (n : ℕ) := Finset (Fin n)

/-- A real moment vector, indexed by squarefree monomials. -/
abbrev Moments (n : ℕ) := Vertex n → ℝ

/-- The row indices at level `t` are the monomials of degree at most `t`. -/
abbrev Row (n t : ℕ) := {I : Vertex n // I.card ≤ t}

variable {n m : ℕ}

/-- The moment of the product of the two indexing monomials, with repeated variables collapsed. -/
def momentMatrix (t : ℕ) (y : Moments n) : Matrix (Row n t) (Row n t) ℝ :=
  fun I J ↦ y (I.val ∪ J.val)

/-- An affine constraint or objective, with an explicit intercept. -/
structure Affine (n : ℕ) where
  intercept : ℝ
  slope : Fin n → ℝ

/-- Value of an affine form at a Boolean vertex. -/
noncomputable def Affine.value (a : Affine n) (J : Vertex n) : ℝ :=
  a.intercept + ∑ i ∈ J, a.slope i

/-- Linearization of an affine form times the monomial `I`; this is the shift `g * y`. -/
noncomputable def Affine.shift (a : Affine n) (y : Moments n) (I : Vertex n) : ℝ :=
  a.intercept * y I + ∑ i, a.slope i * y (insert i I)

/-- Moment vector associated with evaluation at a single cube vertex. -/
noncomputable def vertexMoments (J : Vertex n) : Moments n := fun I ↦ if I ⊆ J then 1 else 0

/-- A point evaluation gives a positive semidefinite moment matrix at every level: its entries
are the pairwise products of the monomial values at that point. -/
theorem momentMatrix_vertexMoments (t : ℕ) (J : Vertex n) :
    (momentMatrix t (vertexMoments J)).PosSemidef := by
  classical
  let v : Row n t → ℝ := fun I ↦ vertexMoments J I.val
  have he : momentMatrix t (vertexMoments J) = Matrix.vecMulVec v (star v) := by
    ext I K
    by_cases hI : I.val ⊆ J <;> by_cases hK : K.val ⊆ J <;>
      simp [momentMatrix, vertexMoments, Matrix.vecMulVec, v, Finset.union_subset_iff, hI, hK]
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- At a cube vertex the shift is evaluation of the premise times evaluation of the monomial. -/
theorem Affine.shift_vertexMoments (a : Affine n) (J I : Vertex n) :
    a.shift (vertexMoments J) I = a.value J * vertexMoments J I := by
  classical
  by_cases h : I ⊆ J
  · simp [Affine.shift, Affine.value, vertexMoments, Finset.insert_subset_iff, h]
  · simp [Affine.shift, vertexMoments, Finset.insert_subset_iff, h]

/-- The normalized moment and localizing matrices from Definition 1. With a nonempty family
of constraints the ordinary matrix uses `t+1`; with no constraints it uses `t`. A full
moment vector is a convenient representation; the matrices see only their truncated entries. -/
def ConstrainedFeasible (t : ℕ) (g : Fin m → Affine n) (y : Moments n) : Prop :=
  y ∅ = 1 ∧ (momentMatrix (t + if m = 0 then 0 else 1) y).PosSemidef ∧
    ∀ j, (momentMatrix t ((g j).shift y)).PosSemidef

/-- A feasible integral vertex and a strict improvement at a level where the affine objective
uses only available moments. In Definition 1 the moment cutoff is `2(t+d)`, with `d = 0` for
an empty constraint family and `d = 1` otherwise. Thus a nonzero slope may use its singleton
moment except when both the level and the number of constraints are zero. -/
def LinearGap (t : ℕ) (f : Affine n) (g : Fin m → Affine n) : Prop :=
  (t = 0 → m = 0 → ∀ i, f.slope i = 0) ∧
  (∃ I, ∀ j, 0 ≤ (g j).value I) ∧ ∃ y, ConstrainedFeasible t g y ∧
    ∀ I, (∀ j, 0 ≤ (g j).value I) → f.shift y ∅ < f.value I

/-- A single-vertex-cutting inequality is negative at one vertex and strictly positive at
*every* other vertex. Merely having a unique violating vertex does not suffice. -/
def SingleVertexCutting (g : Affine n) : Prop :=
  ∃ K, g.value K < 0 ∧ ∀ J, J ≠ K → 0 < g.value J

/-- The positive normalized vertex weights of Theorem 6, including the reciprocal-sum
condition on each signed constraint and the strict integral objective comparison. -/
def WeightCriterion (f : Affine n) (g : Fin m → Affine n) : Prop :=
  ∃ w : Vertex n → ℝ, (∀ I, 0 < w I) ∧ (∑ I, w I) = 1 ∧
    (∀ j, (∃ K, (g j).value K * w K < 0 ∧ ∀ I, I ≠ K → 0 < (g j).value I * w I) ∧
      (∑ I, ((g j).value I * w I)⁻¹) ≤ 0) ∧
    ∀ I, (∀ j, 0 ≤ (g j).value I) → (∑ J, w J * f.value J) < f.value I

/-- The weight criterion forces each inequality to cut exactly one vertex strictly. -/
theorem WeightCriterion.singleVertexCutting {f : Affine n} {g : Fin m → Affine n}
    (h : WeightCriterion f g) (j : Fin m) : SingleVertexCutting (g j) := by
  obtain ⟨w, hw, _, hs, _⟩ := h
  obtain ⟨K, hK, hrest⟩ := (hs j).1
  exact ⟨K, neg_of_mul_neg_left hK (hw K).le, fun I hi ↦ pos_of_mul_pos_left (hrest I hi) (hw I).le⟩

/-- For an unconstrained multilinear polynomial, its squarefree coefficient at `I` is `f I`.
At a vertex `J` only the monomials `I ⊆ J` survive. -/
noncomputable def cubeValue (f : Vertex n → ℝ) (J : Vertex n) : ℝ := ∑ I ∈ J.powerset, f I

/-- Unconstrained strict gap: no shift, and the moment matrix uses `t` (not `t+1`). The
objective may use only moments of degree at most `2t`, as in the truncated relaxation. -/
def UnconstrainedGap (t : ℕ) (f : Vertex n → ℝ) : Prop :=
  (∀ I, 2 * t < I.card → f I = 0) ∧ ∃ y : Moments n, y ∅ = 1 ∧ (momentMatrix t y).PosSemidef ∧
    ∀ J, (∑ I, f I * y I) < cubeValue f J

end Cslib.Logic.LasserreGaps
