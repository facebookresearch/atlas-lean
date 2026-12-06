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
Lasserre hierarchy*, Math. Oper. Res. 42(1) (2017), doi:10.1287/moor.2016.0797; numbering of
arXiv:1510.01891v1, §§2 and 4. The constrained gap uses a feasible vertex as well as a strict
improvement over every feasible vertex; empty integer hulls are not gaps relative to a finite
integral optimum here.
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

/-- The moment matrix `M_t(y)`: its entry at rows `I` and `J`, monomials of degree at most `t`,
is `y_{I ∪ J}`, the moment of the product of the two monomials with repeated variables
collapsed. -/
def momentMatrix (t : ℕ) (y : Moments n) : Matrix (Row n t) (Row n t) ℝ :=
  fun I J ↦ y (I.val ∪ J.val)

/-- An affine constraint or objective `b + ∑ᵢ aᵢxᵢ`, with intercept `b` and slopes `aᵢ`. -/
structure Affine (n : ℕ) where
  intercept : ℝ
  slope : Fin n → ℝ

/-- Value of an affine form at a Boolean vertex `J`: `b + ∑_{i ∈ J} aᵢ` for intercept `b` and
slopes `aᵢ`. -/
noncomputable def Affine.value (a : Affine n) (J : Vertex n) : ℝ :=
  a.intercept + ∑ i ∈ J, a.slope i

/-- The shift `g * y` of a moment vector by an affine form `g = g₀ + ∑ᵢ gᵢ xᵢ`: its entry at the
monomial `I` is `g₀ · y_I + ∑ᵢ gᵢ · y_{I ∪ {i}}`, the linearization of `g` times `I`. -/
noncomputable def Affine.shift (a : Affine n) (y : Moments n) (I : Vertex n) : ℝ :=
  a.intercept * y I + ∑ i, a.slope i * y (insert i I)

/-- Moment vector of evaluation at the cube vertex `J`: its entry at `I` is `1` if `I ⊆ J` and
`0` otherwise. -/
noncomputable def vertexMoments (J : Vertex n) : Moments n := fun I ↦ if I ⊆ J then 1 else 0

/-- A point evaluation gives a positive semidefinite moment matrix at every level: its entries
are the pairwise products of the monomial values at that point. -/
theorem momentMatrix_vertexMoments_posSemidef (t : ℕ) (J : Vertex n) :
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

/-- Feasibility at level `t` (Kurpisz, Leppänen and Mastrolilli, Math. Oper. Res. 42(1) (2017),
Definition 1, numbered as in arXiv:1510.01891v1): `y_∅ = 1`, the moment matrix `M_{t+d}(y)` is
positive semidefinite, where `d = 0` when there are no constraints and `d = 1` otherwise, and the
localizing matrix `M_t(g_j * y)` is positive semidefinite for every constraint `g_j`. A full moment
vector is a convenient representation; the matrices see only their truncated entries. -/
def ConstrainedFeasible (t : ℕ) (g : Fin m → Affine n) (y : Moments n) : Prop :=
  y ∅ = 1 ∧ (momentMatrix (t + if m = 0 then 0 else 1) y).PosSemidef ∧
    ∀ j, (momentMatrix t ((g j).shift y)).PosSemidef

/-- A strict integrality gap at level `t` for the affine objective `f = f₀ + ∑ᵢ fᵢ xᵢ` under the
constraints `g`: some vertex satisfies every constraint, and some `y` with
`ConstrainedFeasible t g y` has `f₀ · y_∅ + ∑ᵢ fᵢ · y_{i} < f(x_I)` for every feasible vertex
`I`. With `t = 0` and no constraints every slope `fᵢ` must be zero: there the moment cutoff
`2(t+d)` of Definition 1 of Math. Oper. Res. 42(1) (2017), numbered as in arXiv:1510.01891v1,
is zero, so only `y_∅` is available. -/
def LinearGap (t : ℕ) (f : Affine n) (g : Fin m → Affine n) : Prop :=
  (t = 0 → m = 0 → ∀ i, f.slope i = 0) ∧
  (∃ I, ∀ j, 0 ≤ (g j).value I) ∧ ∃ y, ConstrainedFeasible t g y ∧
    ∀ I, (∀ j, 0 ≤ (g j).value I) → f.shift y ∅ < f.value I

/-- A single-vertex-cutting inequality is negative at one vertex and strictly positive at
*every* other vertex. Merely having a unique violating vertex does not suffice. -/
def SingleVertexCutting (g : Affine n) : Prop :=
  ∃ K, g.value K < 0 ∧ ∀ J, J ≠ K → 0 < g.value J

/-- The weight criterion of Theorem 6 of Kurpisz, Leppänen and Mastrolilli, Math. Oper. Res.
42(1) (2017), numbered as in arXiv:1510.01891v1 (conditions (14)–(19)): weights `w_I > 0` on the
vertices with `∑_I w_I = 1` such that, for each constraint `g_j`, exactly one vertex `K` has
`g_j(x_K) · w_K < 0` and every other vertex `I` has `g_j(x_I) · w_I > 0`; for each constraint
`g_j`, `∑_I 1 / (g_j(x_I) · w_I) ≤ 0`; and `∑_J w_J · f(x_J) < f(x_I)` for every feasible
vertex `I`. -/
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

/-- The value at the vertex `x_J` of the multilinear polynomial with coefficients `f`:
`∑_{I ⊆ J} f_I`, since at `x_J` only the monomials `I ⊆ J` survive. -/
noncomputable def cubeValue (f : Vertex n → ℝ) (J : Vertex n) : ℝ := ∑ I ∈ J.powerset, f I

/-- Unconstrained strict gap at level `t` for the multilinear objective with coefficients `f`:
`f_I = 0` whenever `|I| > 2t`, and some `y` with `y_∅ = 1` and `M_t(y)` positive semidefinite
has `∑_I f_I · y_I < f(x_J)` at every vertex `J`. There is no shift, and the moment matrix
uses `t`, not `t + 1`. -/
def UnconstrainedGap (t : ℕ) (f : Vertex n → ℝ) : Prop :=
  (∀ I, 2 * t < I.card → f I = 0) ∧ ∃ y : Moments n, y ∅ = 1 ∧ (momentMatrix t y).PosSemidef ∧
    ∀ J, (∑ I, f I * y I) < cubeValue f J

end Cslib.Logic.LasserreGaps
