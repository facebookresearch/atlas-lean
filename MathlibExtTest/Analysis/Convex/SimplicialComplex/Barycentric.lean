/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.Barycentric
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Tests for barycentric coordinates on finite simplicial complexes

Test complexes: the full simplex and the boundary of the simplex on an affinely independent
finite set, and the triangle with vertices `(0, 0)`, `(1, 0)` and `(0, 1)` in the Euclidean
plane. The boundary of the triangle has compact, closed underlying space, and the
barycentric coordinates of a vertex are `1` there and `0` at every other point.
-/

@[expose] public section

namespace MathlibExtTest.SimplicialComplex

open Geometry Geometry.SimplicialComplex

section Constructions

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The full simplex on an affinely independent finite set `S`: its faces are the nonempty
subsets of `S`. -/
def simplexComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    SimplicialComplex ℝ E where
  faces := {t | t.Nonempty ∧ t ⊆ S}
  isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hut hu => ⟨hu, hut.trans ht.2⟩⟩
  indep ht := hS.mono (Finset.coe_subset.2 ht.2)
  inter_subset_convexHull ht hu := by
    rw [← (hS.convexHull_inter ht.2 hu.2)]

/-- The boundary of the simplex on an affinely independent finite set `S`: its faces are the
nonempty proper subsets of `S`. -/
def boundaryComplex (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    SimplicialComplex ℝ E where
  faces := {t | t.Nonempty ∧ t ⊂ S}
  isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hut hu => ⟨hu, lt_of_le_of_lt hut ht.2⟩⟩
  indep ht := hS.mono (Finset.coe_subset.2 ht.2.subset)
  inter_subset_convexHull ht hu := by
    rw [← (hS.convexHull_inter ht.2.subset hu.2.subset)]

theorem simplexComplex_faces_finite (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    (simplexComplex S hS).faces.Finite :=
  S.powerset.finite_toSet.subset fun _ ht => Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2)

theorem boundaryComplex_faces_finite (S : Finset E) (hS : AffineIndependent ℝ ((↑) : S → E)) :
    (boundaryComplex S hS).faces.Finite :=
  S.powerset.finite_toSet.subset fun _ ht =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2.subset)

end Constructions

/-- The vertex set `{(0, 0), (1, 0), (0, 1)}` of a triangle in the Euclidean plane. -/
noncomputable def triangle : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 0], !₂[1, 0], !₂[0, 1]}

theorem triangle_indep : AffineIndependent ℝ ((↑) : triangle → EuclideanSpace ℝ (Fin 2)) := by
  have h3 : AffineIndependent ℝ ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]] := by
    rw [affineIndependent_iff_not_collinear_set]
    rw [collinear_iff_of_mem (p₀ := !₂[(0 : ℝ), 0]) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv !₂[1, 0] (by simp)
    obtain ⟨s, hs⟩ := hv !₂[0, 1] (by simp)
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hr
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hr
    have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hs
    simp only [Fin.isValue, Matrix.cons_val_zero, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, add_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_eq_mul]
      at h1 h2 h4
    rcases h2 with h2 | h2
    · simp [h2] at h1
    · simp [h2] at h4
  have h := h3.range
  have e : Set.range ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]] =
      ((triangle : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, triangle, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp
    tauto
  rw [e] at h
  exact h

theorem triangle_ne₁ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 0] := fun h => by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h

theorem triangle_ne₂ : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 0] := fun h => by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h

theorem triangle_ne₁₂ : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] := fun h => by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h

theorem triangle_card : triangle.card = 3 := by
  rw [triangle, Finset.card_insert_of_notMem, Finset.card_pair triangle_ne₁₂.symm]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨triangle_ne₁.symm, triangle_ne₂.symm⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- The barycentric coordinates of a vertex `v` are `1` at `v` and `0` at every other point. -/
theorem baryCoord_vertex {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {v : E}
    (hv : {v} ∈ K.faces) :
    baryCoord hK ⟨v, K.subset_space hv (Finset.mem_singleton_self v)⟩ v = 1 ∧
      ∀ u ≠ v, baryCoord hK ⟨v, K.subset_space hv (Finset.mem_singleton_self v)⟩ u = 0 := by
  classical
  have h := baryCoord_eq_of_mem_simplexWeights hK (x := ⟨v, K.subset_space hv
    (Finset.mem_singleton_self v)⟩) hv (w := fun u => if u = v then 1 else 0)
    ⟨fun u => by by_cases hu : u = v <;> simp [hu], fun u hu => by simpa using hu, by simp⟩
    (by simp)
  rw [h]
  exact ⟨by simp, fun u hu => by simp [hu]⟩

example : IsCompact (boundaryComplex triangle triangle_indep).space :=
  isCompact_space (boundaryComplex_faces_finite _ _)

example : IsClosed (boundaryComplex triangle triangle_indep).space :=
  isClosed_space (boundaryComplex_faces_finite _ _)

theorem singleton_mem_boundaryComplex : ({!₂[1, 0]} : Finset (EuclideanSpace ℝ (Fin 2))) ∈
    (boundaryComplex triangle triangle_indep).faces := by
  refine ⟨Finset.singleton_nonempty _, Finset.ssubset_iff_subset_ne.2 ⟨by simp [triangle], ?_⟩⟩
  intro h
  have : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ ({!₂[1, 0]} : Finset _) := h ▸ by simp [triangle]
  exact triangle_ne₁ (Finset.mem_singleton.1 this).symm

example : baryCoord (boundaryComplex_faces_finite triangle triangle_indep)
    ⟨!₂[1, 0], (boundaryComplex triangle triangle_indep).subset_space
      singleton_mem_boundaryComplex (Finset.mem_singleton_self _)⟩ !₂[0, 0] = 0 :=
  (baryCoord_vertex _ singleton_mem_boundaryComplex).2 _ triangle_ne₁.symm

end MathlibExtTest.SimplicialComplex
