/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialSet.SimplexCycleBasis
import Mathlib.Tactic

/-! # The fourth triangle of a tetrahedral graph

The three triangle cycles containing vertex zero form the marked basis. The fourth,
which avoids zero, represents their signed sum rather than an independent fourth class.
-/
open CategoryTheory SimplexFaceChains Finset SSet
open scoped Simplicial
noncomputable section

namespace TetrahedronCycles

private abbrev H := ((Δ[3] : SSet.{0}).skeleton 2 : SSet).homology (ModuleCat.of ℤ ℤ) 1

private abbrev face : Face 3 3 := RelEmbedding.refl _

private abbrev shift {k : ℕ} (s : Face 3 k) := s.trans (Fin.succOrderEmb 3)

private abbrev tri := shift face

private abbrev z : (boundary 4 1).ker := ⟨boundary 4 2 (gen tri), boundary_boundary ..⟩

private def fourth : H := (topCycle 3 0).symm z

private def marked (j : Fin 3) : H := (skeletonTop 3 0).symm (gen (delete face j))

private lemma distinct (e : Face 3 2) (j : Fin 3) :
    gen (delete tri j) (shift e) = gen (delete face j) e := by
  classical
  have iff : delete tri j = shift e ↔ delete face j = e := by
    constructor
    · intro h; apply RelEmbedding.ext; intro i
      exact Fin.succ_injective _ (DFunLike.congr_fun h i)
    · rintro rfl; rfl
  simp only [gen, Finsupp.single_apply, iff]

private lemma read_fourth : skeletonTop 3 0 fourth = boundary 3 2 (gen face) := by
  rw [skeletonTop_apply, fourth, AddEquiv.apply_symm_apply]; ext e
  rw [cycleCoordinates_apply]; change boundary 4 2 (gen tri) (shift e) = _
  rw [boundary_gen, boundary_gen]; simp [Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (distinct e 0) (congrArg Neg.neg (distinct e 1)))
    (distinct e 2)

example : fourth = marked 0 - marked 1 + marked 2 := by
  apply (skeletonTop 3 0).injective
  simp only [map_add, map_sub, marked, LinearEquiv.apply_symm_apply, read_fourth, boundary_gen]
  simp [Fin.sum_univ_three, sub_eq_add_neg]

example : fourth ≠ 0 := by
  intro h
  have coeff := DFunLike.congr_fun read_fourth (delete face 1)
  rw [h, map_zero] at coeff
  have h₀ : delete face 0 ≠ delete face 1 := fun e ↦ by
    have := DFunLike.congr_fun e 0; exact (by decide : (1 : Fin 3) ≠ 0) this
  have h₂ : delete face 2 ≠ delete face 1 := fun e ↦ by
    have := DFunLike.congr_fun e 1; exact (by decide : (1 : Fin 3) ≠ 2) this
  simp [boundary_gen, Fin.sum_univ_three, gen, h₀, h₂] at coeff

-- Attaching the triangles kills even the nonzero fourth class.
example : SSet.homologyMap (Subcomplex.homOfLE ((Δ[3] : SSet.{0}).skeleton.monotone
    (show 2 ≤ 3 by decide))) (ModuleCat.of ℤ ℤ) 1 fourth = 0 := by
  have iso := skeletonOffTop 3 2 0 (by decide)
  have eq := iso.eq_zero_of_tgt
    (SSet.homologyMap (Subcomplex.homOfLE ((Δ[3] : SSet.{0}).skeleton.monotone
    (show 2 ≤ 3 by decide))) (ModuleCat.of ℤ ℤ) 1)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) fourth

-- All five vertices survive in the zero-skeleton, but only four differences survive reduction.
example : Module.finrank ℤ (LinearMap.ker ((((Δ[4] : SSet.{0}).skeleton 1 : SSet).homology₀ε
    (ModuleCat.of ℤ ℤ)).hom)) = 4 :=
  (vertexReduced 4).finrank_eq.trans ((chainRank 4 1).trans (by decide))

-- Four independent 2-cycles in the 2-skeleton of the 4-simplex (one tetrahedron per generator).
example : Module.finrank ℤ ↑(((Δ[4] : SSet.{0}).skeleton 3 : SSet).homology (C := ModuleCat ℤ)
    (ModuleCat.of ℤ ℤ) 2) = 4 :=
  (skeletonTop 4 1).finrank_eq.trans ((chainRank 4 3).trans (by decide))
-- The singleton face selecting vertex 2 of the opposite facet represents [3] − [0],
-- not its negative and not the class of vertex 2 in the full five-vertex skeleton.
private def third : Face 4 1 := OrderEmbedding.ofStrictMono (fun _ ↦ 2)
  (fun i j h ↦ (not_lt_of_ge (by omega) h).elim)
example : ((vertexReduced 4).symm (gen third)).val = vertexClass 4 3 - vertexClass 4 0 :=
  vertexReduced_symm_gen 4 third
end TetrahedronCycles
