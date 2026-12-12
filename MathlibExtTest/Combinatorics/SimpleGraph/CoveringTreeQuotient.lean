/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CoveringTreeQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Block

open SimpleGraph SimpleGraph.CoverTrees Matrix
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted

-- K₄ minus edge 13. The two nontree edges act by different, noncommuting transpositions.
private def base : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬(i = 1 ∧ j = 3) ∧ ¬(i = 3 ∧ j = 1)
  symm := ⟨by intro i j h; grind⟩
  loopless := ⟨by simp⟩
private instance : DecidableRel base.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬(i = 1 ∧ j = 3) ∧ ¬(i = 3 ∧ j = 1)))
private abbrev S := Option (Fin 2)
private def twist (i j : Fin 4) : Equiv.Perm S :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then Equiv.swap none (some 0)
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then Equiv.swap (some 0) (some 1)
  else Equiv.refl _
private lemma reverse (i j : Fin 4) (_ : base.Adj i j) : (twist i j).symm = twist j i := by
  exact (by decide +kernel : ∀ x y : Fin 4, (twist x y).symm = twist y x) i j
private abbrev liftGraph := permutationLift base twist reverse

private def q : Matrix (Fin 8) (Fin 8) ℤ := !![
  3, 0, -1, 0, -1, 0, -1, 0; 0, 3, 0, -1, 0, -1, 0, -1;
  -1, 0, 2, 0, 1, 0, 0, 0; 0, -1, 0, 2, 1, -1, 0, 0;
  -1, 0, 1, 0, 3, 0, 0, -1; 0, -1, 1, -1, 0, 3, -1, 0;
  -1, 0, 0, 0, 0, -1, 2, 0; 0, -1, 0, 0, -1, 0, 0, 2]

-- Check the determinant with an integer triangular certificate, without enumerating trees.
private def u : Matrix (Fin 8) (Fin 8) ℤ := !![
  1, 0, 1, 0, 1, 0, 20, 23; 0, 1, 0, 1, -1, 3, 13, 60;
  0, 0, 3, 0, -2, 0, 8, -12; 0, 0, 0, 3, -3, 4, 16, 29;
  0, 0, 0, 0, 5, 0, 4, 47; 0, 0, 0, 0, 0, 5, 23, 45;
  0, 0, 0, 0, 0, 0, 48, 34; 0, 0, 0, 0, 0, 0, 0, 106]

private lemma allEntries (a b : Fin 8 → Fin 8 → ℤ)
    (ok : Finset.univ.filter (fun z : Fin 8 × Fin 8 => a z.1 z.2 ≠ b z.1 z.2) = ∅)
    (i j : Fin 8) : a i j = b i j := by
  by_contra h
  have mem : (i, j) ∈ Finset.univ.filter (fun z : Fin 8 × Fin 8 => a z.1 z.2 ≠ b z.1 z.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact Finset.notMem_empty _ (ok ▸ mem)

private lemma relative_det : (relative (liftGraph.lapMatrix ℤ)).det = 105 := by
  let e : Fin 8 ≃ Fin 4 × Fin 2 := (finProdFinEquiv (m := 4) (n := 2)).symm
  have eq : (relative (liftGraph.lapMatrix ℤ)).submatrix e e = q := by
    ext i j; exact allEntries (fun x y => relative (liftGraph.lapMatrix ℤ) (e x) (e y)) q
      (by decide +kernel) i j
  have upper : u.IsUpperTriangular := by
    intro i j h; change j < i at h
    simpa [h] using allEntries (fun x y => if y < x then u x y else 0)
      (fun _ _ => 0) (by decide +kernel) i j
  have lower : (q * u).IsLowerTriangular := by
    intro i j h; change i < j at h
    simpa [h] using allEntries (fun x y => if x < y then (q * u) x y else 0)
      (fun _ _ => 0) (by decide +kernel) i j
  have diagU : (∏ i, u i i) = 1144800 := by decide +kernel
  have diagT : (∏ i, (q * u) i i) = 120204000 := by decide +kernel
  rw [← det_of_isUpperTriangular upper] at diagU
  rw [← det_of_isLowerTriangular _ lower, det_mul, diagU] at diagT
  rw [← det_submatrix_equiv_self e, eq]; omega

example : numSpanningTrees base = 8 ∧ numSpanningTrees liftGraph = 280 := by
  have minor := kirchhoff_matrix_tree_lapMatrix base (0 : Fin 4)
  rw [← det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 4)), det_fin_three] at minor
  have eight : numSpanningTrees base = 8 := by
    have h : (numSpanningTrees base : ℤ) = 8 := minor.symm.trans (by decide +kernel)
    exact_mod_cast h
  have prod := spanning_tree_product base liftGraph (isCover_permutationLift base twist reverse)
  rw [eight, relative_det] at prod
  norm_num at prod; exact ⟨eight, by omega⟩

-- The canonical double cover of a triangle has six spanning trees.
example : numSpanningTrees (⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover = 6 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have minor := kirchhoff_matrix_tree_lapMatrix G (0 : Fin 3)
  rw [← det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 3)), det_fin_two] at minor
  have three : numSpanningTrees G = 3 := by
    have h : (numSpanningTrees G : ℤ) = 3 := minor.symm.trans (by decide +kernel)
    exact_mod_cast h
  have prod := bipartite_double_count G
  have four : (G.degMatrix ℤ + G.adjMatrix ℤ).det = 4 := by rw [det_fin_three]; decide +kernel
  rw [three, four] at prod; change numSpanningTrees G.bipartiteDoubleCover = 6
  omega

-- A connected base need not have a connected two-cover: K₂ lifts to two disjoint edges.
example : numSpanningTrees (⊤ : SimpleGraph (Fin 2)).bipartiteDoubleCover = 0 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have h := bipartite_double_count G
  have zero : (G.degMatrix ℤ + G.adjMatrix ℤ).det = 0 := by rw [det_fin_two]; decide +kernel
  rw [zero, mul_zero] at h; change numSpanningTrees G.bipartiteDoubleCover = 0; omega
