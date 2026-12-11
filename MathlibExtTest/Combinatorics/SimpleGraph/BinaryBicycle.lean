/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BinaryBicycle
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

open SimpleGraph Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
  (numSpanningTrees kirchhoff_matrix_tree_lapMatrix)

-- A triangle 012 and a square 0345 meet at 0, with one pendant edge 06.
private abbrev mixed := fromRel (fun a b : Fin 7 => (a.val, b.val) ∈
  ([(0, 1),(1, 2),(2, 0),(0, 3),(3, 4),(4, 5),(5, 0),(0, 6)] : List (ℕ × ℕ)))
private abbrev edge (a b : Fin 7) (h : mixed.Adj a b) : mixed.edgeSet := ⟨s(a, b), h⟩
private abbrev square := edge 3 4 (by decide)
private abbrev tri := edge 1 2 (by decide)
private abbrev bridge := edge 0 6 (by decide)
private abbrev sqLabel (v : Fin 7) : ZMod 2 := if v = 3 ∨ v = 5 then 1 else 0
private abbrev triLabel (v : Fin 7) : ZMod 2 := if v = 1 ∨ v = 2 then 1 else 0
private abbrev leafLabel (v : Fin 7) : ZMod 2 := if v = 6 then 1 else 0
private abbrev triangleFlow (e : mixed.edgeSet) : ZMod 2 := if 1 ∈ e.val ∨ 2 ∈ e.val then 1 else 0
private abbrev B := mixed.binaryBoundaryMatrix

-- The three types occur in the same graph. The square supplies a bicycle, the
-- triangle supplies a principal flow, and the pendant edge itself is a cut.
example : (∃ z ∈ mixed.binaryBicycleSpace, z square = 1) ∧
    (B *ᵥ triangleFlow = 0 ∧ Pi.single tri 1 - triangleFlow ∈ LinearMap.range Bᵀ.mulVecLin ∧
      triangleFlow tri = 1) ∧ (Pi.single bridge 1 : mixed.edgeSet → ZMod 2) ∈
        LinearMap.range Bᵀ.mulVecLin := by
  refine ⟨⟨Bᵀ *ᵥ sqLabel, ⟨?_, ⟨sqLabel, rfl⟩⟩, by decide +kernel⟩,
    ⟨?_, ⟨triLabel,?_⟩, by decide +kernel⟩, ⟨leafLabel,?_⟩⟩
  · funext v; revert v; decide +kernel
  · funext v; revert v; decide +kernel
  · funext e; revert e; decide +kernel
  · funext e; revert e; decide +kernel

-- Singling out edge 34 has no flow–cut splitting: this is not just failure
-- to find a particular cut labeling.
example : ¬∃ y : mixed.edgeSet → ZMod 2, B *ᵥ y = 0 ∧
    Pi.single square 1 - y ∈ LinearMap.range Bᵀ.mulVecLin := by
  obtain h | h := principal_edge_tripartition mixed square
  · exact h.2
  · have flow : B *ᵥ (Bᵀ *ᵥ sqLabel) = 0 := by funext v; revert v; decide +kernel
    have z := h.1 (Bᵀ *ᵥ sqLabel) ⟨flow, ⟨sqLabel, rfl⟩⟩
    exact False.elim ((by decide +kernel : (Bᵀ *ᵥ sqLabel) square ≠ 0) z)

-- K₄ has four bicycles (including zero); the rooted system has four solutions,
-- regardless of the choice of root.
private lemma fourBikes (r : Fin 4) :
    Nat.card (⊤ : SimpleGraph (Fin 4)).binaryBicycleSpace = 4 := by
  rw [card_binaryBicycleSpace _ connected_top r]; revert r; decide +kernel

-- Triangle: odd tree count; deleting a single edge leaves an odd tree count.
-- The grounded cut projection on the 01 singleton is nontrivial, with 0 at 01.
private abbrev triangle := (⊤ : SimpleGraph (Fin 3))
private abbrev e₀ : triangle.edgeSet := ⟨s(0, 1), by decide⟩
private lemma oddTri : Odd (numSpanningTrees triangle) := by
  have eq := kirchhoff_matrix_tree_lapMatrix triangle (2 : Fin 3)
  let f (i : Fin 2) : {x : Fin 3 // x ≠ 2} :=
    ⟨i.castSucc, (by decide : ∀ i : Fin 2, i.castSucc ≠ 2) i⟩
  let e := Equiv.ofBijective f (by
    dsimp [Function.Bijective, Function.Injective, Function.Surjective, f]; decide +kernel)
  rw [← det_submatrix_equiv_self e, det_fin_two] at eq
  have v : (e 0).val = 0 := rfl; have w : (e 1).val = 1 := rfl
  simp only [submatrix_apply, v, w] at eq
  have det : numSpanningTrees triangle = 3 := by
    have value := (by decide +kernel : triangle.lapMatrix ℤ 0 0 * triangle.lapMatrix ℤ 1 1 -
      triangle.lapMatrix ℤ 0 1 * triangle.lapMatrix ℤ 1 0 = 3)
    rw [value] at eq; exact_mod_cast eq.symm
  rw [det]; decide

example : Odd (numSpanningTrees (triangle.deleteEdges {e₀.val})) := by
  apply (odd_spanningTrees_delete_iff_projection triangle oddTri (2 : Fin 3) e₀).mpr
  -- An explicit left inverse avoids computing the noncomputable matrix inverse.
  let n := triangle.binaryBoundaryMatrix.submatrix (Subtype.val : {i : Fin 3 // i ≠ 2} → _) id
  have self : (n*nᵀ)*(n*nᵀ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  change (nᵀ * (n*nᵀ)⁻¹ * n) e₀ e₀ = 0
  rw [inv_eq_left_inv self]; decide +kernel

-- The neutral input on K₄ has exactly four decompositions, not just the zero
-- decomposition: the allowed flow (and hence its complementary cut) can be any bicycle.
example : let G : SimpleGraph (Fin 4) := ⊤
    Nat.card {y : G.edgeSet → ZMod 2 // G.binaryBoundaryMatrix *ᵥ y = 0 ∧
      (0 : G.edgeSet → ZMod 2) - y ∈ LinearMap.range G.binaryBoundaryMatrixᵀ.mulVecLin} = 4 := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  have count := G.card_flow_cut_splittings 0
  simp only [dotProduct_zero, implies_true, ↓reduceIte] at count
  have dim := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := G.binaryBicycleSpace)
  rw [Nat.card_zmod] at dim
  exact count.trans (dim.symm.trans (fourBikes 0))

-- Grounding the only vertex gives a zero-by-zero matrix and one bicycle (the empty set).
example : Nat.card (⊤ : SimpleGraph (Fin 1)).binaryBicycleSpace = 1 := by
  rw [card_binaryBicycleSpace _ connected_top (0 : Fin 1)]; decide +kernel
