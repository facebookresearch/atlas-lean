/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.CubeHomology
import MathlibExt.AlgebraicTopology.CellularHomology.CubeFaceRelations

open CubeFacePairing Finsupp CategoryTheory
open scoped Matrix

noncomputable section

-- The twisted seam reverses y without shifting the point on the independent x-circle.
example (x y : Segment) : productHomeo true (point true x y high) =
    ((x.1 : AddCircle (1 : ℝ)), Quot.mk (squareRel true) (reverse y, low)) := by
  rw [last_seam]; exact productHomeo_mk true x (reverse y) low

-- Distinct interior first coordinates stay distinct, even in the twisted quotient.
example (t : Bool) (x x' y z y' z' : Segment) (hx : x.1 < 1) (hx' : x'.1 < 1)
    (hne : x ≠ x') : point t x y z ≠ point t x' y' z' := by
  intro h
  have e := congrArg (fun v => ((productHomeo t) v).1) h
  simp only [point, productHomeo_mk] at e
  apply hne; apply Subtype.ext
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1) ⟨x.2.1, by simpa using hx⟩
    ⟨x'.2.1, by simpa using hx'⟩).mp e

-- The two faces across the last seam have opposite marked orientations only after twisting.
example : let q : Face := (.free, .free, .hi)
    projection true q (square 2) = -1 ∧ projection false q (square 2) = 1 ∧
      projection true (.hi, .free, .free) (square 0) = 1 := by decide

-- An upper copy of the reversed edge with coefficient -3 becomes +3 in the signed quotient.
example : let q : Face := (.lo, .free, .hi)
    faceQuotient true (Submodule.Quotient.mk (single q (-3 : ℤ))) = single (edge 1) 3 := by
  intro q; rw [faceQuotient_mk, Finsupp.smul_single, smul_eq_mul]; rfl

-- The two horizontal square copies cancel in the twisted marked group and add in the torus.
example : let face (k : Slot) : Faces := single (.free, .free, k) 1
    fold true (face .hi + face .lo) = 0 ∧
      fold false (face .hi + face .lo) = single (square 2) 2 := by
  intro face; dsimp only [face]; constructor <;> rw [map_add, fold_single, fold_single,
    one_smul, one_smul]
  · change single (square 2) (-1 : ℤ) + single (square 2) 1 = 0; rw [← single_add]; simp
  · change single (square 2) (1 : ℤ) + single (square 2) 1 = _; rw [← single_add]; rfl

-- The oriented boundary cannot be computed by adding absolute incidence numbers.
example : (chains true).d 3 2 (-3 : ℤ) = ![0, 0, -6] ∧
    (chains false).d 3 2 (-3 : ℤ) = 0 := by
  constructor <;> rw [chains_d, boundary₃] <;> ext i <;> fin_cases i <;> rfl

example : (chains true).d 2 1 ![-2, 4, 7] = ![0, -4, 0] := by
  rw [chains_d, boundary₂]; rfl

-- Different marked edge cycles differing by an even middle coefficient represent one class.
example : edgeClass ![4, -3, 7] = edgeClass ![4, 5, 7] ∧
    edgeClass ![4, -3, 7] ≠ edgeClass ![4, 4, 7] := by
  constructor
  · apply twistedH₁.injective; rw [twistedH₁_edge, twistedH₁_edge]; decide
  · intro h; have e := congrArg twistedH₁ h; rw [twistedH₁_edge, twistedH₁_edge] at e
    exact (by decide : ((4, 7), (-3 : ZMod 2)) ≠ (((4, 7) : ℤ × ℤ), (4 : ZMod 2))) e

-- In degree two it is the last square, not the middle square, that is two-torsion.
example : squareClass (0, 1) ≠ 0 ∧ (2 : ℤ) • squareClass (0, 1) = 0 ∧
    (2 : ℤ) • squareClass (1, 0) ≠ 0 := by
  have read (b c : ℤ) := twistedH₂_square b c
  constructor
  · intro h; have e := congrArg twistedH₂ h; rw [read, map_zero] at e
    exact (by decide : ((0 : ℤ), (1 : ZMod 2)) ≠ 0) e
  constructor
  · apply twistedH₂.injective; rw [map_zsmul, read, map_zero]; decide
  · intro h; have e := congrArg twistedH₂ h; rw [map_zsmul, read, map_zero] at e
    exact (by decide : (2 : ℤ) • ((1 : ℤ), (0 : ZMod 2)) ≠ 0) e

-- The same volume coordinates distinguish the two pairings in top degree.
example : ∃ x : (chains false).homology 3, x ≠ 0 := by
  refine ⟨(straightHomology 3).inv (1 : ℤ), ?_⟩; intro h
  have e := congrArg (straightHomology 3).hom h; rw [Iso.inv_hom_id_apply, map_zero] at e
  exact one_ne_zero e

example (x : (chains true).homology 3) : x = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp twistedH₃).elim ..
