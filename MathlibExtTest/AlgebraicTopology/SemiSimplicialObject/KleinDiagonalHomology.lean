/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.KleinDiagonalGluing
import MathlibExt.AlgebraicTopology.SemiSimplicialObject.KleinDiagonalHomology

/-! # Ordinary-import checks on the two-triangle Klein bottle -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology KleinDiagonal

example (j : Fin 3) (f : Fin 1 ↪o Fin 2) :
    raw .upper (f.trans (Fin.succAboveOrderEmb j)) =
      raw .lower (f.trans (Fin.succAboveOrderEmb (oppositeSide j))) := seam j f
local notation "skip" j:arg => Fin.succAboveOrderEmb (j : Fin 3)

example (f : Fin 2 ↪o Fin 2) : raw .upper (f.trans (skip 0)) = raw .lower (f.trans (skip 1)) := by
  have h : oppositeSide 0 = 1 := by rw [oppositeSide_eq]; decide
  simpa only [h] using seam 0 f
example (f : Fin 2 ↪o Fin 2) : raw .upper (f.trans (skip 1)) = raw .lower (f.trans (skip 2)) := by
  have h : oppositeSide 1 = 2 := by rw [oppositeSide_eq]; decide
  simpa only [h] using seam 1 f
example (f : Fin 2 ↪o Fin 2) : raw .upper (f.trans (skip 2)) = raw .lower (f.trans (skip 0)) := by
  have h : oppositeSide 2 = 0 := by rw [oppositeSide_eq]; decide
  simpa only [h] using seam 2 f
example (t : Triangle) (j : Fin 3) : gluingEquiv 1 (Quot.mk (Seam 1) (t, skip j)) = sides t j := by
  rw [← raw_eq, gluing_raw]; exact triangle_face t j
example (t : Triangle) : gluingEquiv 2 (raw t (.refl _)) = t :=
  (gluing_raw ..).trans (restrict_id (k := 2) t)

example (k : ℕ) : Quot (Seam k) ≃ Cell k := gluingEquiv k
example (e : Fin 2 ↪o Fin 3) (t : Triangle) (f : Fin 1 ↪o Fin 2) :
    gluingEquiv 0 (raw t (f.trans e)) = restrict f (gluingEquiv 1 (raw t e)) :=
  gluing_face t e f
example : diagram.δ (0 : Fin 3) Triangle.upper = Edge.b := triangle_face .upper 0
example : diagram.δ (1 : Fin 3) Triangle.upper = Edge.c := triangle_face .upper 1
example : diagram.δ (0 : Fin 3) Triangle.lower = Edge.a := triangle_face .lower 0
example : diagram.δ (2 : Fin 3) Triangle.lower = Edge.c := triangle_face .lower 2
example (e : Edge) (j : Fin 2) : diagram.δ j e = () := edge_end e j
example (k : ℕ) : IsEmpty (Cell (k + 3)) := inferInstance

variable (R : Type) [CommRing R]

example : chains R = SemiSimplicialAlternatingFaceMapComplex.obj (diagram ⋙ ModuleCat.free R) :=
  chains_eq R
example : (chains R).d 1 0 = 0 := edge_boundary R
example : ((chains R).d 2 1) (gen (k := 2) R Triangle.upper) =
    gen (k := 1) R Edge.a + gen (k := 1) R Edge.b - gen (k := 1) R Edge.c :=
  (triangle_boundary R).1
example : ((chains R).d 2 1) (gen (k := 2) R Triangle.lower) =
    gen (k := 1) R Edge.a - gen (k := 1) R Edge.b + gen (k := 1) R Edge.c :=
  (triangle_boundary R).2
example (x : Triangle →₀ R) : edgeCoordinates R (((chains R).d 2 1) x) =
    (2 * (faceCoordinates R x).2, 0, (faceCoordinates R x).1) := normal_boundary R x
example (x : Edge →₀ R) : (edgeCoordinates R).symm (edgeCoordinates R x) = x :=
  (edgeCoordinates R).symm_apply_apply x

example : (chains ℤ).homology 0 ≅ ModuleCat.of ℤ ℤ := degree_zero ℤ
example : (chains ℤ).homology 1 ≅ ModuleCat.of ℤ (ZMod 2 × ℤ) := degree_one
example : IsZero ((chains ℤ).homology 2) := degree_two
example (k : ℕ) : IsZero ((chains ℤ).homology (k + 3)) := degree_high ℤ k
example (x : Edge →₀ ℤ) : ∃ z : (chains ℤ).cycles 1, (chains ℤ).iCycles 1 z = x ∧
    (chains ℤ).homologyπ 1 z = edgeClass x := edgeClass_rep x
example (x : Edge →₀ ℤ) : degree_one.hom (edgeClass x) =
    (((x .a + x .c : ℤ) : ZMod 2), x .b + x .c) := degree_one_apply x
example : edgeClass (gen (k := 1) ℤ Edge.c) = edgeClass (gen (k := 1) ℤ Edge.a) +
    edgeClass (gen (k := 1) ℤ Edge.b) := diagonal_class
example : (2 : ℕ) • edgeClass (gen (k := 1) ℤ Edge.a) = 0 ∧
    edgeClass (gen (k := 1) ℤ Edge.a) ≠ 0 := vertical_order_two

example (x : Triangle →₀ ZMod 2) : ((chains (ZMod 2)).d 2 1) x = 0 ↔ x .upper = x .lower :=
  mod_two_cycle x
example (t : Triangle) : bothTriangles t = 1 := both_coeff t
example : (chains (ZMod 2)).homology 2 ≅ ModuleCat.of (ZMod 2) (ZMod 2) := degree_two_mod_two
example : ∃ z : (chains (ZMod 2)).cycles 2, (chains (ZMod 2)).iCycles 2 z = bothTriangles ∧
    (chains (ZMod 2)).homologyπ 2 z = modTwoClass := both_representative
example : degree_two_mod_two.hom modTwoClass = 1 := both_generator
