/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Constructions.SignedAxisProjective

open Function Set Topology Convexity SignedAxis
open CategoryTheory

noncomputable section

local notation "Ax" n:arg => Fin (n + 1)
local notation "Param" k:arg => StdSimplex ℝ (Ax k)
local notation "Ambient" n:arg => EuclideanSpace ℝ (Ax n)
local notation "Round" n:arg => Metric.sphere (0 : Ambient n) 1

variable {n k l d : ℕ} (F : Face n k) (A : PFace n k) (e : Ax l ↪o Ax k) (w : Param l)

example : k ≤ n := F.dim_le

example (u : Param k) : (F.chart u).val = NormedSpace.normalize (F.vector u) := F.chart_value u

example (u : Param k) (i : Ax k) : F.vector u (F.axes i) =
    (if F.negative i then -u.weights i else u.weights i) := F.coord u i

example (u : Param k) {j : Ax n} (h : j ∉ range F.axes) : F.vector u j = 0 := F.outside u h

example (i : Ax k) : (F.chart (.single i)).val =
    (if F.negative i then -EuclideanSpace.single (F.axes i) (1 : ℝ)
    else EuclideanSpace.single (F.axes i) 1) := F.axis_vertex i

example (u : Param k) : (F.opposite.chart u).val = -(F.chart u).val := F.chart_opposite u

example : (F.restrict e).chart w = F.chart (w.map e) := F.chart_face e w

example : Bijective (@openPoint n) := sphere_open_cells n

example (U : Set (Round n)) : IsOpen U ↔ ∀ k (G : Face n k), IsOpen (G.chart ⁻¹' U) :=
  sphere_weak_topology U

example : PFace.representative F.opposite = PFace.representative F :=
  PFace.representative_opposite F

example (G : Face n k) : PFace.representative F = PFace.representative G ↔
    F = G ∨ F = G.opposite := PFace.representative_eq F G

example (u : Param k) : (PFace.representative F).chart u =
    Projectivization.mk ℝ (F.chart u).val (ne_zero_of_mem_unit_sphere (F.chart u)) :=
  PFace.sphere_quotient F u

example : IsEmbedding A.chart := A.chart_embedding

example (B : PFace n l) (u : Param k) : A.chart u = B.chart w ↔
    A.val.chart u = B.val.chart w ∨ A.val.chart u = B.val.opposite.chart w :=
  A.chart_eq_iff B u w

example : (A.restrict e).val.axes = e.trans A.val.axes := A.face_axes e

example (i : Ax l) (h : A.val.negative (e 0) = true) :
    (A.restrict e).val.negative i = !(A.val.negative (e i)) := by rw [A.face_sign, h]; rfl

example (i : Ax l) (h : A.val.negative (e 0) = false) :
    (A.restrict e).val.negative i = A.val.negative (e i) := by rw [A.face_sign, h]; rfl

example : (A.restrict e).chart w = A.chart (w.map e) := A.face_chart e w

example (g : Ax d ↪o Ax l) : (A.restrict e).restrict g = A.restrict (g.trans e) :=
  A.restrict_comp e g

example (i : Ax k) : A.chart (.single i) =
    Projectivization.mk ℝ (EuclideanSpace.single (A.val.axes i) (1 : ℝ)) (by simp) :=
  A.vertex_line i

example : (orbitLabels n).app (Opposite.op (SemiSimplexCategory.mk k)) F =
    PFace.representative F := orbit_label_apply F

example (G : Face n k) :
    (orbitLabels n).app (Opposite.op (SemiSimplexCategory.mk k)) F =
      (orbitLabels n).app (Opposite.op (SemiSimplexCategory.mk k)) G ↔
      F = G ∨ F = G.opposite := orbit_labels F G

example : Bijective (@linePoint n) := projective_open_cells n

example (U : Set (Projectivization ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsOpen U ↔ ∀ k (G : PFace n k), IsOpen (G.chart ⁻¹' U) :=
  projective_weak_topology U

example : Nat.card (PFace n k) = 2 ^ k * (n + 1).choose (k + 1) := PFace.cell_count n k

example : Nat.card (PFace 0 0) = 1 := by rw [PFace.cell_count]; decide

example : Nat.card (PFace 2 1) = 6 ∧ Nat.card (PFace 2 2) = 4 := by
  rw [PFace.cell_count, PFace.cell_count]; decide
