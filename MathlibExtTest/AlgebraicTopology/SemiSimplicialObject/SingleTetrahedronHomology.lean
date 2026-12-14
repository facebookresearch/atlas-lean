/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.SingleTetrahedronSphere
import MathlibExt.AlgebraicTopology.SemiSimplicialObject.SingleTetrahedronHomology

open Function Topology CategoryTheory CategoryTheory.Limits SingleTetrahedron Convexity

noncomputable section

local notation "I" => unitInterval
local notation "T" => AddCircle (1 : ℝ)
local notation "Par" k:arg => StdSimplex ℝ (Fin (k + 1))

example (w : Par 2) : point (w.map (Fin.succAboveOrderEmb (0 : Fin 4))) =
    point (w.map (Fin.succAboveOrderEmb (1 : Fin 4))) := (face_pairs w).1

example (w : Par 2) : point (w.map (Fin.succAboveOrderEmb (2 : Fin 4))) =
    point (w.map (Fin.succAboveOrderEmb (3 : Fin 4))) := (face_pairs w).2

example {k l : ℕ} (c : Cell l) (g : Fin (k + 1) ↪o Fin (l + 1)) (w : Par k) :
    chart (restrict g c) w = chart c (w.map g) := chart_restrict c g w

example {k : ℕ} (c : Cell k) (w : Par k) : realizationHomeo (piece c w) = chart c w :=
  realization_piece c w

example (w : Par 3) : chart top w = point w := top_point w

example : Nat.card (Cell 0) = 2 ∧ Nat.card (Cell 1) = 3 ∧ Nat.card (Cell 2) = 2 ∧
    Nat.card (Cell 3) = 1 := cell_counts

example : Function.Injective (@word 2) := word_injective 2

example (i : Fin 4) : restrict (Fin.succAboveOrderEmb i) top = ![faceB, faceB, faceA, faceA] i :=
  tetrahedron_faces i

example (n : ℕ) : IsEmpty (Cell (n + 4)) := inferInstance

example (t u v : I) : (fill t u v).weights 3 = t.val * v.val := fill_weights t u v 3

example (w : Par 3) : ∃ t u v, fill t u v = w := tetrahedron_parameters w

example (t u : I) : point (fill t 1 u) = point (fill t 0 u) ∧
    point (fill t u 1) = point (fill t u 0) := end_seams t u

example (t u v s i j : I) : point (fill t u v) = point (fill s i j) ↔
    t = s ∧ (t = 1 ∨ (u.val : T) = (i.val : T)) ∧
      (t = 0 ∨ (v.val : T) = (j.val : T)) := angular_fibers t u v s i j

example (t u v : I) : (sphereHomeo (point (fill t u v))).val = WithLp.toLp 2
    ![Real.sqrt (1 - t.val) • ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
        (u.val : T)) : ℂ), Real.sqrt t.val • ((AddCircle.homeomorphCircle
        (one_ne_zero : (1 : ℝ) ≠ 0) (v.val : T)) : ℂ)] := sphere_coordinates t u v

example {k : ℕ} (c : Cell k) (w : Par k) : realized_sphere (piece c w) =
    sphereHomeo (chart c w) := chart_sphere c w

example : chains = AlgebraicTopology.SemiSimplicialAlternatingFaceMapComplex.obj
    (cells ⋙ ModuleCat.free ℤ) := chains_eq

example : (chains.d 1 0) (gen bridge) = gen vertexB - gen vertexA := boundary_edges.2.1

example : (chains.d 2 1) (gen faceA) = gen loopA ∧ (chains.d 2 1) (gen faceB) = gen loopB :=
  boundary_triangles

example : (chains.d 3 2) (gen top) = 0 := boundary_top

example : chains.homology 0 ≅ ModuleCat.of ℤ ℤ := degree_zero

example : IsZero (chains.homology 1) := degree_one

example : IsZero (chains.homology 2) := degree_two

example : chains.homology 3 ≅ ModuleCat.of ℤ ℤ := degree_three

example (n : ℕ) : IsZero (chains.homology (n + 4)) := degree_high n

example : Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := real_sphere_realization

example : Nonempty (chains.homology 0 ≅ ModuleCat.of ℤ ℤ) ∧ IsZero (chains.homology 1) ∧
    IsZero (chains.homology 2) ∧ Nonempty (chains.homology 3 ≅ ModuleCat.of ℤ ℤ) ∧
    ∀ n, IsZero (chains.homology (n + 4)) := simplicial_homology
