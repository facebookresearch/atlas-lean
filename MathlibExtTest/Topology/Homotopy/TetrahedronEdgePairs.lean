/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.TetrahedronEdgePairs

open Function Set Topology ContinuousMap TetrahedronPairs TetrahedronPairs.Pattern

noncomputable section

local notation "I" => unitInterval
local notation "Square" => unitInterval × unitInterval
local notation "Tetra" => Convexity.StdSimplex ℝ (Fin 4)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "T" => AddCircle (1 : ℝ)

variable (K : Pattern) (x : Tetra) (q : Square) (t : I)

example : (K.flatten x).1.val = x.weights (K.cycleOrder 1) + x.weights (K.cycleOrder 2) :=
  (K.flatten_coords x).1

example (i : Fin 4) : (K.facePoint q).weights (K.cycleOrder i) =
    let c := max 0 (q.1.val + q.2.val - 1)
    ![1 - q.1.val - q.2.val + c, q.1.val - c, c, q.2.val - c] i := K.face_weights q i

example (i j k : Fin 4) : (edge i j t).weights k =
    (if k = i then 1 - t.val else 0) + (if k = j then t.val else 0) := edge_weights i j k t

example (b : Bool) : K.bodyPt (edge (K.leftPair b).1 (K.leftPair b).2 t) =
    K.bodyPt (edge (K.rightPair b).1 (K.rightPair b).2 t) := K.body_glue b t

example : K.retract (K.bodyPt x) = K.surfacePt (K.flatten x) := K.retract_point x

example : K.includeSurface (K.surfacePt q) = K.bodyPt (K.facePoint q) := K.include_point q

example : IsEmbedding K.includeSurface := K.surface_embedding

example : K.deformation (t, K.bodyPt x) = K.bodyPt (K.slide (t, x)) := K.deformation_point t x

example (i : Fin 4) : (K.slide (t, x)).weights i = (1 - t.val) * x.weights i +
    t.val * (K.facePoint (K.flatten x)).weights i := K.slide_weights t x i

example : (K.slide (t, x)).weights (K.cycleOrder 2) = x.weights (K.cycleOrder 2) -
    t.val * min (x.weights (K.cycleOrder 0)) (x.weights (K.cycleOrder 2)) := K.slide_delta t x 2

example : x ∈ range K.facePoint ↔ x.weights (K.cycleOrder 0) = 0 ∨
    x.weights (K.cycleOrder 2) = 0 := K.retained_faces x

example (h : x ∈ range K.facePoint) : K.deformation (t, K.bodyPt x) = K.bodyPt x :=
  K.on_faces x h t

example : klein.bodyPt (edge 0 1 t) = klein.bodyPt (edge 1 3 t) := klein.body_glue false t

example : klein.bodyPt (edge 0 2 t) = klein.bodyPt (edge 2 3 t) := klein.body_glue true t

example : torus.bodyPt (edge 0 1 t) = torus.bodyPt (edge 2 3 t) := torus.body_glue false t

example : Pattern.sphere.bodyPt (edge 0 3 t) = Pattern.sphere.bodyPt (edge 1 3 t) :=
  Pattern.sphere.body_glue true t

example : plane.bodyPt (edge 0 2 t) = plane.bodyPt (edge 1 3 t) := plane.body_glue false t

example : kleinPt (1, t) = kleinPt (0, unitInterval.symm t) := klein_twist t

example (h : q.1.val + q.2.val ≤ 1) : kleinModel (klein.surfacePt q) =
    kleinPt (⟨q.1.val + q.2.val, add_nonneg q.1.2.1 q.2.2.1, h⟩, q.1) := klein_lower q h

example (h : 1 ≤ q.1.val + q.2.val) : kleinModel (klein.surfacePt q) =
    kleinPt (⟨q.1.val + q.2.val - 1, sub_nonneg.mpr h, by linarith [q.1.2.2, q.2.2.2]⟩, q.2) :=
  klein_upper q h

example : torusModel (torus.surfacePt q) = ((q.1.val : T), (q.2.val : T)) := torus_point q

example (h : q.1.val + q.2.val ≤ 1) : (sphereModel (Pattern.sphere.surfacePt q)).val =
    let a := 3 * q.1.val - 1
    let b := 3 * q.2.val - 1
    NormedSpace.normalize (WithLp.toLp 2 ![a, b, 1 - max (-a) (max (-b) (a + b))] : V) :=
  (sphere_coordinates q).1 h

example : planeVec q = WithLp.toLp 2 ![2 * q.1.val - 1, 2 * q.2.val - 1,
    1 - max |2 * q.1.val - 1| |2 * q.2.val - 1|] := plane_coordinates q

example : planeModel (plane.surfacePt q) = Projectivization.mk ℝ (planeVec q)
    (planeVec_ne_zero q) := plane_point q

example : K.projection (K.bodyPt x) = K.modelHomeo (K.surfacePt (K.flatten x)) := K.out_apply x

example : K.inclusion (K.modelHomeo (K.surfacePt q)) = K.bodyPt (K.facePoint q) := K.in_apply q

example : range K.inclusion = K.bodyPt '' {z : Tetra | z.weights (K.cycleOrder 0) = 0 ∨
    z.weights (K.cycleOrder 2) = 0} := K.surface_image

example : IsEmbedding K.inclusion ∧ LeftInverse K.projection K.inclusion ∧
    ∃ H : (ContinuousMap.id K.Body).HomotopyRel (K.inclusion.comp K.projection) (range K.inclusion),
      ∀ (s : I) (z : Tetra), H (s, K.bodyPt z) = K.bodyPt (K.slide (s, z)) := K.strong_retract

example : torus.projection (torus.bodyPt x) =
    (((torus.flatten x).1.val : T), ((torus.flatten x).2.val : T)) :=
  (torus.out_apply x).trans (torus_point _)

example : (Pattern.sphere.projection (Pattern.sphere.bodyPt x)).val =
    NormedSpace.normalize (sphereVec (Pattern.sphere.flatten x)) :=
  (congrArg Subtype.val (Pattern.sphere.out_apply x)).trans (sphere_point _)

example : plane.projection (plane.bodyPt x) = Projectivization.mk ℝ
    (planeVec (plane.flatten x)) (planeVec_ne_zero _) :=
  (plane.out_apply x).trans (plane_point _)
