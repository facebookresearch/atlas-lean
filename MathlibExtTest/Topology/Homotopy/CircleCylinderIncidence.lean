/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CircleCylinderIncidence

open MappingCylinder CircleCylinder Topology Set

local notation "T" => UnitAddCircle
local notation "I" => unitInterval

variable (f : C(T, T)) (x : T) (s : I)

example : square f x (s, 0) = source f (x + (s.val : T)) := (sides f x s).1
example : square f x (s, 1) = target f (f (x + (s.val : T))) := (sides f x s).2.1
example : square f x (1, s) = square f x (0, s) :=
  (sides f x s).2.2.2.trans (sides f x s).2.2.1.symm
example (a : T) : square (ContinuousMap.const T a) x (s, 1) = target _ a :=
  (sides (ContinuousMap.const T a) x s).2.1
example : Continuous (square f x) := continuous_square f x
example (t : I) : square f x (s, t) = cylinder f (x + (s.val : T), t) := square_apply ..

example : letI := decomposition f x
    CWComplex.Finite (univ : Set (MappingCylinder f)) := finite_cells f x
example : letI := decomposition f x
    Nat.card (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 0) = 2 := (cell_counts f x).1
example : letI := decomposition f x
    Nat.card (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 1) = 3 :=
  (cell_counts f x).2.1
example : letI := decomposition f x
    Nat.card (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 2) = 1 :=
  (cell_counts f x).2.2.1
example (n : ℕ) : letI := decomposition f x
    IsEmpty (Topology.CWComplex.cell (univ : Set (MappingCylinder f)) (n + 3)) :=
  (cell_counts f x).2.2.2 n
example : letI := decomposition f x
    ∃ A B : CWComplex.Subcomplex (univ : Set (MappingCylinder f)),
    (A : Set _) = range (source f) ∧ (B : Set _) = range (target f) := circle_subcomplexes f x
example : letI := decomposition f x
    (CWComplex.skeleton (univ : Set (MappingCylinder f)) 1 : Set _) = spine f x :=
  skeleton_one f x
example : letI := decomposition f x
    ∃ i : Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 2,
    ∃ e : (I × I) ≃ₜ Metric.closedBall (0 : Fin 2 → ℝ) 1,
      ∀ p, Topology.CWComplex.map (C := univ) 2 i (e p).val = square f x p := characteristic f x

example : letI := decomposition f x
    ∃ a b : Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 0,
      Topology.CWComplex.openCell (C := univ) 0 a = {source f x} ∧
      Topology.CWComplex.openCell (C := univ) 0 b = {target f (f x)} := marked_vertices f x
example : letI := decomposition f x
    ∃ a b c : Topology.CWComplex.cell (univ : Set (MappingCylinder f)) 1,
      Topology.CWComplex.openCell (C := univ) 1 a = source f '' {y | y ≠ x} ∧
      Topology.CWComplex.openCell (C := univ) 1 b = target f '' {y | y ≠ f x} ∧
      Topology.CWComplex.openCell (C := univ) 1 c = (fun t : I ↦ cylinder f (x, t)) '' Ioo 0 1 :=
  marked_edges f x

example : (bridge f x s).val = square f x (1, s) := (boundary_sides f x s).2.2.1
example : (rimTarget f x s).val = square f x (s, 1) := (boundary_sides f x s).2.1
example : boundary f x = (((rimBottom f x).trans (bridge f x)).trans (rimTarget f x).symm).trans
    (bridge f x).symm := boundary_eq f x
example (t : I) : reader f x 2 ⟨cylinder f (x, t), Or.inr ⟨t, rfl⟩⟩ = (t.val : T) :=
  (reader_edges f x 2 x (f x) t).2.2
example : degree f x = AddCircle.windingNumber
    (FundamentalGroup.fromPath (.mk ((walk x).map f.continuous))) := degree_winding f x
example : incidence f x 0 = 1 := congrArg Prod.fst (incidence_row f x)
example : incidence f x 1 = -degree f x := congrArg (Prod.fst ∘ Prod.snd) (incidence_row f x)
example : incidence f x 2 = 0 := congrArg (Prod.snd ∘ Prod.snd) (incidence_row f x)

example (v : T) : degree (ContinuousMap.const T v) x = 0 := by
  rw [degree_winding]
  have e : (walk x).map (ContinuousMap.const T v).continuous = Path.refl v := by
    apply Path.ext; rfl
  rw [e]
  change (AddCircle.windingNumberIso v 1).toAdd = 0
  rw [map_one]; rfl
