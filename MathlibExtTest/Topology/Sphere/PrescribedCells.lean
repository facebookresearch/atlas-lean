/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.PrescribedCells

open Metric Topology Function Set AlgebraicTopology SphereCellulation

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "I" => unitInterval

example (v e f : ℕ) (hv : 0 < v) (hf : 0 < f) (h : v + f = e + 2) :
    ∃ cw : CWComplex (univ : Set S), letI := cw
      CWComplex.Finite (univ : Set S) ∧
        Nat.card (Topology.CWComplex.cell (univ : Set S) 0) = v ∧
        Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = e ∧
        Nat.card (Topology.CWComplex.cell (univ : Set S) 2) = f ∧
        ∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set S) (n + 3)) :=
  prescribed v e f hv hf h

example : letI := loopStructure 1
    Nat.card (Topology.CWComplex.cell (univ : Set S) 0) = 1 := (loop_counts 1).2.1
example : letI := loopStructure 1
    Nat.card (Topology.CWComplex.cell (univ : Set S) 2) = 2 := (loop_counts 1).2.2.2.1
example : letI := meridianStructure 0 0
    Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = 1 := (meridian_counts 0 0).2.2.1
example : letI := meridianStructure 0 0
    Nat.card (Topology.CWComplex.cell (univ : Set S) 2) = 1 := (meridian_counts 0 0).2.2.2.1
example : letI := loopStructure 0
    Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = 0 := (loop_counts 0).2.2.1
example : letI := meridianStructure 10 19
    Nat.card (Topology.CWComplex.cell (univ : Set S) 1) = 30 := (meridian_counts 10 19).2.2.1

example : Surjective pinchedSquare := pinched_surj
example : Surjective meridianSquare := meridian_surj
example (t : I) : pinchedSquare (0, t) = northPt 2 := (pinched_pole _).2 (.inl rfl)
example (s t : I) : pinchedSquare (0, t) = pinchedSquare (s, 1) :=
  (pinched_eq ..).2 (.inr ⟨.inl rfl, .inr (.inr (.inr rfl))⟩)
example (s : I) : meridianSquare (s, 0) = southPt 2 := (meridian_poles s).1
example (s : I) : meridianSquare (s, 1) = northPt 2 := (meridian_poles s).2
example (t : I) : meridianSquare (0, t) = meridianSquare (1, t) :=
  (meridian_eq ..).2 ⟨rfl, .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩

example (k : ℕ) : letI := loopStructure k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 0,
      Topology.CWComplex.openCell (C := univ) 0 a = {pinchedSquare (0, 0)} := loop_vertex k
example (k : ℕ) (i : Fin k) : letI := loopStructure k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 1,
      Topology.CWComplex.openCell (C := univ) 1 a = pinchedSquare ''
        {p | (k + 1 : ℝ) * p.1.val = i.val + 1 ∧ 0 < p.2.val ∧ p.2.val < 1} := loop_edges k i
example (k : ℕ) (i : Fin (k + 1)) : letI := loopStructure k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 2,
      Topology.CWComplex.openCell (C := univ) 2 a = pinchedSquare ''
        {p | (i.val : ℝ) < (k + 1) * p.1.val ∧ (k + 1) * p.1.val < (i.val : ℝ) + 1 ∧
          0 < p.2.val ∧ p.2.val < 1} := loop_faces k i
example (m k : ℕ) (i : Fin (m + 1)) : letI := meridianStructure m k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 1,
      Topology.CWComplex.openCell (C := univ) 1 a = meridianSquare ''
        {p | p.1 = 0 ∧ (i.val : ℝ) < (m + 1) * p.2.val ∧ (m + 1) * p.2.val < (i.val : ℝ) + 1} :=
  seam_edges m k i

example (s t : I) : meridianSquare (0, s) = meridianSquare (1, t) ↔ s = t := (two_seams s t).2.2
example : letI := loopStructure 0; CWComplex.Finite (univ : Set S) := (loop_counts 0).1
example (n : ℕ) : letI := meridianStructure 0 0
    IsEmpty (Topology.CWComplex.cell (univ : Set S) (n + 3)) := (meridian_counts 0 0).2.2.2.2 n
example (m k : ℕ) (i : Fin (k + 1)) : letI := meridianStructure m k
    ∃ a : Topology.CWComplex.cell (univ : Set S) 2,
      Topology.CWComplex.openCell (C := univ) 2 a = meridianSquare ''
        {p | (i.val : ℝ) < (k + 1) * p.1.val ∧ (k + 1) * p.1.val < (i.val : ℝ) + 1 ∧
          0 < p.2.val ∧ p.2.val < 1} := meridian_faces m k i

example (s t : I) (p : Metric.closedBall (0 : Fin 2 → ℝ) 1)
    (h₀ : p.val 0 = 2 * s.val - 1) (h₁ : p.val 1 = 2 * t.val - 1) :
    pinchedSquare (s, t) = diskBoundaryQuotientSphere (Fin 2 → ℝ) (by simp) (northPt 2)
      (Quotient.mk _ p) := pinchedSquare_apply s t p h₀ h₁
