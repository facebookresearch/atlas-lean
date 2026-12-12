/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.InitialPointLift

open MathlibExt.AlgebraicGeometry.ValuativeTropicalization
open WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted

noncomputable section

variable {K : Type} [Field K] [Valued K NNReal] [CompleteSpace K] [IsAlgClosed K]
  (hv : (Valued.v : Valuation K NNReal).IsNontrivial)

-- A double root need not be smooth. The lift kills the nilpotent coordinate difference, not
-- just its reduction, while realizing the specified leading residue at the translated point.
example {n : ℕ} (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ)
    (p : Point (initialIdeal I t) (Residue (K := K))) (i : Fin n) (a : Kˣ)
    (h : ((characterUnit K n (coordinateExponent i) : CoordinateRing K n) -
      algebraMap K (CoordinateRing K n) (a : K)) ^ 2 ∈ I) :
    ∃ u : (valuationRing (K := K))ˣ,
      a = t i * u.map (valuationRing (K := K)).toSubring.subtype ∧
      u.map (IsLocalRing.residue (valuationRing (K := K))) = coordinates p i := by
  let q := initialPointLift hv I t p
  have hzero := q.point.annihilates h
  change q.point.hom (_ ^ 2) = 0 at hzero
  rw [map_pow, map_sub, q.point.hom.commutes] at hzero
  have heq : coordinates q.point i = a := by
    apply Units.ext
    change q.point.hom (characterUnit K n (coordinateExponent i) : CoordinateRing K n) = (a : K)
    exact sub_eq_zero.mp (by simpa using hzero)
  exact ⟨q.units i, heq.symm.trans (q.coordinate_eq i), q.residue_eq i⟩

-- A point in dimension zero still gives a point of the generic fibre; no coordinate index
-- or positive-dimensional hypothesis is needed by the lifting construction.
example (I : Ideal (CoordinateRing K 0)) (t : Fin 0 → Kˣ)
    (p : Point (initialIdeal I t) (Residue (K := K))) : I ≠ ⊤ := by
  intro ht
  have h := (initialPointLift hv I t p).point.annihilates
    (show (1 : CoordinateRing K 0) ∈ I by simp [ht])
  simp [RingHom.mem_ker] at h
