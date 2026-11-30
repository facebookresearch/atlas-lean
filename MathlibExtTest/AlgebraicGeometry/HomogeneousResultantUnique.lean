/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HomogeneousResultantUnique

open MathlibExt.AlgebraicGeometry.HomogeneousResultant
open WantedExt.AlgebraicGeometry.HomogeneousResultantWanted
open MvPolynomial

universe u

-- One linear form has just one coefficient block, of degree the empty product `1`.
-- Its constant coefficient is zero, and its value at the coordinate form is one.
example (P : UniversalResultant 0 (fun _ ↦ 1)) :
    P.polynomial.coeff 0 = 0 ∧ eval (coefficients (fun _ ↦ X 0)) P.polynomial = 1 := by
  constructor
  · classical
    by_contra h
    have hdeg := P.blockDegree 0 h
    exact zero_ne_one ((map_zero _).symm.trans (hdeg.trans (by simp)))
  · simpa only [pow_one, Fin.eq_zero] using P.normalization

-- In one variable, the zero form has the root `1`, but the coordinate form has only `0`.
example (P : UniversalResultant.{u} 0 (fun _ ↦ 1)) (k : Type u) [Field k] [IsAlgClosed k] :
    eval₂ (Int.castRingHom k) (coefficients (fun _ ↦ 0)) P.polynomial = 0 ∧
    eval₂ (Int.castRingHom k) (coefficients (fun _ ↦ X 0)) P.polynomial ≠ 0 := by
  constructor
  · apply (P.vanishingCriterion k (fun _ ↦ 0) (fun _ ↦ isWeightedHomogeneous_zero k _ _)).2
    exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), fun _ ↦ map_zero _⟩
  · intro h
    have hF (i : Fin 1) :
        (X 0 : MvPolynomial (Fin 1) k).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) 1 :=
      isWeightedHomogeneous_X k _ 0
    obtain ⟨x, hx, hzero⟩ := (P.vanishingCriterion k (fun _ ↦ X 0) hF).1 h
    apply hx
    funext i
    rw [Fin.eq_zero i]
    simpa only [eval_X, Pi.zero_apply] using hzero i

-- A client can use the public theorem without exposing the proof machinery.
example (P Q : UniversalResultant.{u} 0 (fun _ ↦ 1)) : P.polynomial = Q.polynomial :=
  homogeneousResultant_unique 0 (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) P Q
