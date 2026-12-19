/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WalkSeriesResolvent
public import MathlibExt.LinearAlgebra.Matrix.AdjMatrixPowWalk
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Length generating functions of finite weighted walks

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i), pp. 337–338.
-/

@[expose] public section

open scoped BigOperators
open PowerSeries

namespace MetaMathlibExt.WalkSeries

variable {S R : Type*} [Fintype S] [DecidableEq S]

/-- All length-`n` vertex sequences with specified endpoints. Loops and
repeated vertices are permitted; absent edges are represented by zero weights.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>, §V.5.1. -/
def walks (n : ℕ) (i j : S) : Finset (Fin (n + 1) → S) :=
  Finset.univ.filter (fun p => p 0 = i ∧ p (Fin.last n) = j)

/-- A matrix power sums the product weights of the length-`n` vertex
sequences on any finite state set.

Derived here by transporting `adjMatrix_pow_weighted_walk_sum` along a
finite enumeration of the state set. The transport does not change endpoints.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>, §V.5.1, Eq. (79). -/
theorem pow_eq_walk_sum [CommSemiring R] (A : Matrix S S R) (n : ℕ) (i j : S) :
    (A ^ n) i j = ∑ p ∈ walks n i j, ∏ t : Fin n, A (p t.castSucc) (p t.succ) := by
  classical
  let e := Fintype.equivFin S
  let E := Matrix.reindexRingEquiv R e
  let B := E A
  have hpow : (B ^ n) (e i) (e j) = (A ^ n) i j := by
    rw [show B ^ n = E (A ^ n) from (map_pow E A n).symm]
    change (A ^ n) (e.symm (e i)) (e.symm (e j)) = _
    simp only [Equiv.symm_apply_apply]
  rw [← hpow, adjMatrix_pow_weighted_walk_sum, Fintype.piFinset_univ]
  apply Finset.sum_equiv (Equiv.piCongrRight (fun _ : Fin (n + 1) => e.symm))
  · intro p
    simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and]
    change (p 0 = e i ∧ p (Fin.last n) = e j) ↔
      (e.symm (p 0) = i ∧ e.symm (p (Fin.last n)) = j)
    constructor
    · rintro ⟨h₁, h₂⟩
      simp only [h₁, h₂, Equiv.symm_apply_apply, and_self]
    · rintro ⟨h₁, h₂⟩
      exact ⟨by rw [← h₁, Equiv.apply_symm_apply], by rw [← h₂, Equiv.apply_symm_apply]⟩
  · intro p _
    rfl

/-- The length generating function of the weighted vertex sequences,
constructed from its finite sum in each degree.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>, §V.5.1, Eq. (80). -/
def lengthSeries [CommSemiring R] (A : Matrix S S R) : Matrix S S (PowerSeries R) :=
  fun i j => PowerSeries.mk fun n =>
    ∑ p ∈ walks n i j, ∏ t : Fin n, A (p t.castSucc) (p t.succ)

/-- The walk-length series is the formal sum of matrix powers.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Eqs. (79)–(80). -/
theorem lengthSeries_eq_powers [CommSemiring R] (A : Matrix S S R) : lengthSeries A = powers A := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  rw [lengthSeries, coeff_mk, coeff_powers, pow_eq_walk_sum]

/-- The walk-length series is `(I − XA)⁻¹`, with constant coefficient the
identity and with scalar denominator `det(I − XA)` of constant term one.
The scalar inverse is interpreted as a formal series, not a field quotient.

Source: Flajolet and Sedgewick, <https://ac.cs.princeton.edu/home/AC.pdf>,
§V.5.1, Proposition V.6(i) and proof. -/
theorem lengthSeries_resolvent [CommRing R] (A : Matrix S S R) :
    lengthSeries A = (kernel A)⁻¹ ∧
    (∀ i j, constantCoeff (lengthSeries A i j) = (1 : Matrix S S R) i j) ∧
    lengthSeries A = invOfUnit (kernel A).det 1 • (kernel A).adjugate ∧
    constantCoeff (kernel A).det = 1 := by
  rw [lengthSeries_eq_powers]
  refine ⟨powers_eq_inv A, ?_, powers_eq_adjugate A, constantCoeff_det_kernel A⟩
  intro i j
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_powers, pow_zero]

end MetaMathlibExt.WalkSeries
