/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestVectorMaxNormDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestVectorMaxNorm

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ShortestVectorMaxNormInstance) :
    shortestVectorMaxNormDec (bitEncode i) = true ↔
      WellFormed i ∧ ShortestVectorMaxNormFeasible i := by
  simp [shortestVectorMaxNormDec, bitDecode_bitEncode]

/-- A coordinate `(a, b)` reads as the integer `a - b`: `(0, 2)` is `-2`. -/
example : entry ([[(0, 2)]], 1) 0 0 = -2 := rfl

/-- A missing coordinate reads as `0`. -/
example : entry ([[(3, 0)]], 1) 0 5 = 0 ∧ entry ([[(3, 0)]], 1) 4 0 = 0 := ⟨rfl, rfl⟩

/-- The one-dimensional lattice `cℤ` with bound `K`, for the coordinate `(a, b)` of `c`. -/
private abbrev line (a b K : ℕ) : ShortestVectorMaxNormInstance := ([[(a, b)]], K)

/-- The basis matrix of a one-dimensional lattice has determinant equal to its entry. -/
private theorem line_det (a b K : ℕ) : (basisMatrix (line a b K)).det = (a : ℤ) - b := by
  change (Matrix.of fun r c : Fin 1 => entry (line a b K) r c).det = _
  rw [Matrix.det_fin_one]
  rfl

/-- The lattice vector of the coefficient `x₁` in a one-dimensional lattice is `x₁ (a - b)`. -/
private theorem line_vecMul (a b K : ℕ) (x : Fin (dim (line a b K)) → ℤ)
    (j : Fin (dim (line a b K))) :
    Matrix.vecMul x (basisMatrix (line a b K)) j = x ⟨0, Nat.one_pos⟩ * ((a : ℤ) - b) := by
  change ∑ r : Fin 1, x r * entry (line a b K) r j = _
  rw [Fin.sum_univ_one]
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by change j < 1 at hj; omega
  rfl

/-- The lattice `ℤ` contains `1`, of max norm `1`: accepted with `K = 1`. -/
example : shortestVectorMaxNormDec (bitEncode (line 1 0 1)) = true := by
  have hw : WellFormed (line 1 0 1) := ⟨by decide, by rw [line_det]; decide, by decide⟩
  have hf : ShortestVectorMaxNormFeasible (line 1 0 1) := by
    refine ⟨fun _ => 1, fun h => absurd (congrFun h ⟨0, Nat.one_pos⟩) (by simp), fun j => ?_⟩
    rw [line_vecMul]
    decide
  simp [shortestVectorMaxNormDec, bitDecode_bitEncode, hw, hf]

/-- Every nonzero vector of `2ℤ` has max norm at least `2`. -/
private theorem even_infeasible : ¬ ShortestVectorMaxNormFeasible (line 2 0 1) := by
  rintro ⟨x, hx, h⟩
  have h0 : x ⟨0, Nat.one_pos⟩ ≠ 0 := fun h0 => hx (funext fun r => by
    obtain ⟨r, hr⟩ := r
    obtain rfl : r = 0 := by change r < 1 at hr; omega
    exact h0)
  have := h ⟨0, Nat.one_pos⟩
  rw [line_vecMul] at this
  push_cast at this
  rw [abs_le] at this
  omega

/-- The decision problem rejects the well-formed lattice `2ℤ` with `K = 1`. -/
example : WellFormed (line 2 0 1) ∧ shortestVectorMaxNormDec (bitEncode (line 2 0 1)) = false :=
  ⟨⟨by decide, by rw [line_det]; decide, by decide⟩,
    by simp [shortestVectorMaxNormDec, bitDecode_bitEncode, even_infeasible]⟩

/-- A negative basis vector is fine: `-1` spans `ℤ`, and `x₁ = -1` gives `1`. -/
example : ShortestVectorMaxNormFeasible (line 0 1 1) := by
  refine ⟨fun _ => -1, fun h => absurd (congrFun h ⟨0, Nat.one_pos⟩) (by simp), fun j => ?_⟩
  rw [line_vecMul]
  decide

/-- A zero basis vector is malformed (determinant `0`), although every coefficient then gives the
zero vector, which meets any bound. -/
example : ShortestVectorMaxNormFeasible (line 0 0 1) ∧ ¬ WellFormed (line 0 0 1) := by
  refine ⟨⟨fun _ => 1, fun h => absurd (congrFun h ⟨0, Nat.one_pos⟩) (by simp), fun j => ?_⟩, ?_⟩
  · rw [line_vecMul]; decide
  · rintro ⟨-, h, -⟩
    rw [line_det] at h
    exact h rfl

/-- A basis vector with the wrong number of coordinates is malformed. -/
example : ¬ WellFormed (([[(1, 0), (0, 0)]], 1) : ShortestVectorMaxNormInstance) := fun h =>
  absurd (h.1 _ (List.mem_singleton_self _)) (by decide)

/-- The bound must be positive. -/
example : ¬ WellFormed (line 1 0 0) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortestVectorMaxNormDec [true] = false := by
  have h : bitDecode (α := ShortestVectorMaxNormInstance) [true] = none := rfl
  simp [shortestVectorMaxNormDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestVectorMaxNorm
