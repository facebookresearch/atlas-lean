/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Ring conjugation preserves unitarity

If `q` is a ring automorphism of a star field `K` that commutes with `star`, then applying `q`
entrywise to a matrix `U` with `Uᴴ * U = 1` gives a matrix with the same property. For example,
Galois conjugation of a cyclotomic field commutes with complex conjugation, so it maps unitary
matrices over the field to unitary matrices.
-/

@[expose] public section

namespace Matrix

/-- Applying a ring automorphism that commutes with `star` entrywise preserves `Uᴴ * U = 1`. -/
theorem conjTranspose_map_mul_map_eq_one
    {K n : Type*} [Field K] [StarRing K] [Fintype n] [DecidableEq n]
    (q : K ≃+* K)
    (hq : ∀ x : K, q (star x) = star (q x))
    (U : Matrix n n K)
    (hU : U.conjTranspose * U = 1) :
    (U.map q).conjTranspose * U.map q = 1 := by
  ext i j
  have hentry :
      (∑ k, star (U k i) * U k j) = (1 : Matrix n n K) i j := by
    simpa [Matrix.mul_apply] using
      congrArg (fun M : Matrix n n K => M i j) hU
  calc
    ((U.map q).conjTranspose * U.map q) i j =
        ∑ k, star (q (U k i)) * q (U k j) := by
          simp [Matrix.mul_apply]
    _ = ∑ k, q (star (U k i) * U k j) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [map_mul, hq]
    _ = q (∑ k, star (U k i) * U k j) := by
          rw [map_sum]
    _ = q ((1 : Matrix n n K) i j) := by
          rw [hentry]
    _ = (1 : Matrix n n K) i j := by
          by_cases hij : i = j
          · subst j
            simp
          · simp [hij]
end Matrix
