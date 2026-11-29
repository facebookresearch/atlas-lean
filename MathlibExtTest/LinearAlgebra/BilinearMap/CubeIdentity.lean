/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BilinearMap.CubeIdentity
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Abel

@[expose] public section

open Finset

/-! Tests for `MathlibExt.LinearAlgebra.BilinearMap.CubeIdentity`. -/

-- The subsets of `Fin 3`, listed.
theorem univ_finset_fin_three :
    (univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
  decide

-- The identity of the cube written out: for `q x = B x x`, the familiar identity
-- `q(x+y+z) - q(x+y) - q(x+z) - q(y+z) + q(x) + q(y) + q(z) = 0`.
example {M P : Type*} [AddCommGroup M] [AddCommGroup P] (B : M →+ M →+ P) (x y z : M) :
    B (x + y + z) (x + y + z) - B (x + y) (x + y) - B (x + z) (x + z) - B (y + z) (y + z) +
      B x x + B y y + B z z = 0 := by
  have h := B.cube_identity ![x, y, z] ![x, y, z]
  rw [univ_finset_fin_three] at h
  repeat rw [Finset.sum_insert (by decide)] at h
  rw [← h]
  simp [Finset.sum_insert]
  abel

-- The sum over the nonempty subsets vanishes as well.
example {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (B : M →+ N →+ P)
    (x : Fin 3 → M) (y : Fin 3 → N) :
    ∑ I : Finset (Fin 3) with I.Nonempty,
      ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ i ∈ I, y i) = 0 := by
  rw [Finset.sum_filter_of_ne fun I _ h => ?_]
  · exact B.cube_identity x y
  · by_contra hI
    rw [Finset.not_nonempty_iff_eq_empty.1 hI] at h
    simp at h

-- A bilinear map: multiplication on `ℚ`.
example (x y : Fin 3 → ℚ) :
    ∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • ((∑ i ∈ I, x i) * ∑ i ∈ I, y i) = 0 :=
  LinearMap.cube_identity (LinearMap.mul ℚ ℚ) x y

end
