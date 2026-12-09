/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.Negacyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests of the negacyclic ring

In `ℤ[X]/(X^2 + 1)`, `1 + X` has coefficients `(1, 1)`, and the product formula gives
`(1 + X)^2 = 2X`. The rotation matrix of `1 + 2X` is `[[1, -2], [2, 1]]`, and `X^3 = -1` in
`ℤ[X]/(X^3 + 1)`. Flattening puts coefficient `t` of entry `j` at index `n j + t`, and the
expanded matrix uses the same indexing. At the ML-KEM sizes `q = 3329` and `n = 256` the ring has
rank `256` and `X^256 + 1` is the `512`-th cyclotomic polynomial. Over the zero ring the
coefficient basis still has `n` elements.
-/

open Polynomial NegacyclicRing
open scoped Matrix

noncomputable section

private abbrev x : NegacyclicRing ℤ 2 := AdjoinRoot.root (X ^ 2 + 1 : ℤ[X])

private lemma coeffEquiv_one : coeffEquiv ℤ 2 1 = ![1, 0] := by
  rw [← pow_zero x, coeffEquiv_root_pow_of_lt ℤ (show 0 < 2 by decide)]
  ext i
  fin_cases i <;> rfl

private lemma coeffEquiv_x : coeffEquiv ℤ 2 x = ![0, 1] := by
  rw [← pow_one x, coeffEquiv_root_pow_of_lt ℤ (show 1 < 2 by decide)]
  ext i
  fin_cases i <;> rfl

private lemma coeffEquiv_one_add_x : coeffEquiv ℤ 2 (1 + x) = ![1, 1] := by
  rw [map_add, coeffEquiv_one, coeffEquiv_x]
  ext i
  fin_cases i <;> rfl

-- The product formula: `(1 + X)^2 = 1 + 2X + X^2 = 2X`, as `X^2 = -1`.
example : coeffEquiv ℤ 2 ((1 + x) * (1 + x)) = ![0, 2] := by
  ext k
  rw [coeffEquiv_mul, coeffEquiv_one_add_x]
  fin_cases k <;> simp [Fin.sum_univ_two]

-- The same product through the rotation matrix of `1 + X`.
example : coeffEquiv ℤ 2 ((1 + x) * (1 + x)) = rot (1 + x) *ᵥ ![1, 1] := by
  rw [coeffEquiv_mul_eq_rot_mulVec, coeffEquiv_one_add_x]

-- The rotation matrix of `1 + 2X`: its columns are the coefficient vectors of `1 + 2X` and of
-- `X (1 + 2X) = -2 + X`.
example : rot (1 + 2 * x) = !![1, -2; 2, 1] := by
  have h : coeffEquiv ℤ 2 (1 + 2 * x) = ![1, 2] := by
    rw [map_add, coeffEquiv_one, show (2 : NegacyclicRing ℤ 2) * x = (2 : ℤ) • x by
      rw [zsmul_eq_mul]; norm_num, map_smul, coeffEquiv_x]
    ext i
    fin_cases i <;> rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot_apply, coeffEquiv_mul, h, coeffEquiv_x, Fin.sum_univ_two]

-- The negacyclic wrap-around: `X^3 = -1` in `ℤ[X]/(X^3 + 1)`.
example : coeffEquiv ℤ 3 (AdjoinRoot.root (X ^ 3 + 1 : ℤ[X]) ^ 3) = ![-1, 0, 0] := by
  ext k
  rw [coeffEquiv_root_pow ℤ (show 3 < 2 * 3 by decide)]
  fin_cases k <;> simp

-- Flattening and the expanded matrix index coefficient `t` of block `j` as `n j + t`.
example (z : Fin 2 → NegacyclicRing ℤ 2) : flat z ⟨2, by decide⟩ = coeffEquiv ℤ 2 (z 1) 0 :=
  rfl

example (A : Matrix (Fin 2) (Fin 2) (NegacyclicRing ℤ 2)) :
    blockRot A ⟨3, by decide⟩ ⟨2, by decide⟩ = rot (A 1 1) 1 0 :=
  rfl

-- ML-KEM sizes: `q = 3329`, `n = 256`, and a `3 × 3` module matrix.
example (A : Matrix (Fin 3) (Fin 3) (NegacyclicRing (ZMod 3329) 256))
    (z : Fin 3 → NegacyclicRing (ZMod 3329) 256) : flat (A *ᵥ z) = blockRot A *ᵥ flat z :=
  flat_mulVec A z

private instance : Fact (1 < 3329) := ⟨by norm_num⟩

example : Module.finrank (ZMod 3329) (NegacyclicRing (ZMod 3329) 256) = 256 := by
  rw [Module.finrank_eq_card_basis (basis (ZMod 3329) 256), Fintype.card_fin]

example : (X ^ 256 + 1 : (ZMod 3329)[X]) = cyclotomic 512 (ZMod 3329) :=
  X_pow_add_one_eq_cyclotomic (ZMod 3329) (k := 8) (by norm_num)

example : (X ^ 1 + 1 : ℤ[X]) = cyclotomic 2 ℤ :=
  X_pow_add_one_eq_cyclotomic ℤ (k := 0) rfl

-- Over the zero ring the coefficient basis still has `n` elements, here three.
example : Module.Basis (Fin 3) (ZMod 1) (NegacyclicRing (ZMod 1) 3) :=
  basis (ZMod 1) 3

end
