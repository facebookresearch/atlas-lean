/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Garbling.AffineWireLabels

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic

/-!
# Affine wire label tests

The expected vectors are computed separately in `ZMod 7`. The tests use the public
coordinate formula and do not unfold the encoding. A matrix example distinguishes left
from right multiplication, and a client uses the public linear-combination theorem.
-/

namespace Cslib.Crypto.Protocols.Garbling

open scoped BigOperators

private def slope : Fin 2 → ZMod 7 := ![2, 3]
private def keys : Fin 2 → Fin 2 → ZMod 7 := ![![1, 4], ![3, 1]]
private def values : Fin 2 → ZMod 7 := ![2, 5]
private def weights : Fin 2 → ZMod 7 := ![3, 2]

-- (1, 4) + 2(2, 3) = (5, 3); (3, 1) + 5(2, 3) = (6, 2) modulo 7.
example : affineWireLabel slope (keys 0, values 0) = ![5, 3] ∧
    affineWireLabel slope (keys 1, values 1) = ![6, 2] := by
  simp only [funext_iff, affineWireLabel_apply]
  decide

-- The sum of (5, 3) and (6, 2) is (4, 5). The new key is (4, 5) and value is 0.
example : affineWireLabel slope (keys 0, values 0) + affineWireLabel slope (keys 1, values 1) =
      ![4, 5] ∧ affineWireLabel slope (keys 0 + keys 1, values 0 + values 1) = ![4, 5] := by
  simp only [funext_iff, Pi.add_apply, affineWireLabel_apply]
  decide

-- 3(5, 3) = (1, 2); the scaled key is (3, 5) and the scaled value is 6.
example : (3 : ZMod 7) • affineWireLabel slope (keys 0, values 0) = ![1, 2] ∧
    affineWireLabel slope ((3 : ZMod 7) • keys 0, 3 * values 0) = ![1, 2] := by
  simp only [funext_iff, Pi.smul_apply, affineWireLabel_apply, smul_eq_mul]
  decide

-- 3(5, 3) + 2(6, 2) = (6, 6); the combined key is (2, 0) and value is 2.
example : (∑ i, weights i • affineWireLabel slope (keys i, values i)) = ![6, 6] ∧
    affineWireLabel slope (∑ i, weights i • keys i, ∑ i, weights i * values i) = ![6, 6] := by
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, affineWireLabel_apply, smul_eq_mul]
  decide

-- For x = E₀₁ and c = s₀ = E₁₀, c(x s₀) = (c x)s₀ = E₁₀, but (x c)s₀ = 0.
example :
    let c : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![0, 0; 1, 0]
    let x : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![0, 1; 0, 0]
    let s : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 7) := ![c]
    (c • affineWireLabel s (0, x)) 0 = c ∧ affineWireLabel s (0, c * x) 0 = c := by
  simp only [Pi.smul_apply, affineWireLabel_apply, Pi.zero_apply, zero_add, smul_eq_mul]
  decide

-- Length zero has exactly one label regardless of the value.
example : affineWireLabel (Fin.elim0 : Fin 0 → ZMod 7) (Fin.elim0, 3) = Fin.elim0 :=
  Subsingleton.elim _ _

-- The empty combination uses zero key and value, even for a nonzero slope.
example : (∑ i ∈ (∅ : Finset (Fin 2)), weights i • affineWireLabel slope (keys i, values i)) =
    affineWireLabel slope (0, 0) := by
  simp only [Finset.sum_empty, funext_iff, affineWireLabel_apply, Pi.zero_apply, zero_mul, add_zero,
    implies_true]

-- Client: the public law transports the sum to the encoded key and value.
example : (∑ i, weights i • affineWireLabel slope (keys i, values i)) =
    affineWireLabel slope (∑ i, weights i • keys i, ∑ i, weights i * values i) :=
  affineWireLabel_sum_smul Finset.univ slope keys values weights

end Cslib.Crypto.Protocols.Garbling
