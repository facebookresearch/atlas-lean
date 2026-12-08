/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Algebra.Module.LinearMap.End

/-!
# Affine wire labels for arithmetic garbling

Over a ring `R`, a wire label of length `ℓ` is the vector `k + x • s`, where `k` is the wire key,
`x : R` is the wire value, and `s` is the common slope. The scalar action is left multiplication
in each coordinate. With `s` fixed, the encoding is linear in the pair `(k, x)`. This gives the
same-slope addition, scaling, and finite public linear-combination laws. The label may have length
zero, and a linear combination over an empty index set gives the zero label.

These are algebraic identities, not a security statement. They apply to any ring, including
noncommutative rings, and do not require coefficients to be units, keys to be random, or a
coordinate of `s` to be fixed to `1`.

## References

* Marshall Ball, Tal Malkin and Mike Rosulek, [Garbling Gadgets for Boolean and Arithmetic Circuits]
  (https://doi.org/10.1145/2976749.2978410), Proceedings of the 2016 ACM SIGSAC Conference on
  Computer and Communications Security, 2016, pp. 565–577, §4.1 (wire label, addition and public
  scaling identities over residues). The restriction to units there is for the security proof.
* Hanjun Li and Tianren Liu, [How to Garble Mixed Circuits that Combine Boolean and Arithmetic
  Computations](https://doi.org/10.1007/978-3-031-58751-1_12), Advances in Cryptology – EUROCRYPT
  2024, Part VI, LNCS 14656, 2024, pp. 331–360, §3.1, p. 338 (affine arithmetic keys and free
  addition, with an extra colour coordinate in the construction).
-/

public section

namespace Cslib.Crypto.Protocols.Garbling

open scoped BigOperators

variable {R : Type*} [Ring R] {ℓ : ℕ}

/-- **Affine wire label.** Over a ring `R`, fixing the slope `s : Fin ℓ → R` gives the
`R`-linear map on pairs `(k, x)` of a length-`ℓ` wire key and a wire value that returns
`k + x • s`. The action is coordinatewise left multiplication. For `ℓ = 0` the output is the
unique empty vector. This generalizes the label formula of Ball, Malkin and Rosulek (§4.1) and
of Li and Liu (§3.1, p. 338) without imposing restrictions on the slope or key. -/
def affineWireLabel (s : Fin ℓ → R) : ((Fin ℓ → R) × R) →ₗ[R] (Fin ℓ → R) :=
  LinearMap.id.coprod ((LinearMap.id : R →ₗ[R] R).smulRight s)

/-- **Coordinate of an affine wire label.** Over a ring `R`, for a length-`ℓ` slope `s` and key
`k`, a value `x : R`, and a coordinate `j : Fin ℓ`, the label at `j` is `k j + x * s j`. -/
theorem affineWireLabel_apply (s k : Fin ℓ → R) (x : R) (j : Fin ℓ) :
    affineWireLabel s (k, x) j = k j + x * s j := by
  simp only [affineWireLabel, LinearMap.coprod_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Addition of affine wire labels.** Over a ring `R`, adding two labels of length `ℓ` with
common slope `s` gives the label of `x₁ + x₂` under the key `k₁ + k₂` and the same slope. -/
theorem affineWireLabel_add (s k₁ k₂ : Fin ℓ → R) (x₁ x₂ : R) :
    affineWireLabel s (k₁, x₁) + affineWireLabel s (k₂, x₂) =
      affineWireLabel s (k₁ + k₂, x₁ + x₂) :=
  (map_add (affineWireLabel s) (k₁, x₁) (k₂, x₂)).symm

/-- **Scaling an affine wire label.** Over a ring `R`, left scaling a length-`ℓ` label by any
`c : R` gives the label of `c * x` under the key `c • k` and the original slope `s`. -/
theorem affineWireLabel_smul (s k : Fin ℓ → R) (x c : R) :
    c • affineWireLabel s (k, x) = affineWireLabel s (c • k, c * x) :=
  (map_smul (affineWireLabel s) c (k, x)).symm

/-- **Public linear combinations of affine wire labels.** Over a ring `R`, for a finite index set
`t`, length-`ℓ` keys `k i`, values `x i` and coefficients `c i : R`, the sum of the labels scaled
on the left by `c i`, all under one slope `s`, gives the label of `∑ i ∈ t, c i * x i` under the
key `∑ i ∈ t, c i • k i` and slope `s`. When `t` is empty, the key, value and label are all zero. -/
theorem affineWireLabel_sum_smul {ι : Type*} (t : Finset ι) (s : Fin ℓ → R)
    (k : ι → Fin ℓ → R) (x c : ι → R) :
    (∑ i ∈ t, c i • affineWireLabel s (k i, x i)) =
      affineWireLabel s (∑ i ∈ t, c i • k i, ∑ i ∈ t, c i * x i) := by
  calc
    _ = ∑ i ∈ t, affineWireLabel s (c i • (k i, x i)) := by simp only [map_smul]
    _ = affineWireLabel s (∑ i ∈ t, c i • (k i, x i)) := (map_sum _ _ _).symm
    _ = _ := by
      apply congrArg (affineWireLabel s)
      exact Prod.ext (map_sum (LinearMap.fst R (Fin ℓ → R) R) _ _)
        (map_sum (LinearMap.snd R (Fin ℓ → R) R) _ _)

end Cslib.Crypto.Protocols.Garbling
