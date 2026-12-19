/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtTwoScaledLocalBasisGoodPrimes

open MetaMathlibExt
open scoped Matrix

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = 2) : Algebra.discr ℚ ![(1 / 3 : K), 2 * t] = 32 / 9 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (sqrt_two_scaled_local_basis_good_primes hK t ht 5 (by decide) (by decide)).2.1

/-- The lattice comparison at the inert prime `5`. -/
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = 2) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    Submodule.span ℤ_[5] ({(1 / 3 : ℚ_[5]) • (1 : TensorProduct ℚ ℚ_[5] K),
        (2 : ℚ_[5]) • TensorProduct.tmul ℚ (1 : ℚ_[5]) t} : Set (TensorProduct ℚ ℚ_[5] K)) =
      Submodule.span ℤ_[5] ({1, TensorProduct.tmul ℚ (1 : ℚ_[5]) t} :
        Set (TensorProduct ℚ ℚ_[5] K)) :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  (sqrt_two_scaled_local_basis_good_primes hK t ht 5 (by decide) (by decide)).2.2

/-- The lattice comparison at the split prime `7`. -/
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = 2) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    Submodule.span ℤ_[7] ({(1 / 3 : ℚ_[7]) • (1 : TensorProduct ℚ ℚ_[7] K),
        (2 : ℚ_[7]) • TensorProduct.tmul ℚ (1 : ℚ_[7]) t} : Set (TensorProduct ℚ ℚ_[7] K)) =
      Submodule.span ℤ_[7] ({1, TensorProduct.tmul ℚ (1 : ℚ_[7]) t} :
        Set (TensorProduct ℚ ℚ_[7] K)) :=
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  (sqrt_two_scaled_local_basis_good_primes hK t ht 7 (by decide) (by decide)).2.2
