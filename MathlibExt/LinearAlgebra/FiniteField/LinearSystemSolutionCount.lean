/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Solution counts of surjective linear systems over finite fields

Over a finite field `K` with `q` elements, a surjective linear map `A : Kⁿ → Kᵏ` has exactly
`q ^ (n - k)` solutions to `A x = b` for every `b`: the solution set is a coset of `ker A`, whose
dimension is `n - k` by rank–nullity.

## Main results

* `LinearMap.card_fiber_of_surjective`: the solution count.
-/

@[expose] public section

namespace LinearMap

/-- Over a finite field `K`, a surjective linear map `A : (Fin n → K) →ₗ[K] (Fin k → K)` has exactly
`#K ^ (n - k)` solutions of `A x = b` for every `b`. -/
theorem card_fiber_of_surjective {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n k : ℕ}
    (A : (Fin n → K) →ₗ[K] (Fin k → K)) (hA : Function.Surjective A) (b : Fin k → K) :
    Fintype.card {x : Fin n → K // A x = b} = Fintype.card K ^ (n - k) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hA b
  let e : {x : Fin n → K // A x = b} ≃ LinearMap.ker A :=
    { toFun := fun x => ⟨x.1 - x₀, by
        change A (x.1 - x₀) = 0
        rw [A.map_sub, x.property, hx₀, sub_self]⟩
      invFun := fun y => ⟨y.1 + x₀, by
        have hy : A y.1 = 0 := y.property
        rw [A.map_add, hy, hx₀, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right y.1 x₀) }
  have hdim_ker : Module.finrank K (LinearMap.ker A) = n - k := by
    have h := LinearMap.finrank_range_add_finrank_ker A
    rw [LinearMap.range_eq_top.mpr hA, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := K), hdim_ker]

end LinearMap
