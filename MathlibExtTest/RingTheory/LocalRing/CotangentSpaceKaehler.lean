/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler

/-! Tests for `MathlibExt.RingTheory.LocalRing.CotangentSpaceKaehler`. -/

namespace CotangentSpaceKaehlerTest

open IsLocalRing KaehlerDifferential TensorProduct

#check @cotangentSpaceEquivTensorKaehler
#check @rank_cotangentSpace_eq_rank_tensorKaehler
#check @finrank_cotangentSpace_eq_finrank_tensorKaehler

/-- If `k → κ` is surjective and `κ ⊗ Ω` has rank `d` over `κ`, the cotangent space has
dimension `d` over `k`. -/
example {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (hres : Function.Surjective (algebraMap k (ResidueField R))) (d : ℕ)
    (h : Module.rank (ResidueField R) (ResidueField R ⊗[R] Ω[R⁄k]) = d) :
    Module.rank k (CotangentSpace R) = d :=
  (rank_cotangentSpace_eq_rank_tensorKaehler hres).trans h

/-- The equivalence sends the class of `m ∈ 𝔪` to `1 ⊗ dm`. -/
example {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    (hres : Function.Surjective (algebraMap k (ResidueField R))) (m : maximalIdeal R) :
    cotangentSpaceEquivTensorKaehler hres ((maximalIdeal R).toCotangent m) =
      1 ⊗ₜ D k R (m : R) :=
  cotangentSpaceEquivTensorKaehler_toCotangent hres m

section Helpers

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
  (hres : Function.Surjective (algebraMap k (ResidueField R))) (c : k) (m : maximalIdeal R)

/-- The lift of `c + m`, for `c ∈ k` and `m ∈ 𝔪`, is `c`. -/
example : CotangentSpaceKaehler.lift hres (algebraMap k R c + (m : R)) = c := by
  rw [map_add, AlgHom.commutes, CotangentSpaceKaehler.lift_of_mem hres m.2, add_zero,
    Algebra.algebraMap_self_apply]

/-- `toFun` sends `c + m` to the class of `m`. -/
example : CotangentSpaceKaehler.toFun hres (algebraMap k R c + (m : R)) =
    (maximalIdeal R).toCotangent m := by
  change CotangentSpaceKaehler.derivation hres (algebraMap k R c + (m : R)) = _
  rw [map_add, Derivation.map_algebraMap, zero_add, CotangentSpaceKaehler.derivation_of_mem]

/-- The derivation sends `c + m` to the class of `m`. -/
example : CotangentSpaceKaehler.derivation hres (algebraMap k R c + (m : R)) =
    (maximalIdeal R).toCotangent m := by
  rw [map_add, Derivation.map_algebraMap, zero_add, CotangentSpaceKaehler.derivation_of_mem]

/-- `ofTensor` sends `x ⊗ d(c + m)` to `x • [m]`. -/
example (x : ResidueField R) :
    CotangentSpaceKaehler.ofTensor hres (x ⊗ₜ D k R (algebraMap k R c + (m : R))) =
      x • (maximalIdeal R).toCotangent m := by
  simp only [CotangentSpaceKaehler.ofTensor, LinearMap.restrictScalars_apply,
    LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, map_add,
    Derivation.map_algebraMap, zero_add, CotangentSpaceKaehler.derivation_of_mem]

end Helpers

end CotangentSpaceKaehlerTest
