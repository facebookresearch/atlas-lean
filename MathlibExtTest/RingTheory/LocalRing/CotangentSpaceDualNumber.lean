/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.CotangentSpaceDualNumber

/-! Tests for `MathlibExt.RingTheory.LocalRing.CotangentSpaceDualNumber`. -/

namespace CotangentSpaceDualNumberTest

open IsLocalRing

#check @dualCotangentSpaceEquivAlgHomDualNumber

section

variable {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
  (hres : Function.Surjective (algebraMap k (ResidueField R)))

/-- A dual-number point determines its form. -/
example (f : Module.Dual k (CotangentSpace R)) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres).symm
      (dualCotangentSpaceEquivAlgHomDualNumber hres f) = f :=
  Equiv.symm_apply_apply _ f

/-- The point of a form `f` has `ε`-coefficient `f([m])` at `m ∈ 𝔪`. -/
example (f : Module.Dual k (CotangentSpace R)) (m : maximalIdeal R) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres f m).snd =
      f ((maximalIdeal R).toCotangent m) := by
  simp

/-- The point of a form `f` sends `c + m`, for `c ∈ k` and `m ∈ 𝔪`, to `c + f([m]) ε`. -/
example (f : Module.Dual k (CotangentSpace R)) (c : k) (m : maximalIdeal R) :
    dualCotangentSpaceEquivAlgHomDualNumber hres f (algebraMap k R c + (m : R)) =
      TrivSqZeroExt.inl c + TrivSqZeroExt.inr (f ((maximalIdeal R).toCotangent m)) := by
  ext
  · rw [dualCotangentSpaceEquivAlgHomDualNumber_apply_fst, map_add, AlgHom.commutes,
      CotangentSpaceKaehler.lift_of_mem hres m.2, add_zero, Algebra.algebraMap_self_apply]
    simp
  · rw [map_add, TrivSqZeroExt.snd_add, AlgHom.commutes,
      dualCotangentSpaceEquivAlgHomDualNumber_apply_snd]
    simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- The form of a `k`-algebra map `φ : R → k[ε]` takes `[m]` to the `ε`-coefficient of `φ m`. -/
example (φ : R →ₐ[k] DualNumber k) (m : maximalIdeal R) :
    (dualCotangentSpaceEquivAlgHomDualNumber hres).symm φ ((maximalIdeal R).toCotangent m) =
      (φ m).snd := by
  simp

/-- Every `k`-algebra map `R → k[ε]` maps `𝔪` into `εk`. -/
example (φ : R →ₐ[k] DualNumber k) {m : R} (hm : m ∈ maximalIdeal R) : (φ m).fst = 0 :=
  CotangentSpaceDualNumber.fst_eq_zero_of_mem φ hm

end

end CotangentSpaceDualNumberTest
