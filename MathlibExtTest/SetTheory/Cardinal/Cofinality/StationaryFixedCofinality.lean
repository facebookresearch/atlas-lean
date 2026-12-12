/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Cardinal.Cofinality.StationaryFixedCofinality

/-! # Tests for ordinals of fixed cofinality -/

open Cardinal Ordinal Set

namespace MathlibExtTest.SetTheory.StationaryFixedCofinality

private noncomputable abbrev omegaTwo : Ordinal.{0} := (Order.succ (ℵ₁ : Cardinal.{0})).ord

private theorem cof_omegaTwo : omegaTwo.cof = Order.succ (ℵ₁ : Cardinal) :=
  (Cardinal.isRegular_succ Cardinal.aleph0_lt_aleph_one.le).cof_ord

/-- The two different cofinalities `ℵ₀` and `ℵ₁` give disjoint stationary sets below `ω₂`. -/
example : IsStationary {b : Iio omegaTwo | (b : Ordinal).cof = ℵ₀} ∧
    IsStationary {b : Iio omegaTwo | (b : Ordinal).cof = ℵ₁} ∧
    Disjoint {b : Iio omegaTwo | (b : Ordinal).cof = ℵ₀}
      {b : Iio omegaTwo | (b : Ordinal).cof = ℵ₁} := by
  have h1 : (ℵ₁ : Cardinal) < omegaTwo.cof := by
    rw [cof_omegaTwo]
    exact Order.lt_succ _
  exact ⟨Ordinal.isStationary_setOfPred_cof_eq Cardinal.isRegular_aleph0
      (Cardinal.aleph0_lt_aleph_one.trans h1),
    Ordinal.isStationary_setOfPred_cof_eq Cardinal.isRegular_aleph_one h1,
    pairwise_disjoint_fiber (fun b : Iio omegaTwo => (b : Ordinal).cof)
      Cardinal.aleph0_lt_aleph_one.ne⟩

/-- The result also applies to an ordinal sum, without replacing the ambient order by a cardinal. -/
example : IsStationary {b : Iio ((ℵ₁ : Cardinal.{0}).ord + (ℵ₁ : Cardinal.{0}).ord) |
    (b : Ordinal).cof = ℵ₀} := by
  apply Ordinal.isStationary_setOfPred_cof_eq Cardinal.isRegular_aleph0
  rw [Ordinal.cof_add _ Cardinal.isRegular_aleph_one.ord_pos.ne',
    Cardinal.isRegular_aleph_one.cof_ord]
  exact Cardinal.aleph0_lt_aleph_one

end MathlibExtTest.SetTheory.StationaryFixedCofinality
