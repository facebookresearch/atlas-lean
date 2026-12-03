/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.TorusSecondReflectionEven

/-! # Fixed-column and paired-column cases on small rectangular tori -/

open MetaMathlibExt

example {T : Type*} [Fintype T] [DecidableEq T] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum 1 2 (cellR2F 1 2) σ = Fintype.card T + tileFixedCount σ 1 ^ 2 := by
  have h := rectangularTorus_r2f_even 1 2 σ hσ (by decide)
  norm_num [Nat.divisors_one] at h
  omega

example {T : Type*} [Fintype T] [DecidableEq T] (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    torusShiftSum 2 4 (cellR2F 2 4) σ = 2 *
      ((Fintype.card T ^ 4 + Fintype.card T ^ 2 * tileFixedCount σ 1 ^ 4) +
       (Fintype.card T ^ 4 + Fintype.card T ^ 2 * tileFixedCount σ 2 ^ 2)) := by
  have h := rectangularTorus_r2f_even 2 4 σ hσ (by decide)
  have hd : (2 : ℕ).divisors = {1, 2} := by decide
  have hp : Nat.totient 2 = 1 := by decide
  norm_num [hd, hp, Finset.sum_insert, Nat.lcm_self] at h
  omega
