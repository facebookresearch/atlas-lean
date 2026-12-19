/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SaturatedHeckeChainsWithFixedRankTwoQuotient

import Mathlib

open Finset

example {Λ : Type*} [AddCommGroup Λ] (L : AddSubgroup Λ)
    (e : (Λ ⧸ L) ≃+ (ZMod 81 × ZMod 27)) :
    Nat.card {f : Fin 7 → Set.Ici L // Monotone f ∧
      ∀ i, Nat.card ((f i).val.map (QuotientAddGroup.mk' L)) = 3 ^ i.val} = 523 := by
  have h := MetaMathlibExt.saturated_hecke_chains_with_fixed_rank_two_quotient
    3 4 3 (by decide) L e
  have num : (∑ i ∈ Finset.range 4,
      (if i = 0 then (1 : ℤ) else (Nat.choose 7 i : ℤ) - Nat.choose 7 (i - 1)) * 3 ^ i) = 523 :=
    by decide +kernel
  exact_mod_cast h.trans num

example {Λ : Type*} [AddCommGroup Λ] (L : AddSubgroup Λ) (e : (Λ ⧸ L) ≃+ (ZMod 8 × ZMod 8)) :
    Nat.card {f : Fin 6 → Set.Ici L // Monotone f ∧
      ∀ i, Nat.card ((f i).val.map (QuotientAddGroup.mk' L)) = 2 ^ i.val} = 87 := by
  have h := MetaMathlibExt.saturated_hecke_chains_with_fixed_rank_two_quotient
    2 3 3 (by decide) L e
  have num : (∑ i ∈ Finset.range 4,
      (if i = 0 then (1 : ℤ) else (Nat.choose 6 i : ℤ) - Nat.choose 6 (i - 1)) * 2 ^ i) = 87 :=
    by decide +kernel
  exact_mod_cast h.trans num
