/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FifthCollisionParitySign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate the eight cells of a physical cube law, in binary order. All single-bit
-- erasures agree, yet the signs of the parity perturbation differ at five draws.
example :
    let P := (![131,127,121,121,128,126,126,120] : Fin 8 → ℕ)
    let R := (![129,129,123,119,130,124,124,122] : Fin 8 → ℕ)
    let raw := fun (p : Fin 8 → ℕ) (k : ℕ) => ∑ i,(p i:ℤ)^k
    raw P 1=1000 ∧ raw R 1=1000 ∧ raw P 2=raw R 2 ∧ raw P 3=raw R 3 ∧
      raw P 4=raw R 4 ∧ raw P 5≠raw R 5 ∧
        ∀ i : Fin 8,∀ d∈({1,2,4}:Finset ℕ),P i+P ⟨(i.val^^^d)%8,Nat.mod_lt _ (by decide)⟩=
          R i+R ⟨(i.val^^^d)%8,Nat.mod_lt _ (by decide)⟩ := by
  intro P R raw; norm_num [raw,P,R,Fin.sum_univ_succ]; intro i; fin_cases i <;> decide
