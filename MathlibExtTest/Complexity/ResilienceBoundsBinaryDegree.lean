/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ResilienceBoundsBinaryDegree

open BinaryPolynomial Finset
open scoped BigOperators

-- For a balanced first-order immune truth table, the full and next-to-full coefficients vanish.
example {n : ℕ} (hn : 2 < n) (f : Finset (Fin n) → Bool) (a : Finset (Fin n) → ZMod 2)
    (rep : ∀ T, (if f T then (1 : ZMod 2) else 0) = ∑ U ∈ T.powerset, a U)
    (imm : ∀ J : Finset (Fin n), J.card ≤ 1 → ∀ z ⊆ J, 2^J.card *
      (univ.filter fun x : Finset (Fin n) => x ∩ J = z ∧ f x = true).card =
      (univ.filter fun x => f x).card)
    (bal : 2 * (univ.filter fun x => f x).card = 2^n) (S : Finset (Fin n)) (hS : n-2 < S.card) : a S = 0 :=
  (siegenthaler_degree_bounds (k := 1) f a rep imm).2 hn bal S (by omega)
