/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountEndpointOrder
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (n : ℕ) (a : Fin (n+1) → ℝ) (pa : ∀ i, 0 < a i) (tot : (∑ i, a i)=1)
    (z : Fin (n+1) → ℝ) (defn : ∀ i,z i=log (a i/(n.choose i.val:ℝ)))
    (shape : ∀ i j k : Fin (n+1), i<j → j<k →
      ((j.val:ℝ)-i.val)*z k+((k.val:ℝ)-j.val)*z i ≤ ((k.val:ℝ)-i.val)*z j)
    (zero : (1/2:ℝ)^n ≤ a 0) :
    ∀ k : ℕ,(∑ i : Fin (n+1) with k ≤ i.val,a i) ≤
      ∑ i : Fin (n+1) with k ≤ i.val,(n.choose i.val:ℝ)*(1/2)^i.val*(1/2)^(n-i.val) := by
  have h := count_endpoint_order n a pa tot (1/2) (by constructor <;> norm_num)
  have sh := h (by simpa only [←defn] using shape)
  norm_num at sh
  exact sh.1.mpr (by simpa using zero)
