/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MoreCapableChannelProducts

open InformationTheory

-- Apply both comparisons to the perfectly correlated fair input, not to a product prior.
example (K L : Bool → Bool → ℝ) (k0 : ∀ x y, 0 ≤ K x y) (l0 : ∀ x y, 0 ≤ L x y)
    (kn : ∀ x, ∑ y, K x y = 1) (ln : ∀ x, ∑ y, L x y = 1) :=
  more_capable_channel_products K L K L ⟨k0, kn⟩ ⟨l0, ln⟩ ⟨k0, kn⟩ ⟨l0, ln⟩
    (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun i => if i.1 = i.2 then 1 / 2 else 0) (by intro i; split <;> norm_num)
    (by rw [Fintype.sum_prod_type]; norm_num)
