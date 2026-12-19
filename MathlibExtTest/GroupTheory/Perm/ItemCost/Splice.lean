/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.ItemCost.Splice

/-! A swap can rejoin two different current cycles; the estimate applies in either case. -/

namespace Equiv.Perm.ItemCost.TestsSplice

example {n} (w : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    potential w 0 p ≤ (w a : ℤ) + w b + potential w 0 (Equiv.swap a b * p) :=
  potential_step w 0 (fun _ => Nat.zero_le _) p a b

end Equiv.Perm.ItemCost.TestsSplice
