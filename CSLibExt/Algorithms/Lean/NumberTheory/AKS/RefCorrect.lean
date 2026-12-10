/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref

/-!
# The arithmetic AKS test computes the AKS test

`aksRef`, which works with natural numbers only, agrees with `aksTest`.
-/

public section

namespace Cslib.Algorithms.Lean.AKS.Ref

theorem aksRef_eq_aksTest (n : ℕ) : aksRef n = aksTest n := by
  sorry

end Cslib.Algorithms.Lean.AKS.Ref
