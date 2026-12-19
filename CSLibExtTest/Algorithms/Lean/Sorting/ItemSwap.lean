/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sorting.ItemSwap
meta import CSLibExt.Algorithms.Lean.Sorting.ItemSwap

/-! The goal is not necessarily the identity; zero prices do not erase item identities. -/

namespace Cslib.Algorithms.Lean.ItemSwap.TestsItemSwap

private def check : IO Unit := do
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2; let q : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let w (_ : Fin 3) := 0; let (v,s) := solve w p q
  unless v==0 && replay p s == q && !s.isEmpty do throw (IO.userError "zero-price target")
  unless (solve (fun _ : Fin 0 => 7) 1 1).2.isEmpty do throw (IO.userError "empty permutation")
#eval check

end Cslib.Algorithms.Lean.ItemSwap.TestsItemSwap
