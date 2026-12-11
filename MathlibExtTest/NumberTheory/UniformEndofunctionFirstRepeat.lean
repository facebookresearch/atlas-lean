/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UniformEndofunctionFirstRepeat

#print axioms MetaMathlibExt.uniform_endofunction_first_repeat_and_entry_joint_count

-- A first repeat at the third step has the same frequency for each of the three entry positions.
example (j : Fin 3) : Nat.card {f : Fin 4 → Fin 4 //
    Function.Injective (fun i : Fin 3 ↦ f^[i.val] 0) ∧ f^[3] 0 = f^[j.val] 0} = 24 := by
  simpa using (MetaMathlibExt.uniform_endofunction_first_repeat_and_entry_joint_count
    (0 : Fin 4) 2 (by decide)).1 j
