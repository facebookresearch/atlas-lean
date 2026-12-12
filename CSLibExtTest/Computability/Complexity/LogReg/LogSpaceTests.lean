/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.LogSpace

/-! Checks for `mem_LogSpace_of_exec`: the nonempty words form a log-space language, decided by
the one-statement program `r₀ := |x|`. -/

namespace Cslib.Complexity.LogReg

open Function

/-- **Nonempty words are in `LogSpace`.** The program `r₀ := |x|` decides them through `r₀`. -/
example : (fun x : List Bool => !x.isEmpty) ∈ Cslib.Complexity.Classes.LogSpace := by
  refine mem_LogSpace_of_exec _ (.prim (.len (0 : Fin 1))) 0 1 fun x => ?_
  have hlt : x.length < 2 ^ (1 * Nat.log 2 (x.length + 1) + 1) := by
    rw [one_mul]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by norm_num) _)
  refine ⟨_, .prim (fun _ => by simp only [Pi.zero_apply]; positivity) fun i => ?_, ?_⟩
  · rw [Fin.fin_one_eq_zero i]
    simpa [Prim.apply] using hlt
  · cases x <;> simp [Prim.apply]

#print axioms mem_LogSpace_of_exec

end Cslib.Complexity.LogReg
