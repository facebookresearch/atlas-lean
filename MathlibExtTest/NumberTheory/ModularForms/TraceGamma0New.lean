/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.TraceGamma0New

/-! Tests for `MathlibExt.NumberTheory.ModularForms.TraceGamma0New`. -/

open CongruenceSubgroup

namespace MathlibExtTest.TraceGamma0New

-- The trace of a new form of level `N` to a proper divisor `M` of `N` is `0`.
example {M N : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N) (hM : M ≠ N)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ CuspForm.newSubmoduleGamma0 N 2) :
    CuspForm.trace (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) f = 0 :=
  CuspForm.trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0 hMN hM hf

-- The case `M = N / p` for a prime `p ∣ N`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    {f : CuspForm (Gamma0 N) 2} (hf : f ∈ CuspForm.newSubmoduleGamma0 N 2) :
    haveI : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N))
      hpN) hp.pos).ne'⟩
    CuspForm.trace (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 (N / p))) f = 0 :=
  haveI : NeZero (N / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N))
    hpN) hp.pos).ne'⟩
  CuspForm.trace_eq_zero_of_dvd_of_ne_of_mem_newSubmoduleGamma0 (Nat.div_dvd_of_dvd hpN)
    (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) hp.one_lt).ne hf

end MathlibExtTest.TraceGamma0New
