/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.RescaleHeckeT

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewSubspaceGamma0` and
`MathlibExt.NumberTheory.ModularForms.RescaleHeckeT`. -/

open CongruenceSubgroup ModularFormClass

namespace MathlibExtTest.NewSubspaceGamma0

-- A form `g(pz)` from level `N / p` is old.
example {N p : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime) (hpN : p ∣ N)
    (g : CuspForm (Gamma0 (N / p)) k) :
    CuspForm.rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k g ∈
      CuspForm.oldSubmoduleGamma0 N k :=
  CuspForm.iSup_range_rescaleLin_prime_le_oldSubmoduleGamma0 <|
    Submodule.mem_iSup_of_mem p <| Submodule.mem_iSup_of_mem hp <|
      Submodule.mem_iSup_of_mem hpN (LinearMap.mem_range_self _ g)

-- Old and new forms are orthogonal, and only `0` is both.
example {N : ℕ} [NeZero N] {k : ℤ} {f : CuspForm (Gamma0 N) k}
    (hold : f ∈ CuspForm.oldSubmoduleGamma0 N k) (hnew : f ∈ CuspForm.newSubmoduleGamma0 N k) :
    f = 0 :=
  CuspForm.eq_zero_of_mem_oldSubmoduleGamma0_of_mem_newSubmoduleGamma0 hold hnew

-- `T_ℓ` preserves the old subspace.
example {N ℓ : ℕ} [NeZero N] {k : ℤ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    {f : CuspForm (Gamma0 N) k} (hf : f ∈ CuspForm.oldSubmoduleGamma0 N k) :
    CuspForm.heckeTLin k hℓ hℓN f ∈ CuspForm.oldSubmoduleGamma0 N k :=
  CuspForm.heckeTLin_mem_oldSubmoduleGamma0 hℓ hℓN hf

-- A normalized newform has `a₁ = 1`.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f) :
    qCoeff f 1 = 1 :=
  hf.2.1

end MathlibExtTest.NewSubspaceGamma0
