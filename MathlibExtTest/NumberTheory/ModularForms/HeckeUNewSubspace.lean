/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeUNewSubspace

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeUNewSubspace`. -/

open CongruenceSubgroup

namespace MathlibExtTest.HeckeUNewSubspace

-- The adjoint of `U_p`, `p ∣ N`, is `W_N U_p W_N`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N) (f g : CuspForm (Gamma0 N) 2) :
    CuspForm.petersson (CuspForm.heckeULin 2 hpN f) g =
      CuspForm.petersson f
        (CuspForm.fricke N 2 (CuspForm.heckeULin 2 hpN (CuspForm.fricke N 2 g))) :=
  CuspForm.petersson_heckeULin hp hpN f g

-- `U_p`, `p ∣ N`, keeps a new form new.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N) {f : CuspForm (Gamma0 N) 2}
    (hf : f ∈ CuspForm.newSubmoduleGamma0 N 2) :
    CuspForm.heckeULin 2 hpN f ∈ CuspForm.newSubmoduleGamma0 N 2 :=
  CuspForm.heckeULin_mem_newSubmoduleGamma0 hp hpN hf

-- `W_N U_p` keeps a new form new.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N) {f : CuspForm (Gamma0 N) 2}
    (hf : f ∈ CuspForm.newSubmoduleGamma0 N 2) :
    CuspForm.fricke N 2 (CuspForm.heckeULin 2 hpN f) ∈ CuspForm.newSubmoduleGamma0 N 2 :=
  CuspForm.heckeULin_fricke_mem_newSubmoduleGamma0.2.1 _
    (CuspForm.heckeULin_fricke_mem_newSubmoduleGamma0.1 p hp hpN f hf)

-- `W_N` commutes with `T_ℓ`, `ℓ ∤ N`.
example {N ℓ : ℕ} [NeZero N] (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (f : CuspForm (Gamma0 N) 2) :
    CuspForm.fricke N 2 (CuspForm.heckeTLin 2 hℓ hℓN f) =
      CuspForm.heckeTLin 2 hℓ hℓN (CuspForm.fricke N 2 f) :=
  CuspForm.heckeULin_fricke_mem_newSubmoduleGamma0.2.2 ℓ hℓ hℓN f

end MathlibExtTest.HeckeUNewSubspace
