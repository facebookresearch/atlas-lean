/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGamma0

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeAdjointGamma0`. -/

open CongruenceSubgroup

namespace MathlibExtTest.HeckeAdjointGamma0

-- `T_p` is self-adjoint: `⟨T_p f, g⟩ = ⟨f, T_p g⟩`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (f g : CuspForm (Gamma0 N) 2) :
    (CuspForm.heckeTLin 2 hp hpN f).petersson g = f.petersson (CuspForm.heckeTLin 2 hp hpN g) :=
  CuspForm.petersson_heckeTLin hp hpN f g

-- `⟨T_p f, f⟩` is real.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N) (f : CuspForm (Gamma0 N) 2) :
    starRingEnd ℂ ((CuspForm.heckeTLin 2 hp hpN f).petersson f) =
      (CuspForm.heckeTLin 2 hp hpN f).petersson f := by
  rw [← CuspForm.petersson_conj_symm, CuspForm.petersson_heckeTLin]

end MathlibExtTest.HeckeAdjointGamma0
