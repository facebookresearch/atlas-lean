/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.AtkinLehnerNewSubspace

/-! Tests for `MathlibExt.NumberTheory.ModularForms.AtkinLehnerNewSubspace`. -/

open CongruenceSubgroup ModularForm

namespace MathlibExtTest.AtkinLehnerNewSubspace

variable {N Q : ℕ} [NeZero N] (W : AtkinLehnerDatum N Q)

-- The Atkin–Lehner operator preserves the old subspace, in every weight.
example (k : ℤ) (f : CuspForm (Gamma0 N) k) (hf : f ∈ CuspForm.oldSubmoduleGamma0 N k) :
    CuspForm.atkinLehner W k f ∈ CuspForm.oldSubmoduleGamma0 N k :=
  CuspForm.atkinLehner_mem_oldSubmoduleGamma0 W hf

-- It preserves the new subspace in weight two.
example (f : CuspForm (Gamma0 N) 2) (hf : f ∈ CuspForm.newSubmoduleGamma0 N 2) :
    CuspForm.atkinLehner W 2 f ∈ CuspForm.newSubmoduleGamma0 N 2 :=
  CuspForm.atkinLehner_mem_newSubmoduleGamma0 W hf

-- An oldform `g ∣ diag(d, 1)` goes to an oldform.
example {R d : ℕ} (h : d * R ∣ N) (hR : R ≠ N) (g : CuspForm (Gamma0 R) 2) :
    CuspForm.atkinLehner W 2 (CuspForm.rescaleLin h 2 g) ∈ CuspForm.oldSubmoduleGamma0 N 2 :=
  CuspForm.atkinLehner_mem_oldSubmoduleGamma0 W
    (CuspForm.rescaleLin_mem_oldSubmoduleGamma0 h hR g)

end MathlibExtTest.AtkinLehnerNewSubspace
