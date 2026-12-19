/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EisensteinKernelTriples

#print axioms MathlibExt.NumberTheory.eisenstein_nonhorizontal_isogeny_kernels_form_triples

-- At 11 there are twelve cyclic kernels, partitioned into four triples and no fixed ones.
example : ∃ σ : Equiv.Perm (Option (ZMod 11)), σ.cycleType = Multiset.replicate 4 3 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨_, σ, _, _, _, _, h⟩ :=
    MathlibExt.NumberTheory.eisenstein_nonhorizontal_isogeny_kernels_form_triples 11 (by decide)
  exact ⟨σ, h⟩
