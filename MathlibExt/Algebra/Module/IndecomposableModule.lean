/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Indecomposable modules

A module is indecomposable when it is non-zero and not the direct sum of two non-zero submodules.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

/-- The `R`-module `M` is indecomposable: non-zero and not the direct sum of two non-zero
submodules. -/
def IsIndecomposable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule R M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

end MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted
