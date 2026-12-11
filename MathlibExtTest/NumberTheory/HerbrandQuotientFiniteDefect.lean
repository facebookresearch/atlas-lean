/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HerbrandQuotientFiniteDefect

#print axioms MathlibExt.NumberTheory.cyclic_herbrand_quotient_invariant_under_finite_kernel_and_cokernel

open CategoryTheory TateCohomology

example {G : Type} [Group G] [Fintype G] [IsCyclic G] {A B : Rep ℤ G} (f : A ⟶ B)
    (hk : Finite f.hom.toLinearMap.ker) (hc : Finite (B.V ⧸ f.hom.toLinearMap.range))
    (b : HerbrandFinite B) : ∃ a, herbrandQuotient A a = herbrandQuotient B b := by
  have H :=
    MathlibExt.NumberTheory.cyclic_herbrand_quotient_invariant_under_finite_kernel_and_cokernel
      f hk hc
  exact ⟨H.1.mpr b,H.2 _ _⟩
