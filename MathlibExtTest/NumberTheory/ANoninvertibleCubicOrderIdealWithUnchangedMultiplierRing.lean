/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ANoninvertibleCubicOrderIdealWithUnchangedMultiplierRing

open MetaMathlibExt

example {K : Type*} [Field K] [CharZero K] (t : K) (h : t ^ 3 = 2)
    (e : Module.Basis (Fin 3) ℚ K) (E : ⇑e = ![1, t, t ^ 2]) :
    ∃ (A : Subring K) (I : Ideal A), Nonempty (A ⧸ I ≃+* ZMod 8) ∧ ¬I.IsPrime := by
  obtain ⟨A,I,L,_,_,_,q,np,_⟩ :=
    a_noninvertible_cubic_order_ideal_with_unchanged_multiplier_ring t h e E
  exact ⟨A,I,q,np⟩
