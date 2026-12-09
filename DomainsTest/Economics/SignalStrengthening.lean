/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SignalStrengthening

/-!
# Tests of the signal definitions

Joining a signal with the trivial signal keeps its realizations, and the strengthening of a
relation, applied to the trivial signal, gives the relation on the joins with it.
-/

open Domains.Economics.SignalStrengthening

-- Joining with the trivial signal keeps the realizations of `π`.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (π : Signal Ω) :
    (Signal.join Ω π (Signal.trivial Ω)).realizations = π.realizations := by
  have key : ∀ s ∈ π.realizations, s ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) = s :=
    fun s hs => Set.inter_eq_left.mpr (π.mem_subset s hs)
  ext u
  constructor
  · intro h
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image] at h
    obtain ⟨⟨⟨s, t⟩, hst, hstu⟩, -⟩ := h
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    have ht' : t = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := Finset.mem_singleton.mp ht
    subst hstu
    rw [ht', key s hs]
    exact hs
  · intro hu
    simp only [Signal.join, joinRealizations, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(u, Set.univ ×ˢ Set.Icc (0 : ℝ) 1),
      Finset.mem_product.mpr ⟨hu, Finset.mem_singleton_self _⟩, key u hu⟩, π.mem_nonempty u hu⟩

-- The strengthening of `P`, tested against the trivial signal, gives `P` on the joins.
example (Ω : Type) [Fintype Ω] [Nonempty Ω] (P : Signal Ω → Signal Ω → Prop)
    (π π' : Signal Ω) (h : strengthening Ω P π π') :
    P (Signal.join Ω π (Signal.trivial Ω)) (Signal.join Ω π' (Signal.trivial Ω)) :=
  h (Signal.trivial Ω)
