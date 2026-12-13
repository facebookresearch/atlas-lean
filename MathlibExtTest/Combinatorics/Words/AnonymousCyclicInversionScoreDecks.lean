/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.AnonymousCyclicInversionScoreDecks
public meta import MathlibExt.Combinatorics.Words.AnonymousCyclicInversionScoreDecks

open InvDeck
-- No cut multiplicities are provided in this five-cell, two-one reconstruction.
example (u v : ZMod 5 → Bool) (s t : ZMod 5 → ℤ) (hu : tracks 5 2 u s)
    (hv : tracks 5 2 v t) (h : ∀ k : ℤ,(∃ i,s i=k) ↔ ∃ i,t i=k) : ∃ a,∀ i,v (a+i)=u i := by
  obtain ⟨a,e⟩ := align 5 2 (by decide) u v s t hu hv (Set.ext h)
  exact ⟨a,fun i => (e i).2⟩
