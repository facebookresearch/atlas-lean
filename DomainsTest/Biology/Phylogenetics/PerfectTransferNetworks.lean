/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PerfectTransferNetworks

/-! On the two-leaf counterexample, the universal character first appears at the root. -/

@[expose] public section

open Domains.Biology.Phylogenetics.PerfectTransfer

example : ∃ (N : Network (Fin 3)) (σ : N.leaves → Set Bool),
    (∃ l, N.Explains σ l) ∧ N.firstAppearances σ false = {0} := by
  obtain ⟨N, σ, _, edges, support, dataEq, explains, _⟩ :=
    Network.exists_twoLeafTree_explains_not_zeroRoot_singleGain
  refine ⟨N, σ, explains, ?_⟩
  have allAdmissible (v : Fin 3) : v ∈ N.admissible σ false := by
    intro w _
    rw [dataEq w]
    exact Or.inl rfl
  ext v
  constructor
  · rintro ⟨_, first⟩
    by_contra hv
    have e : N.support.Adj 0 v := by
      rw [support]
      exact (edges 0 v).2 ⟨rfl, hv⟩
    exact first 0 e (allAdmissible 0)
  · rintro (rfl : v = 0)
    refine ⟨allAdmissible 0, ?_⟩
    intro u e
    rw [support] at e
    exact (((edges u 0).1 e).2 rfl).elim
