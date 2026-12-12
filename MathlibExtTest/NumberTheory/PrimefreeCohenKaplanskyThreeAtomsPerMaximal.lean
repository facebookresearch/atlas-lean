/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimefreeCohenKaplanskyThreeAtomsPerMaximal

open MetaMathlibExt

example (R : Type*) [CommRing R] [IsDomain R] (hnf : ¬ IsField R)
    (hnp : ∀ a : R, ¬ Prime a) (P : Finset R) (hP : ∀ p ∈ P, Irreducible p)
    (hf : ∀ x : R, x ≠ 0 → ∃ L : List R, (∀ p ∈ L, p ∈ P) ∧ Associated L.prod x)
    (M : Ideal R) (hM : M.IsMaximal) : ∃ a ∈ M, ∃ b ∈ M, ¬ Associated a b := by
  obtain ⟨a, ha, b, hb, _, _, _, _, _, h, _⟩ :=
    primefree_cohen_kaplansky_three_atoms_per_maximal R hnf hnp P hP hf M hM
  exact ⟨a, ha, b, hb, h⟩
