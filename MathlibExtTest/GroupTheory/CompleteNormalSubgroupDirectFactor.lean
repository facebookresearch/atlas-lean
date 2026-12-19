/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CompleteNormalSubgroupDirectFactor

/-- A complete normal subgroup has a normal complement, its centralizer. -/
example {E : Type*} [Group E] (N : Subgroup E) [N.Normal] (hZ : Subgroup.center N = ⊥)
    (hinn : ∀ φ : MulAut N, ∃ n : N, φ = MulAut.conj n) :
    ∃ K : Subgroup E, K.Normal ∧ N.IsComplement' K :=
  have h := Subgroup.centralizer_normal_and_isComplement'_of_complete N hZ hinn
  ⟨_, h.1, h.2.2.2⟩

/-- The trivial subgroup is complete, and its centralizer is everything. -/
example {E : Type*} [Group E] :
    (⊥ : Subgroup E) ⊔ Subgroup.centralizer ((⊥ : Subgroup E) : Set E) = ⊤ :=
  (Subgroup.centralizer_normal_and_isComplement'_of_complete (⊥ : Subgroup E)
    (Subsingleton.elim _ _) (fun _ => ⟨1, Subsingleton.elim _ _⟩)).2.2.1
