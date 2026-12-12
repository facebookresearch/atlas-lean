/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.SemisimpleClassification

open Matrix Matrix.GeneralLinearGroup

#check @semisimple_classification

-- The trivial subgroup is semisimple: every line has a complement, and it lies in a Cartan
-- subgroup or one of the other cases.
example (ℓ : ℕ) [Fact ℓ.Prime] :
    (∀ X : SpecialLinearGroup (Fin 2) (ZMod ℓ), SpecialLinearGroup.toGL X ∈ (⊥ : Subgroup _)) ∨
      (∃ T : Subgroup (GL (Fin 2) (ZMod ℓ)), IsCartanSubgroup T ∧ ⊥ ≤ T) ∨
      (∃ T : Subgroup (GL (Fin 2) (ZMod ℓ)), IsCartanSubgroup T ∧
        ⊥ ≤ Subgroup.normalizer (T : Set (GL (Fin 2) (ZMod ℓ))) ∧ ¬(⊥ : Subgroup _) ≤ T) ∨
      Nonempty ((⊥ : Subgroup (GL (Fin 2) (ZMod ℓ))).map
        (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))) ≃* alternatingGroup (Fin 4)) ∨
      Nonempty ((⊥ : Subgroup (GL (Fin 2) (ZMod ℓ))).map
        (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))) ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty ((⊥ : Subgroup (GL (Fin 2) (ZMod ℓ))).map
        (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod ℓ)))) ≃* alternatingGroup (Fin 5)) :=
  semisimple_classification fun L _ _ => ⟨_, (exists_isCompl L).choose_spec, fun g hg => by
    rw [Subgroup.mem_bot.1 hg]; simp⟩
