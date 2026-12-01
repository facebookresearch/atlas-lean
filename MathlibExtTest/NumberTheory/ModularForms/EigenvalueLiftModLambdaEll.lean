/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.EigenvalueLiftModLambdaEll

open CongruenceSubgroup ModularFormClass MetaMathlibExt.DeligneSerre67

/-- A datum with finite residue field lifts to a true eigenform with finite residue field. -/
example {O : Subring ℂ} [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)]
    {N ℓ k : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N}
    (T : ℕ → ModularForm (Gamma1 N) (k : ℤ) →ₗ[ℂ] ModularForm (Gamma1 N) (k : ℤ))
    (hT : IsHeckeFamily ε T) {f : ModularForm (Gamma1 N) (k : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hf : IsDatum O N ℓ k ε f a) :
    ∃ (O' : Subring ℂ) (_ : IsDiscreteValuationRing O'),
      Finite (IsLocalRing.ResidueField O') ∧ O ≤ O' := by
  obtain ⟨O', h, hO, -, hfin, -⟩ := exists_true_eigenform_of_isDatum T hT hf
  exact ⟨O', h, hfin inferInstance, hO⟩
