/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.WeightOneLiftOverCompletion

open Polynomial MetaMathlibExt.WeightOneLiftOverCompletion

/-- The reversed characteristic polynomial of a `2 × 2` matrix commutes with `ℤ → ZMod 5`. -/
example (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (Int.castRingHom (ZMod 5))).charpolyRev = M.charpolyRev.map (Int.castRingHom _) :=
  charpolyRev_map_fin_two _ M

/-- Specialising the lifting hypothesis to the trivial group in dimension one gives a lift whose
reduction is the given representation. -/
example (hLift : FiniteGroupRepLift) (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (ρbar : Unit →* GL (Fin 1) (IsLocalRing.ResidueField R)) :
    ∃ ρ : Unit →* GL (Fin 1) R,
      (ρ () : Matrix (Fin 1) (Fin 1) R).map (IsLocalRing.residue R) = ρbar () := by
  obtain ⟨ρ, hρ⟩ := hLift R Unit 1 (by simp) ρbar
  exact ⟨ρ, hρ ()⟩

open IsDedekindDomain in
/-- Transporting the residue of `a ∈ ℤ` in the completion at `v` through `residueEquivOfKer`
recovers the reduction of `a` modulo `5`. -/
example (v : HeightOneSpectrum ℤ) (hker : RingHom.ker (Int.castRingHom (ZMod 5)) = v.asIdeal)
    (a : ℤ) :
    residueEquivOfKer (K := ℚ) v (Int.castRingHom (ZMod 5)) (ZMod.ringHom_surjective _) hker
      (IsLocalRing.residue _ (algebraMap ℤ (v.adicCompletionIntegers ℚ) a)) =
        Int.castRingHom (ZMod 5) a :=
  residueEquivOfKer_residue v _ _ hker a
