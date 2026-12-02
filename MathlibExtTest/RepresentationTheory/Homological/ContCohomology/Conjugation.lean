/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RepresentationTheory.Homological.ContCohomology.Conjugation

/-! Tests for `MathlibExt.RepresentationTheory.Homological.ContCohomology.Conjugation`. -/

open CategoryTheory

namespace MathlibExtTest.Conjugation

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : TopRep k G}

-- The underlying representation of `TopRep.subrep A B` is Mathlib's
-- `Subrepresentation.toRepresentation B`.
example {H : Subgroup G} (B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)) :
    (A.subrep B).ρ.toRepresentation = B.toRepresentation :=
  rfl

-- Conjugation by `σ` is an isomorphism; its inverse is conjugation by `σ⁻¹`.
example (σ : G) {H K : Subgroup G} (hK : ∀ x, x ∈ K ↔ σ⁻¹ * x * σ ∈ H)
    {B : Subrepresentation (A.ρ.toRepresentation.comp H.subtype)}
    {B' : Subrepresentation (A.ρ.toRepresentation.comp K.subtype)}
    (hB' : ∀ a, a ∈ B' ↔ A.ρ σ⁻¹ a ∈ B) (n : ℕ) :
    IsIso (ContinuousCohomology.conj σ hK hB' n) :=
  ContinuousCohomology.isIso_conj σ hK hB' n

-- Conjugation by `1` on the full module (`B = ⊤`, `H = ⊤`) is the identity.
example (n : ℕ) :
    ContinuousCohomology.conj (A := A) (H := ⊤) (B := ⊤) 1 (fun x ↦ by simp)
      (fun a ↦ by simp) n = 𝟙 _ :=
  ContinuousCohomology.conj_one _ _ n

-- The page statement, item 3: restriction is induced by the inclusion and the identity.
example (H : Subgroup G) (n : ℕ) :
    ContinuousCohomology.restriction H A n =
      ContinuousCohomology.map ⟨H.subtype, continuous_subtype_val⟩ (𝟙 _) n :=
  (ContinuousCohomology.inflation_restriction_conjugation A n).2.2.2.2 H

end MathlibExtTest.Conjugation
