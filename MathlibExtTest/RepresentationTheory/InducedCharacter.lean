/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.InducedCharacter

/-! Tests for `MathlibExt.RepresentationTheory.InducedCharacter`. -/

namespace InducedCharacterTest

open Representation Representation.InducedCharacter

variable {G W : Type} [Group G] [Fintype G] (S : Subgroup G) [DecidablePred (· ∈ S)]
  [Fintype (RightCosets S)] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  (ρ : Representation ℚ S W)

-- The dimension of the induced representation.
example : Module.finrank ℚ (IndV S.subtype ρ) = S.index * Module.finrank ℚ W :=
  (finrank_ind_and_character ρ).2.1

-- The coset formula with the representatives `Quotient.out`.
example (g : G) :
    (ind S.subtype ρ).character g =
      ∑ q : RightCosets S, if h : Quotient.out q * g * (Quotient.out q)⁻¹ ∈ S then
        ρ.character ⟨_, h⟩ else 0 :=
  (finrank_ind_and_character ρ).2.2.1 Quotient.out (fun q ↦ Quotient.out_eq' q) g

-- The coset formula with any other system of representatives, here `s * Quotient.out` for a
-- fixed `s ∈ S`.
example (s : S) (g : G) :
    (ind S.subtype ρ).character g =
      ∑ q : RightCosets S, if h : (s * Quotient.out q) * g * (s * Quotient.out q)⁻¹ ∈ S then
        ρ.character ⟨_, h⟩ else 0 := by
  refine (finrank_ind_and_character ρ).2.2.1 (fun q ↦ s * Quotient.out q) (fun q ↦ ?_) g
  rw [← Quotient.out_eq' q]
  refine Quotient.sound' ?_
  rw [QuotientGroup.rightRel_apply, Quotient.out_eq']
  simp

-- The Frobenius formula over `ℚ`.
example [NeZero (Nat.card S : ℚ)] (g : G) :
    (ind S.subtype ρ).character g =
      ClassFunction.induced S (fun x ↦ if h : x ∈ S then ρ.character ⟨x, h⟩ else 0) g :=
  (finrank_ind_and_character ρ).2.2.2 g

-- The summand of the coset formula depends only on the coset.
example {x y : G} (hxy : (Quotient.mk'' x : RightCosets S) = Quotient.mk'' y) (g : G) :
    (if h : x * g * x⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0) =
      if h : y * g * y⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 :=
  term_eq_of_mk_eq ρ hxy g

end InducedCharacterTest
