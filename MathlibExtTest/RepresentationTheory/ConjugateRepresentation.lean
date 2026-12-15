/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.ConjugateRepresentation

namespace MathlibExtTest.RepresentationTheory.ConjugateRepresentation

open scoped Pointwise
open MathlibExt.RepresentationTheory.ConjugateRepresentation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The conjugate `ghg⁻¹` of `h ∈ H` lies in `gHg⁻¹`. -/
theorem conj_mem (H : Subgroup G) (g h : G) (hh : h ∈ H) :
    g * h * g⁻¹ ∈ (MulAut.conj g • H : Subgroup G) :=
  Subgroup.smul_mem_pointwise_smul h (MulAut.conj g) H hh

/-- Webb's description: `ᵍh` acts on `ᵍV` as `h` acts on `V`. This rules out conjugating the
other way, by `g x g⁻¹`. -/
example (H : Subgroup G) (ρ : Representation R H V) (g h : G) (hh : h ∈ H) :
    conjRepresentation H ρ g ⟨g * h * g⁻¹, conj_mem H g h hh⟩ = ρ ⟨h, hh⟩ := by
  rw [conjRepresentation_apply]
  congr 2
  simp [mul_assoc]

/-- Conjugating by `1` acts by the original representation. -/
example (H : Subgroup G) (ρ : Representation R H V)
    (x : (MulAut.conj (1 : G) • H : Subgroup G)) :
    conjRepresentation H ρ 1 x = ρ ⟨x, by simpa using conj_inv_mul_mem H 1 x⟩ := by
  rw [conjRepresentation_apply]
  congr 2
  simp

end MathlibExtTest.RepresentationTheory.ConjugateRepresentation
