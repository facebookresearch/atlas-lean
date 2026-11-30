/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Length

/-!
# Finite length in exact module sequences

For an exact short complex of modules, finite length of both endpoints implies finite
length of the middle. The maps need not be injective or surjective. For a short exact
sequence, the middle has finite length if and only if both endpoints have finite length.
The ring and module carrier universes are independent.
-/

public section
set_option autoImplicit false

open CategoryTheory

universe u v

namespace CategoryTheory.ShortComplex

/-- Over an arbitrary ring, an exact module short complex has finite-length middle term
if both endpoints have finite length. Endpoint monicity or epicity is not assumed, and
the module carrier universe is independent of the scalar universe. -/
theorem isFiniteLength_middle_of_exact {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (hS : S.Exact)
    (h₁ : IsFiniteLength R S.X₁) (h₃ : IsFiniteLength R S.X₃) :
    IsFiniteLength R S.X₂ := by
  letI : IsNoetherian R S.X₁ := (isFiniteLength_iff_isNoetherian_isArtinian.mp h₁).1
  letI : IsArtinian R S.X₁ := (isFiniteLength_iff_isNoetherian_isArtinian.mp h₁).2
  letI : IsNoetherian R S.X₃ := (isFiniteLength_iff_isNoetherian_isArtinian.mp h₃).1
  letI : IsArtinian R S.X₃ := (isFiniteLength_iff_isNoetherian_isArtinian.mp h₃).2
  have hr := hS.moduleCat_range_eq_ker
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_range_eq_ker S.f.hom S.g.hom hr,
      isArtinian_of_range_eq_ker S.f.hom S.g.hom hr⟩

/-- A monic first map embeds the left module into the middle module, so finite length
of the middle implies finite length of the left. Exactness is not required. -/
theorem isFiniteLength_left_of_mono {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) [Mono S.f]
    (h₂ : IsFiniteLength R S.X₂) : IsFiniteLength R S.X₁ :=
  h₂.of_injective (f := S.f.hom)
    ((ModuleCat.mono_iff_injective S.f).mp inferInstance)

/-- An epic second map presents the right module as a quotient of the middle module,
so finite length of the middle implies finite length of the right. -/
theorem isFiniteLength_right_of_epi {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) [Epi S.g]
    (h₂ : IsFiniteLength R S.X₂) : IsFiniteLength R S.X₃ :=
  h₂.of_surjective (f := S.g.hom)
    ((ModuleCat.epi_iff_surjective S.g).mp inferInstance)

/-- In a short exact sequence over an arbitrary ring, the middle module has finite
length if and only if both endpoint modules have finite length. -/
theorem isFiniteLength_middle_iff_of_shortExact {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (hS : S.ShortExact) :
    IsFiniteLength R S.X₂ ↔ IsFiniteLength R S.X₁ ∧ IsFiniteLength R S.X₃ := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  exact ⟨fun h₂ => ⟨S.isFiniteLength_left_of_mono h₂,
    S.isFiniteLength_right_of_epi h₂⟩,
    fun h => S.isFiniteLength_middle_of_exact hS.exact h.1 h.2⟩

end CategoryTheory.ShortComplex
