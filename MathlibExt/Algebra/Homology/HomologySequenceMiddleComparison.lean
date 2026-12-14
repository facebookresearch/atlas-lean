/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Middle-map comparison in a short exact sequence of complexes

For a morphism of short exact sequences of homological complexes, quasi-isomorphisms
on the first and third complexes imply a quasi-isomorphism on the middle complex.
The proof uses the native natural homology sequence and four lemmas. At an endpoint
of an arbitrary complex shape, the native monicity or epicity of the homology map
replaces the absent connecting term. No extension of the index set is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.ComposableArrows CategoryTheory.Abelian

universe u v w

namespace HomologicalComplex.HomologySequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

/-- Quasi-isomorphisms on the two ends of an actual short exact sequence earn a
quasi-isomorphism on its middle complex, including endpoints of the complex shape. -/
theorem quasiIso_τ₂ (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  letI : QuasiIso φ.τ₁ := h₁
  letI : QuasiIso φ.τ₃ := h₃
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Mono (homologyMap φ.τ₂ i) := by
    by_cases hi : ∃ j, c.Rel j i
    · obtain ⟨j, hji⟩ := hi
      apply mono_of_epi_of_mono_of_mono
        ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT j i hji))
      · exact (composableArrows₅_exact hS j i hji).δ₀.δ₀
      · exact (composableArrows₅_exact hT j i hji).δ₀.δ₀
      · change Epi (homologyMap φ.τ₃ j)
        infer_instance
      · change Mono (homologyMap φ.τ₁ i)
        infer_instance
      · change Mono (homologyMap φ.τ₃ i)
        infer_instance
    · haveI : Mono T.f := hT.mono_f
      haveI : Mono (homologyMap T.f i) :=
        mono_homologyMap_of_mono_of_not_rel T.f i (by simpa using hi)
      exact ShortComplex.mono_of_mono_of_mono_of_mono
        ((homologyFunctor C c i).mapShortComplex.map φ)
        (hS.homology_exact₂ i) inferInstance inferInstance inferInstance
  haveI : Epi (homologyMap φ.τ₂ i) := by
    by_cases hi : ∃ j, c.Rel i j
    · obtain ⟨j, hij⟩ := hi
      apply epi_of_epi_of_epi_of_mono
        ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT i j hij))
      · exact (composableArrows₅_exact hS i j hij).δlast.δlast
      · exact (composableArrows₅_exact hT i j hij).δlast.δlast
      · change Epi (homologyMap φ.τ₁ i)
        infer_instance
      · change Epi (homologyMap φ.τ₃ i)
        infer_instance
      · change Mono (homologyMap φ.τ₁ j)
        infer_instance
    · haveI : Epi S.g := hS.epi_g
      haveI : Epi (homologyMap S.g i) :=
        epi_homologyMap_of_epi_of_not_rel S.g i (by simpa using hi)
      exact ShortComplex.epi_of_epi_of_epi_of_epi
        ((homologyFunctor C c i).mapShortComplex.map φ)
        (hT.homology_exact₂ i) inferInstance inferInstance inferInstance
  exact isIso_of_mono_of_epi _

end HomologicalComplex.HomologySequence
