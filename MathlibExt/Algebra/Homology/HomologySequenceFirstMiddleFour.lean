/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# First and middle homology maps of original short exact sequences

The native long exact sequence supplies the four-lemma segments for the first
and middle terms. Every segment uses the original homology maps and native
connecting morphisms. At a degree with no incoming or outgoing shape relation,
the native mono or epi homology endpoint replaces the absent segment.

The statements apply to any complex shape in an abelian category, including
ordinary unbounded integer complexes. No derived category or model is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian ComposableArrows

namespace HomologicalComplex.HomologySequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}
    {S T : ShortComplex (HomologicalComplex C c)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)

/-- **First-term injectivity from the preceding four-term segment.**

For a map of original short exact sequences, \(H_j(φ_1)\) is mono when
\(H_j(φ_2)\) and every preceding \(H_i(φ_3)\) are mono, while each
preceding \(H_i(φ_2)\) is epi, for \(c(i,j)\).

Source: derived here.
-/
theorem mono_homologyMap_first (j : I)
    (h₂ : Mono (homologyMap φ.τ₂ j))
    (h₂prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₃prev : ∀ i, c.Rel i j → Mono (homologyMap φ.τ₃ i)) :
    Mono (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δ₀.δlast
    · exact (composableArrows₅_exact hT i j hij).δ₀.δlast
    · exact h₂prev i hij
    · exact h₃prev i hij
    · exact h₂
  · have := hT.mono_f
    have : Mono (homologyMap T.f j) :=
      mono_homologyMap_of_mono_of_not_rel T.f j (by simpa using hj)
    have hcomm : homologyMap φ.τ₁ j ≫ homologyMap T.f j =
        homologyMap S.f j ≫ homologyMap φ.τ₂ j := by
      simp only [← homologyMap_comp, φ.comm₁₂]
    have : Mono (homologyMap S.f j) := by
      have := hS.mono_f
      exact mono_homologyMap_of_mono_of_not_rel S.f j (by simpa using hj)
    have : Mono (homologyMap φ.τ₂ j) := h₂
    exact mono_of_mono_fac hcomm

/-- **First-term surjectivity from the preceding four-term segment.**

For \(c(i,j)\), epi maps \(H_i(φ_3),H_j(φ_2)\) and a mono map
\(H_j(φ_3)\) make \(H_j(φ_1)\) epi. Without an incoming relation,
the original first homology inclusion gives the endpoint conclusion.

Source: derived here.
-/
theorem epi_homologyMap_first (j : I)
    (h₃prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₂ : Epi (homologyMap φ.τ₂ j))
    (h₃ : Mono (homologyMap φ.τ₃ j)) :
    Epi (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply epi_of_epi_of_epi_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hT i j hij).δ₀.δ₀
    · exact h₃prev i hij
    · exact h₂
    · exact h₃
  · have := hT.mono_f
    have : Mono (homologyMap T.f j) :=
      mono_homologyMap_of_mono_of_not_rel T.f j (by simpa using hj)
    exact CategoryTheory.ShortComplex.epi_of_mono_of_epi_of_mono
      ((homologyFunctor C c j).mapShortComplex.map φ)
      (hS.homology_exact₂ j) inferInstance h₂ h₃

/-- **Middle-term injectivity from the preceding four-term segment.**

For \(c(i,j)\), epi \(H_i(φ_3)\) and mono \(H_j(φ_1),H_j(φ_3)\)
make \(H_j(φ_2)\) mono. With no incoming relation, the original first
homology inclusion provides the endpoint hypothesis of the three lemma.

Source: derived here.
-/
theorem mono_homologyMap_middle (j : I)
    (h₃prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₁ : Mono (homologyMap φ.τ₁ j))
    (h₃ : Mono (homologyMap φ.τ₃ j)) :
    Mono (homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hT i j hij).δ₀.δ₀
    · exact h₃prev i hij
    · exact h₁
    · exact h₃
  · have := hT.mono_f
    have : Mono (homologyMap T.f j) :=
      mono_homologyMap_of_mono_of_not_rel T.f j (by simpa using hj)
    exact CategoryTheory.ShortComplex.mono_of_mono_of_mono_of_mono
      ((homologyFunctor C c j).mapShortComplex.map φ)
      (hS.homology_exact₂ j) inferInstance h₁ h₃

/-- **Middle-term surjectivity from the following four-term segment.**

For \(c(i,j)\), epi \(H_i(φ_1),H_i(φ_3)\) and mono \(H_j(φ_1)\)
make \(H_i(φ_2)\) epi. With no outgoing relation, the original last
homology projection gives the endpoint hypothesis of the three lemma.

Source: derived here.
-/
theorem epi_homologyMap_middle (i : I)
    (h₁ : Epi (homologyMap φ.τ₁ i))
    (h₃ : Epi (homologyMap φ.τ₃ i))
    (h₁next : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    Epi (homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δlast.δlast
    · exact (composableArrows₅_exact hT i j hij).δlast.δlast
    · exact h₁
    · exact h₃
    · exact h₁next j hij
  · have := hS.epi_g
    have : Epi (homologyMap S.g i) :=
      epi_homologyMap_of_epi_of_not_rel S.g i (by simpa using hi)
    exact CategoryTheory.ShortComplex.epi_of_epi_of_epi_of_epi
      ((homologyFunctor C c i).mapShortComplex.map φ)
      (hT.homology_exact₂ i) inferInstance h₁ h₃

/-- **First-term isomorphism with original neighboring hypotheses.**

Isomorphisms \(H_j(φ_2)\) and all preceding \(H_i(φ_3)\), together
with preceding epi \(H_i(φ_2)\) and mono \(H_j(φ_3)\), make
\(H_j(φ_1)\) an isomorphism.

Source: derived here.
-/
theorem isIso_homologyMap_first (j : I)
    (h₂ : IsIso (homologyMap φ.τ₂ j))
    (h₃prev : ∀ i, c.Rel i j → IsIso (homologyMap φ.τ₃ i))
    (h₂prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₃ : Mono (homologyMap φ.τ₃ j)) :
    IsIso (homologyMap φ.τ₁ j) := by
  letI := h₂
  have hm := mono_homologyMap_first φ hS hT j inferInstance h₂prev (fun i hij => by
    letI := h₃prev i hij
    infer_instance)
  have he := epi_homologyMap_first φ hS hT j (fun i hij => by
    letI := h₃prev i hij
    infer_instance) inferInstance h₃
  letI := hm
  letI := he
  exact isIso_of_mono_of_epi _

/-- **Middle-term isomorphism with original neighboring hypotheses.**

Isomorphisms \(H_i(φ_1),H_i(φ_3)\), preceding epi \(H_k(φ_3)\),
and following mono \(H_j(φ_1)\) make \(H_i(φ_2)\) an isomorphism.

Source: derived here.
-/
theorem isIso_homologyMap_middle (i : I)
    (h₁ : IsIso (homologyMap φ.τ₁ i))
    (h₃ : IsIso (homologyMap φ.τ₃ i))
    (h₃prev : ∀ k, c.Rel k i → Epi (homologyMap φ.τ₃ k))
    (h₁next : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    IsIso (homologyMap φ.τ₂ i) := by
  letI := h₁
  letI := h₃
  have hm := mono_homologyMap_middle φ hS hT i h₃prev inferInstance inferInstance
  have he := epi_homologyMap_middle φ hS hT i inferInstance inferInstance h₁next
  letI := hm
  letI := he
  exact isIso_of_mono_of_epi _

end HomologicalComplex.HomologySequence
