/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequence.ComparisonVanishing

/-!
# Quasi-isomorphisms in a comparison of short exact sequences

Let `φ : S ⟶ T` be a morphism between short exact sequences of complexes
in an abelian category. The long exact homology sequences give separate
monomorphism and epimorphism criteria for the first and middle comparison
maps. The conditions involve the homology maps in the degree in question
and in its adjacent degrees. At an end of the complex shape, the missing
connecting map is replaced by the monic or epic end of the homology sequence.

If the middle and right comparison maps are quasi-isomorphisms, so is the
left comparison map. If the left and right maps are quasi-isomorphisms,
so is the middle map. Together with the corresponding right-map criterion,
this gives the two-out-of-three property for comparison components.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace HomologicalComplex.HomologySequence.ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T : ShortComplex (HomologicalComplex C c)}

variable (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)

/-- The left homology comparison is monic if the middle comparison is monic in
the given degree and the preceding middle and right maps are respectively epic and monic. -/
theorem mono_homologyMap_first (j : ι)
    (h₂ : Mono (homologyMap φ.τ₂ j))
    (h₂prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₃prev : ∀ i, c.Rel i j → Mono (homologyMap φ.τ₃ i)) :
    Mono (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δ₀.δlast
    · exact (composableArrows₅_exact hT i j hij).δ₀.δlast
    · exact h₂prev i hij
    · exact h₃prev i hij
    · exact h₂
  · letI : Mono S.f := hS.mono_f
    letI : Mono (homologyMap S.f j) :=
      mono_homologyMap_of_mono_of_not_rel S.f j (by simpa using hj)
    letI : Mono (homologyMap φ.τ₂ j) := h₂
    have e := (homologyFunctor C c j).congr_map φ.comm₁₂
    dsimp at e
    simp only [homologyMap_comp] at e
    exact mono_of_mono_fac e.symm

/-- The left homology comparison is epic if the middle comparison is epic,
the right comparison is monic, and all preceding right comparisons are epic. -/
theorem epi_homologyMap_first (j : ι)
    (h₂ : Epi (homologyMap φ.τ₂ j))
    (h₃ : Mono (homologyMap φ.τ₃ j))
    (h₃prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i)) :
    Epi (homologyMap φ.τ₁ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hT i j hij).δ₀.δ₀
    · exact h₃prev i hij
    · exact h₂
    · exact h₃
  · letI : Mono T.f := hT.mono_f
    have hTf : Mono (homologyMap T.f j) :=
      mono_homologyMap_of_mono_of_not_rel T.f j (by simpa using hj)
    exact CategoryTheory.Abelian.epi_of_mono_of_epi_of_mono
      (mapComposableArrows₂ φ j) (composableArrows₂_exact hS j)
      (composableArrows₂_exact hT j) hTf h₂ h₃

/-- The five-lemma criterion for the left homology comparison, including
degrees with no preceding index in the complex shape. -/
theorem isIso_homologyMap_first (j : ι)
    (h₂ : IsIso (homologyMap φ.τ₂ j))
    (h₃ : Mono (homologyMap φ.τ₃ j))
    (h₂prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₂ i))
    (h₃prev : ∀ i, c.Rel i j → IsIso (homologyMap φ.τ₃ i)) :
    IsIso (homologyMap φ.τ₁ j) := by
  letI : IsIso (homologyMap φ.τ₂ j) := h₂
  letI : Mono (homologyMap φ.τ₁ j) := mono_homologyMap_first φ hS hT j
    inferInstance h₂prev (fun i hij => by
      letI : IsIso (homologyMap φ.τ₃ i) := h₃prev i hij
      infer_instance)
  letI : Epi (homologyMap φ.τ₁ j) := epi_homologyMap_first φ hS hT j
    inferInstance h₃ (fun i hij => by
      letI : IsIso (homologyMap φ.τ₃ i) := h₃prev i hij
      infer_instance)
  exact isIso_of_mono_of_epi (homologyMap φ.τ₁ j)

/-- A monic pair of outer homology comparisons and epic preceding right comparisons
give a monic middle comparison. -/
theorem mono_homologyMap_middle (j : ι)
    (h₁ : Mono (homologyMap φ.τ₁ j))
    (h₃ : Mono (homologyMap φ.τ₃ j))
    (h₃prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i)) :
    Mono (homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    apply CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT i j hij))
    · exact (composableArrows₅_exact hS i j hij).δ₀.δ₀
    · exact (composableArrows₅_exact hT i j hij).δ₀.δ₀
    · exact h₃prev i hij
    · exact h₁
    · exact h₃
  · letI : Mono T.f := hT.mono_f
    have hTf : Mono (homologyMap T.f j) :=
      mono_homologyMap_of_mono_of_not_rel T.f j (by simpa using hj)
    exact CategoryTheory.Abelian.mono_of_mono_of_mono_of_mono
      (mapComposableArrows₂ φ j) (composableArrows₂_exact hS j) hTf h₁ h₃

/-- Epic outer homology comparisons and monic following left comparisons
give an epic middle comparison. -/
theorem epi_homologyMap_middle (j : ι)
    (h₁ : Epi (homologyMap φ.τ₁ j))
    (h₃ : Epi (homologyMap φ.τ₃ j))
    (h₁next : ∀ k, c.Rel j k → Mono (homologyMap φ.τ₁ k)) :
    Epi (homologyMap φ.τ₂ j) := by
  by_cases hj : ∃ k, c.Rel j k
  · obtain ⟨k, hjk⟩ := hj
    apply CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT j k hjk))
    · exact (composableArrows₅_exact hS j k hjk).δlast.δlast
    · exact (composableArrows₅_exact hT j k hjk).δlast.δlast
    · exact h₁
    · exact h₃
    · exact h₁next k hjk
  · letI : Epi S.g := hS.epi_g
    have hSg : Epi (homologyMap S.g j) :=
      epi_homologyMap_of_epi_of_not_rel S.g j (by simpa using hj)
    exact CategoryTheory.Abelian.epi_of_epi_of_epi_of_epi
      (mapComposableArrows₂ φ j) (composableArrows₂_exact hT j) hSg h₁ h₃

/-- The five-lemma criterion for the middle homology comparison, using only
the preceding right and following left comparison maps. -/
theorem isIso_homologyMap_middle (j : ι)
    (h₁ : IsIso (homologyMap φ.τ₁ j))
    (h₃ : IsIso (homologyMap φ.τ₃ j))
    (h₃prev : ∀ i, c.Rel i j → Epi (homologyMap φ.τ₃ i))
    (h₁next : ∀ k, c.Rel j k → Mono (homologyMap φ.τ₁ k)) :
    IsIso (homologyMap φ.τ₂ j) := by
  letI : IsIso (homologyMap φ.τ₁ j) := h₁
  letI : IsIso (homologyMap φ.τ₃ j) := h₃
  letI : Mono (homologyMap φ.τ₂ j) :=
    mono_homologyMap_middle φ hS hT j inferInstance inferInstance h₃prev
  letI : Epi (homologyMap φ.τ₂ j) :=
    epi_homologyMap_middle φ hS hT j inferInstance inferInstance h₁next
  exact isIso_of_mono_of_epi (homologyMap φ.τ₂ j)

/-- Quasi-isomorphisms on the middle and right complexes imply a quasi-isomorphism
on the left complex in a morphism between short exact sequences. -/
theorem quasiIso_first (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  letI : QuasiIso φ.τ₂ := h₂
  letI : QuasiIso φ.τ₃ := h₃
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_first φ hS hT j
  all_goals infer_instance

/-- Quasi-isomorphisms on the left and right complexes imply a quasi-isomorphism
on the middle complex in a morphism between short exact sequences. -/
theorem quasiIso_middle (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  letI : QuasiIso φ.τ₁ := h₁
  letI : QuasiIso φ.τ₃ := h₃
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_middle φ hS hT j
  all_goals infer_instance

/-- A quasi-isomorphism on the left complex annihilates every adjacent
preceding-cokernel comparison kernel. -/
theorem isZero_extraKernel_of_quasiIsoAt_first (i j : ι) (hij : c.Rel i j)
    [QuasiIsoAt φ.τ₁ j] : IsZero (extraKernel φ i) := by
  letI : Mono (extraKernelReader φ hS i j hij) := extraKernelReader_mono φ hS i j hij
  have hz : extraKernelReader φ hS i j hij = 0 := by
    apply (cancel_mono (homologyMap φ.τ₁ j)).1
    simpa only [zero_comp] using extraKernelReader_comparison_zero φ hS hT i j hij
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono (extraKernelReader φ hS i j hij)).1
  simpa only [Category.id_comp, zero_comp] using hz

/-- Middle and right quasi-isomorphisms force vanishing of the additional
comparison term in every adjacent pair of degrees. -/
theorem isZero_extraKernel_of_quasiIso_middle_right
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃)
    (i j : ι) (hij : c.Rel i j) : IsZero (extraKernel φ i) := by
  letI : QuasiIso φ.τ₁ := quasiIso_first φ hS hT h₂ h₃
  exact isZero_extraKernel_of_quasiIsoAt_first φ hS hT i j hij

end HomologicalComplex.HomologySequence.ComparisonKernel
