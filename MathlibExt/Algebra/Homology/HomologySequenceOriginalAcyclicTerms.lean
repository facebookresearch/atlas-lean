/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologySequenceOriginalIsoReaders

/-!
# Exact terms and original quasi-isomorphisms in short exact sequences

The native long exact sequence connects actual acyclicity of a missing term to
quasi-isomorphisms of the original inclusion or projection. The converse uses
the same original homology maps. These criteria and the first-middle four lemmas
apply to ordinary complexes of every shape, without derived-functor existence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex.ShortExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I}
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)

/-- **An acyclic first term makes the original projection a quasi-isomorphism.**

For \(0\to K_1\to K_2\xrightarrow gK_3\to0\), acyclicity of \(K_1\)
forces the actual projection \(g\) to induce isomorphisms on all homology.

Source: derived here.
-/
theorem quasiIso_g_of_acyclic_first (h₁ : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    have hH₁i : IsZero (S.X₁.homology i) := (exactAt_iff_isZero_homology _ _).1 (h₁ i)
    have hH₁j : IsZero (S.X₁.homology j) := (exactAt_iff_isZero_homology _ _).1 (h₁ j)
    have hf : homologyMap S.f i = 0 := hH₁i.eq_of_src _ _
    have hδ : hS.δ i j hij = 0 := hH₁j.eq_of_tgt _ _
    have hm : Mono (homologyMap S.g i) :=
      (hS.homology_exact₂ i).mono_g hf
    have he : Epi (homologyMap S.g i) :=
      (hS.homology_exact₃ i j hij).epi_f hδ
    letI := hm
    letI := he
    exact isIso_of_mono_of_epi _
  · have hH₁ : IsZero (S.X₁.homology i) := (exactAt_iff_isZero_homology _ _).1 (h₁ i)
    have hm : Mono (homologyMap S.g i) :=
      (hS.homology_exact₂ i).mono_g (hH₁.eq_of_src _ _)
    have := hS.epi_g
    have he := epi_homologyMap_of_epi_of_not_rel S.g i (by simpa using hi)
    letI := hm
    letI := he
    exact isIso_of_mono_of_epi _

/-- **Original projection quasi-isomorphism detects the first acyclic term.**

For the actual short exact sequence,
\(\operatorname{QI}(g)\iff K_1\text{ is acyclic}\).

Source: derived here.
-/
theorem quasiIso_g_iff_acyclic_first : QuasiIso S.g ↔ S.X₁.Acyclic :=
  ⟨fun hg => hS.acyclic_X₁ hg, fun h₁ => quasiIso_g_of_acyclic_first hS h₁⟩

/-- **An acyclic last term makes the original inclusion a quasi-isomorphism.**

For \(0\to K_1\xrightarrow fK_2\to K_3\to0\), acyclicity of \(K_3\)
forces the actual inclusion \(f\) to induce isomorphisms on all homology.

Source: derived here.
-/
theorem quasiIso_f_of_acyclic_last (h₃ : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hj : ∃ i, c.Rel i j
  · obtain ⟨i, hij⟩ := hj
    have hH₃i : IsZero (S.X₃.homology i) := (exactAt_iff_isZero_homology _ _).1 (h₃ i)
    have hH₃j : IsZero (S.X₃.homology j) := (exactAt_iff_isZero_homology _ _).1 (h₃ j)
    have hδ : hS.δ i j hij = 0 := hH₃i.eq_of_src _ _
    have hg : homologyMap S.g j = 0 := hH₃j.eq_of_tgt _ _
    have hm : Mono (homologyMap S.f j) :=
      (hS.homology_exact₁ i j hij).mono_g hδ
    have he : Epi (homologyMap S.f j) :=
      (hS.homology_exact₂ j).epi_f hg
    letI := hm
    letI := he
    exact isIso_of_mono_of_epi _
  · have hH₃ : IsZero (S.X₃.homology j) := (exactAt_iff_isZero_homology _ _).1 (h₃ j)
    have he : Epi (homologyMap S.f j) :=
      (hS.homology_exact₂ j).epi_f (hH₃.eq_of_tgt _ _)
    have := hS.mono_f
    have hm := mono_homologyMap_of_mono_of_not_rel S.f j (by simpa using hj)
    letI := hm
    letI := he
    exact isIso_of_mono_of_epi _

/-- **Original inclusion quasi-isomorphism detects the last acyclic term.**

For the actual short exact sequence,
\(\operatorname{QI}(f)\iff K_3\text{ is acyclic}\).

Source: derived here.
-/
theorem quasiIso_f_iff_acyclic_last : QuasiIso S.f ↔ S.X₃.Acyclic :=
  ⟨fun hf => hS.acyclic_X₃ hf, fun h₃ => quasiIso_f_of_acyclic_last hS h₃⟩

end CategoryTheory.ShortComplex.ShortExact
