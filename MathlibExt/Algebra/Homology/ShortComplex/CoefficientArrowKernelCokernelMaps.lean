/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Actual kernel and cokernel maps of coefficient naturality squares

Let C be a category with zero morphisms, D an abelian category and
F,G:C⥤D arbitrary functors, with independent universes. For τ:F⟶G and
S:ShortComplex C, the native kernel.map on S.g is epic when τ.app S.X₂
is epic and τ.app S.X₃ is monic. The native cokernel.map on S.f is monic
when τ.app S.X₁ is epic and τ.app S.X₂ is monic.

The maps are actual components of the native kernelSequence and
cokernelSequence morphisms. These facts do not require S.Exact, a zero
source differential, or preservation of zero morphisms by F and G.
No generic kernel or snake factory is introduced.

Source: native ShortComplex four lemmas and kernel/cokernel sequence characteristics.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **An epic middle and monic right component make the actual coefficient kernel map epic.**

For C,D,F,G,τ and arbitrary S as above, with Epi(τ.app S.X₂) and
Mono(τ.app S.X₃), the native map kτ on S.g satisfies
\[
 \operatorname{Epi}(k_\tau).
\]
The original coefficient naturality square supplies both native sequence components.

Source: native epi_of_mono_of_epi_of_mono and kernelSequence_exact. -/
lemma coefficientKernelMap_epi_of_middle_epi_right_mono
    (S : ShortComplex C) {F G : C ⥤ D} (τ : F ⟶ G)
    [Epi (τ.app S.X₂)] [Mono (τ.app S.X₃)] :
    Epi (kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)) := by
  let k := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  let φ : kernelSequence (F.map S.g) ⟶ kernelSequence (G.map S.g) :=
    { τ₁ := k
      τ₂ := τ.app S.X₂
      τ₃ := τ.app S.X₃
      comm₁₂ := kernel.lift_ι _ _ _
      comm₂₃ := (τ.naturality S.g).symm }
  exact φ.epi_of_mono_of_epi_of_mono (kernelSequence_exact _)
    inferInstance inferInstance inferInstance

/-- **An epic left and monic middle component make the actual coefficient cokernel map monic.**

For the same category data, with Epi(τ.app S.X₁) and Mono(τ.app S.X₂),
the native map qτ on S.f satisfies
\[
 \operatorname{Mono}(q_\tau).
\]
Only the actual source-arrow square enters the native four lemma.

Source: native mono_of_epi_of_epi_of_mono and cokernelSequence_exact. -/
lemma coefficientCokernelMap_mono_of_left_epi_middle_mono
    (S : ShortComplex C) {F G : C ⥤ D} (τ : F ⟶ G)
    [Epi (τ.app S.X₁)] [Mono (τ.app S.X₂)] :
    Mono (cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)) := by
  let q := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  let φ : cokernelSequence (F.map S.f) ⟶ cokernelSequence (G.map S.f) :=
    { τ₁ := τ.app S.X₁
      τ₂ := τ.app S.X₂
      τ₃ := q
      comm₁₂ := (τ.naturality S.f).symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  exact φ.mono_of_epi_of_epi_of_mono (cokernelSequence_exact _)
    inferInstance inferInstance inferInstance

end CategoryTheory.ShortComplex
