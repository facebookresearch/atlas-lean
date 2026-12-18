/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# One-component tests for native coefficient-arrow kernel and cokernel maps

Let C,D be categories with zero morphisms and independent universes,
F,G:C⥤D arbitrary functors and τ:F⟶G. For S:ShortComplex C, a monic
middle component makes the native kernel.map on S.g monic whenever its
two kernels exist. An epic middle component makes the native cokernel.map
on S.f epic whenever its two cokernels exist.

These facts need neither abelian categories, coefficient zero preservation,
source exactness nor the other coefficient components. They are the
actual native inclusion/projection factorization tests used by the later
relative coefficient exact rows.

Source: kernel.lift_ι, cokernel.π_desc and native one-sided composition factors.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

/-- **A monic middle component makes the actual coefficient kernel map monic.**

For C,D,S,F,G,τ with kernels of F(S.g) and G(S.g), and Mono(τ.app S.X₂),
\[
 \operatorname{Mono}(k_\tau).
\]
Here kτ is the native kernel.map of the original naturality square on S.g.

Source: kernel.lift_ι and mono_of_mono_fac. -/
lemma coefficientKernelMap_mono_of_middle_component
    (S : ShortComplex C) {F G : C ⥤ D} (τ : F ⟶ G)
    [HasKernel (F.map S.g)] [HasKernel (G.map S.g)] [Mono (τ.app S.X₂)] :
    Mono (kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)) := by
  let k := kernel.map (F.map S.g) (G.map S.g)
    (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
  exact mono_of_mono_fac (show k ≫ kernel.ι (G.map S.g) =
    kernel.ι (F.map S.g) ≫ τ.app S.X₂ from kernel.lift_ι _ _ _)

/-- **An epic middle component makes the actual coefficient cokernel map epic.**

For the same category data with cokernels of F(S.f) and G(S.f), and Epi(τ.app S.X₂),
\[
 \operatorname{Epi}(q_\tau).
\]
Here qτ is the native cokernel.map of the original naturality square on S.f.

Source: cokernel.π_desc and epi_of_epi_fac. -/
lemma coefficientCokernelMap_epi_of_middle_component
    (S : ShortComplex C) {F G : C ⥤ D} (τ : F ⟶ G)
    [HasCokernel (F.map S.f)] [HasCokernel (G.map S.f)] [Epi (τ.app S.X₂)] :
    Epi (cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)) := by
  let q := cokernel.map (F.map S.f) (G.map S.f)
    (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
  exact epi_of_epi_fac (show cokernel.π (F.map S.f) ≫ q =
    τ.app S.X₂ ≫ cokernel.π (G.map S.f) from cokernel.π_desc _ _ _)

end CategoryTheory.ShortComplex
