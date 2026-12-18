/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientComparisonDefects
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Actual coefficient composition of native kernel and cokernel comparisons

Let C,D,E be abelian with independent object and morphism universes,
F : C ⥤ D and G : D ⥤ E preserve zero morphisms, and S : ShortComplex C.
The original kernel comparison for F⋙G is G applied to the F comparison
followed by the G comparison of F.map S.g. The cokernel comparison has the
dual order: first the G comparison of F.map S.f, then G of the F comparison.

Both equations follow from native inclusion/projection characteristics.
There is no preserved diagram or expected comparison-isomorphism premise.
These actual composable morphisms will be the input of the native six-term
kernelCokernelCompSequence, including its negative connecting-map convention.

Source: native kernelComparison_comp_ι and π_comp_cokernelComparison.
-/

public section

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **The direct two-coefficient kernel comparison is the actual ordered composite.**

For C,D,E,F,G and original S as above,
\[
 \kappa_{F\star G,S.g}=G(\kappa_{F,S.g})\,\kappa_{G,F(S.g)}.
\]
The target is the native kernel of G.map(F.map S.g).

Source: native kernel inclusion characteristics and G.map_comp. -/
lemma kernelComparison_two_coefficients
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    kernelComparison S.g (F ⋙ G) =
      G.map (kernelComparison S.g F) ≫ kernelComparison (F.map S.g) G := by
  apply (cancel_mono (kernel.ι (G.map (F.map S.g)))).1
  calc
    _ = G.map (F.map (kernel.ι S.g)) := kernelComparison_comp_ι S.g (F ⋙ G)
    _ = G.map (kernelComparison S.g F ≫ kernel.ι (F.map S.g)) := by
      rw [kernelComparison_comp_ι]
    _ = _ := by rw [G.map_comp, Category.assoc, kernelComparison_comp_ι]

/-- **The direct two-coefficient cokernel comparison is the actual dual ordered composite.**

For the same abelian categories and zero-preserving F,G,
\[
 q_{F\star G,S.f}=q_{G,F(S.f)}\,G(q_{F,S.f}).
\]
The source is the native cokernel of G.map(F.map S.f).

Source: native cokernel projection characteristics and G.map_comp. -/
lemma cokernelComparison_two_coefficients
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] :
    cokernelComparison S.f (F ⋙ G) =
      cokernelComparison (F.map S.f) G ≫ G.map (cokernelComparison S.f F) := by
  apply (cancel_epi (cokernel.π (G.map (F.map S.f)))).1
  calc
    _ = G.map (F.map (cokernel.π S.f)) := π_comp_cokernelComparison S.f (F ⋙ G)
    _ = G.map (cokernel.π (F.map S.f) ≫ cokernelComparison S.f F) := by
      rw [π_comp_cokernelComparison]
    _ = _ := by rw [G.map_comp, ← Category.assoc, π_comp_cokernelComparison]

/-- **Three actual coefficient comparisons associate in their original kernel order.**

For abelian C,D,E and a further abelian A with independent universes, zero-preserving
F : C ⥤ D,G : D ⥤ E,H : E ⥤ A give
\[
 \kappa_{F\star G\star H}=H(G\kappa_F)\,H\kappa_G\,\kappa_H.
\]
Every comparison is of the actual original S.g or its coefficient image.

Source: actual two-coefficient kernel comparison and native functor composition. -/
lemma kernelComparison_three_coefficients
    {A : Type*} [Category* A] [Abelian A]
    (S : ShortComplex C) (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ A)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] :
    kernelComparison S.g ((F ⋙ G) ⋙ H) =
      H.map (G.map (kernelComparison S.g F)) ≫
        H.map (kernelComparison (F.map S.g) G) ≫
        kernelComparison (G.map (F.map S.g)) H := by
  rw [kernelComparison_two_coefficients S (F ⋙ G) H,
    kernelComparison_two_coefficients S F G, H.map_comp, Category.assoc]

end CategoryTheory.ShortComplex

