/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.KernelComparisonMonoObstruction

/-!
# Native original epimorphisms detect cokernel comparison failure

For an original epimorphism f and zero-preserving coefficient F, native image
cokernel projection followed by κ:coker(Ff)→F(coker f) is F(π_f)=0.
If κ is mono, the image projection is zero, so an abelian target makes
F(f) epi. Therefore actual failure to preserve an original epi obstructs even
monicity of the native cokernel comparison, retaining its opposite direction
without a target-model, exactness or expected comparison outcome premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y : C} (f : X ⟶ Y) [Epi f] [HasCokernel f]

/-- **An original epi makes the native coefficient cokernel comparison vanish after projection.**
For f epi, original cokernel.π f=0. Native comparison characteristic gives
π_F;κ=F(π_f)=0, retaining actual original image cokernel and coefficient
objects. No arbitrary cokernel preservation or expected quotient-model outcome is assumed.

Source: derived here.
-/
theorem cokernel_π_comp_comparison_of_epi_zero :
    cokernel.π (F.map f) ≫ cokernelComparison f F = 0 := by
  rw [π_comp_cokernelComparison, cokernel.π_of_epi, F.map_zero]

/-- **A monomorphic native cokernel comparison forces preservation of the original epimorphism.**
For original f epi and Mono κ, cancel κ from its actual zero projection
characteristic. The native image cokernel projection becomes zero, so the
abelian target makes F(f) epi. This assumes no coefficient right-exactness
or expected comparison isomorphism and uses the original κ direction.

Source: derived here.
-/
theorem epi_map_of_mono_cokernelComparison [Mono (cokernelComparison f F)] : Epi (F.map f) :=
  Abelian.epi_of_cokernel_π_eq_zero
    ((comp_eq_zero_iff_of_mono (cokernelComparison f F)).mp
      (cokernel_π_comp_comparison_of_epi_zero F f))

/-- **Actual failure to preserve an original epimorphism obstructs native cokernel comparison mono.**
For original f epi and F(f) non-epi, κ cannot be mono because its native
projection characteristic would force image epimorphicity. This is an actual
coefficient obstruction on original cokernel maps, not an assumed target-model
failure or desired quotient comparison outcome.

Source: derived here.
-/
theorem not_mono_cokernelComparison_of_not_epi_map (hF : ¬ Epi (F.map f)) :
    ¬ Mono (cokernelComparison f F) := by
  intro hκ
  letI := hκ
  exact hF (epi_map_of_mono_cokernelComparison F f)

/-- **Actual original-epi failure obstructs native cokernel comparison invertibility.**
For original f epi and F(f) non-epi, an actual IsIso κ would make κ
mono and force epi preservation. The native comparison is therefore not
invertible without expected model or comparison-failure conclusions as hypotheses.

Source: derived here.
-/
theorem not_isIso_cokernelComparison_of_not_epi_map (hF : ¬ Epi (F.map f)) :
    ¬ IsIso (cokernelComparison f F) := by
  intro hκ
  letI := hκ
  exact not_mono_cokernelComparison_of_not_epi_map F f hF inferInstance

end CategoryTheory.Limits
