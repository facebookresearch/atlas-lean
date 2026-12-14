/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.HomologyKernelOfSection
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Exact-functor naturality of the original split kernel homology comparison

An exact additive coefficient functor preserves the original complex
kernel and has the existing canonical homology comparison. For a map with
an actual section, these comparisons commute with the section-earned
kernel homology comparison. Both routes retain the original inclusion.

The proof uses the native kernel comparisons and the existing Main
homology natural isomorphism. No comparison isomorphism is an input.
Category and morphism universes, complex shapes and degrees are arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {I : Type uI} {c : ComplexShape I} {K L : HomologicalComplex C c} (i : I)

local notation "T" => Φ.mapHomologicalComplex c
local notation "η" => mapHomologyFunctorIso (c := c) i Φ

local instance exactCoefficientPreservesHomology : Φ.PreservesHomology :=
  (Functor.exact_tfae Φ).out 4 3 |>.mp ⟨inferInstance, inferInstance⟩

local instance exactCoefficientComplexPreservesKernel (ε : K ⟶ L) :
    PreservesLimit (parallelPair ε 0) T := by
  letI : PreservesLimitsOfShape WalkingParallelPair T :=
    HomologicalComplex.preservesLimitsOfShape_of_eval T (fun j => by
      change PreservesLimitsOfShape WalkingParallelPair (eval C c j ⋙ Φ)
      infer_instance)
  infer_instance

/-- The two actual coefficient-functor routes through kernel homology
agree, using the original kernel and homology comparison maps. -/
theorem mapHomologyKernelIsoOfSection_naturality
    (ε : K ⟶ L) (σ : L ⟶ K) (hσ : σ ≫ ε = 𝟙 L) :
    η.hom.app (kernel ε) ≫ Φ.map (homologyKernelIsoOfSection ε σ hσ i).hom ≫
        kernelComparison (homologyMap ε i) Φ =
      homologyMap (PreservesKernel.iso T ε).hom i ≫
        (homologyKernelIsoOfSection (T.map ε) (T.map σ)
          (by rw [← T.map_comp, hσ, T.map_id]) i).hom ≫
          kernel.map (homologyMap (T.map ε) i) (Φ.map (homologyMap ε i))
            (η.hom.app K) (η.hom.app L) (η.hom.naturality ε) := by
  apply (cancel_mono (kernel.ι (Φ.map (homologyMap ε i)))).1
  calc
    (η.hom.app (kernel ε) ≫ Φ.map (homologyKernelIsoOfSection ε σ hσ i).hom ≫
        kernelComparison (homologyMap ε i) Φ) ≫
          kernel.ι (Φ.map (homologyMap ε i)) =
        η.hom.app (kernel ε) ≫ Φ.map (homologyMap (kernel.ι ε) i) := by
      simp only [Category.assoc, kernelComparison_comp_ι, ← Φ.map_comp,
        homologyKernelIsoOfSection_hom_ι]
    _ = homologyMap (T.map (kernel.ι ε)) i ≫ η.hom.app K :=
      (η.hom.naturality (kernel.ι ε)).symm
    _ = (homologyMap (PreservesKernel.iso T ε).hom i ≫
        (homologyKernelIsoOfSection (T.map ε) (T.map σ)
          (by rw [← T.map_comp, hσ, T.map_id]) i).hom ≫
          kernel.map (homologyMap (T.map ε) i) (Φ.map (homologyMap ε i))
            (η.hom.app K) (η.hom.app L) (η.hom.naturality ε)) ≫
          kernel.ι (Φ.map (homologyMap ε i)) := by
      symm
      calc
        (homologyMap (PreservesKernel.iso T ε).hom i ≫
            (homologyKernelIsoOfSection (T.map ε) (T.map σ)
              (by rw [← T.map_comp, hσ, T.map_id]) i).hom ≫
              kernel.map (homologyMap (T.map ε) i) (Φ.map (homologyMap ε i))
                (η.hom.app K) (η.hom.app L) (η.hom.naturality ε)) ≫
              kernel.ι (Φ.map (homologyMap ε i)) =
            homologyMap (PreservesKernel.iso T ε).hom i ≫
              homologyMap (kernel.ι (T.map ε)) i ≫ η.hom.app K := by
          simp only [Category.assoc, kernel.map, kernel.lift_ι,
            homologyKernelIsoOfSection_hom_ι_assoc]
        _ = homologyMap ((PreservesKernel.iso T ε).hom ≫ kernel.ι (T.map ε)) i ≫
              η.hom.app K := by
          simp only [homologyMap_comp, Category.assoc]
        _ = homologyMap (T.map (kernel.ι ε)) i ≫ η.hom.app K := by
          rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]

end HomologicalComplex
