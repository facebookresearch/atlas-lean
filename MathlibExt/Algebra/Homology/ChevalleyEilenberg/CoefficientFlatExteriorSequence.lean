/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientShortComplex
public import MathlibExt.Algebra.Category.ModuleCat.FlatTensorFunctor
public import MathlibExt.LinearAlgebra.ExteriorPower.Projective
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Exact CE coefficient sequences from flat exterior terms

Flatness of the actual exterior powers preserves injective coefficient
maps through the canonical tensor functor. Native tensor right exactness
supplies exactness and surjectivity. Consequently a short exact sequence
of Lie coefficients induces a native short exact sequence of the actual
CE coefficient complexes. Projectivity of the Lie algebra suffices to
earn every required exterior-term flatness hypothesis. No flatness of
the three coefficient modules or their homology is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientSequence

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {M N Q : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]
variable (f : M →ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ Q) (hfg : g.comp f = 0)
variable (hS : (sourceShortComplex R L f g hfg).ShortExact)
local notation "MC" => ModuleCat.{max u v w} R

/-- One actual flat exterior term preserves the coefficient short exact sequence in that degree. -/
theorem degreewise_shortExact_of_flat (n : ℕ) [Module.Flat R (⋀[R]^n L)] :
    ((chainShortComplex R L f g hfg).map
      (HomologicalComplex.eval MC (.down ℕ) n)).ShortExact := by
  rw [evaluated_eq_tensor]
  letI : PreservesFiniteLimits (exteriorTensor R L n) :=
    ModuleCat.coefficientTensor_preservesFiniteLimits (ModuleCat.of R (⋀[R]^n L))
  letI : Mono (sourceShortComplex R L f g hfg).f := hS.mono_f
  apply ModuleCat.shortComplex_shortExact
  · change Function.Exact (f.toLinearMap.lTensor (⋀[R]^n L))
      (g.toLinearMap.lTensor (⋀[R]^n L))
    exact lTensor_exact (⋀[R]^n L)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)
      hS.moduleCat_surjective_g
  · exact (ModuleCat.mono_iff_injective _).mp inferInstance
  · change Function.Surjective (g.toLinearMap.lTensor (⋀[R]^n L))
    exact LinearMap.lTensor_surjective (⋀[R]^n L) hS.moduleCat_surjective_g

/-- Actual flat exterior terms earn a native short exact sequence of CE coefficient complexes. -/
theorem chainShortExact
    (hE : ∀ n, Module.Flat R (⋀[R]^n L)) :
    (chainShortComplex R L f g hfg).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  letI : Module.Flat R (⋀[R]^n L) := hE n
  exact degreewise_shortExact_of_flat R L f g hfg hS n

/-- Projectivity of the Lie algebra earns every exterior-term flatness hypothesis. -/
theorem exterior_terms_flat_of_projective [Module.Projective R L] (n : ℕ) :
    Module.Flat R (⋀[R]^n L) := inferInstance

/-- A projective Lie algebra suffices for the native coefficient short exact complex sequence. -/
theorem chainShortExact_of_projective [Module.Projective R L] :
    (chainShortComplex R L f g hfg).ShortExact :=
  chainShortExact R L f g hfg hS (exterior_terms_flat_of_projective R L)

end ChevalleyEilenberg.CoefficientSequence
