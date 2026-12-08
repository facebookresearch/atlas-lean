/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Native short complexes of CE coefficient complexes

Two actual Lie-module coefficient maps with zero composite induce a
native short complex of the existing CE coefficient complexes. In
degree `n`, its evaluation is the native coefficient short complex
tensored on the left by `Λ^n L`. The scalar, Lie-carrier and coefficient
universes are independent; the three coefficients occupy one native
module-category universe.
-/

@[expose] public section
noncomputable section

open CategoryTheory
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
local notation "MC" => ModuleCat.{max u v w} R

/-- The actual short complex of coefficient modules and their native linear maps. -/
def sourceShortComplex : ShortComplex (ModuleCat.{w} R) :=
  ShortComplex.mk (ModuleCat.ofHom f.toLinearMap) (ModuleCat.ofHom g.toLinearMap) (by
    ext m
    exact congrArg (fun h => h m) hfg)

/-- Actual zero composites of coefficient maps induce zero composites of CE chain maps. -/
theorem coefficientComplexMap_comp_zero :
    coefficientComplexMap R L M f ≫ coefficientComplexMap R L N g = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a m
  change (coefficientComplexMap R L N g).f n
    ((coefficientComplexMap R L M f).f n (a ⊗ₜ[R] m)) = 0
  rw [coefficientComplexMap_f_tmul, coefficientComplexMap_f_tmul,
    show g (f m) = 0 from congrArg (fun h => h m) hfg, TensorProduct.tmul_zero]

/-- The native short complex of the actual CE coefficient chain complexes. -/
def chainShortComplex : ShortComplex (ChainComplex MC ℕ) :=
  ShortComplex.mk (coefficientComplexMap R L M f) (coefficientComplexMap R L N g)
    (coefficientComplexMap_comp_zero R L f g hfg)

/-- The native left tensor functor by the actual exterior degree. -/
abbrev exteriorTensor (n : ℕ) : ModuleCat.{w} R ⥤ MC :=
  (ModuleCat.tensorBifunctorAt.{u, max u v, w} R).obj (ModuleCat.of R (⋀[R]^n L))

/-- Evaluation of the CE coefficient short complex is its actual exterior-first tensor. -/
theorem evaluated_eq_tensor (n : ℕ) :
    (chainShortComplex R L f g hfg).map (HomologicalComplex.eval MC (.down ℕ) n) =
      (sourceShortComplex R L f g hfg).map (exteriorTensor R L n) := rfl

/-- Actual injective, exact and surjective coefficient maps earn the native coefficient short exact sequence. -/
theorem sourceShortExact (hf : Function.Injective f) (he : Function.Exact f g)
    (hg : Function.Surjective g) : (sourceShortComplex R L f g hfg).ShortExact :=
  ModuleCat.shortComplex_shortExact _ he hf hg

end ChevalleyEilenberg.CoefficientSequence
