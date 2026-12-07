/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Flat kernels and pure short exact sequences of modules

A short exact sequence with flat middle and quotient objects has a flat
first object. The proof uses the native kernel of the surjection and its
canonical comparison with the first object. If only the quotient is flat,
the same sequence remains short exact after an arbitrary coefficient tensor.
The scalar and the two module-carrier universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R] {S : ShortComplex (ModuleCat.{v} R)}

/-- A flat middle object and flat quotient make the actual first object flat. -/
theorem moduleCat_flat_first (h : S.ShortExact)
    [Module.Flat R S.X₂] [Module.Flat R S.X₃] : Module.Flat R S.X₁ := by
  letI : Module.Flat R (LinearMap.ker S.g.hom) :=
    Module.Flat.kernel_of_surjective S.g.hom h.moduleCat_surjective_g
  let e : S.X₁ ≃ₗ[R] LinearMap.ker S.g.hom :=
    (LinearEquiv.ofInjective S.f.hom h.moduleCat_injective_f).trans
      (LinearEquiv.ofEq _ _ h.exact.moduleCat_range_eq_ker)
  exact Module.Flat.of_linearEquiv e.symm

/-- A flat quotient makes the source short exact sequence pure for every coefficient. -/
theorem moduleCat_map_tensor (h : S.ShortExact) [Module.Flat R S.X₃]
    (M : ModuleCat.{w} R) :
    (S.map ((ModuleCat.tensorBifunctorAt R).obj M)).ShortExact := by
  let F := (ModuleCat.tensorBifunctorAt R).obj M
  apply ModuleCat.shortComplex_shortExact (S.map F)
  · change Function.Exact (S.f.hom.lTensor M) (S.g.hom.lTensor M)
    exact lTensor_exact M
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h.exact)
      h.moduleCat_surjective_g
  · change Function.Injective (S.f.hom.lTensor M)
    exact LinearMap.lTensor_injective_of_exact_of_flat S.g.hom
      h.moduleCat_surjective_g S.f.hom h.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h.exact) M
  · change Function.Surjective (S.g.hom.lTensor M)
    exact LinearMap.lTensor_surjective M h.moduleCat_surjective_g

end CategoryTheory.ShortComplex.ShortExact
