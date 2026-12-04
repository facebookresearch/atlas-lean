/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Projective
import MathlibExt.Algebra.Category.ModuleCat.ProjectiveDimensionFunctor

/-!
# Projective dimension under flat base change

The statement and tensor-exactness argument are promoted from `FullProof.pd_baseChange` in
the repository's `FormalizedPapers.TheoreticalComputerScience.Haah2013.FractalGenerators.Basic`
formalization of Haah, *Commuting Pauli Hamiltonians as maps between free modules*
(arXiv:1204.1063v4).
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u v w

namespace ModuleCat

/-- Flat base change preserves an upper bound on the projective dimension of a module.
This applies `ModuleCat.hasProjectiveDimensionLE_map` to scalar extension by `S ⊗[R] -`.
The `Small` hypothesis gives projective covers and identifies categorical projectivity
with module projectivity in the source category. -/
theorem hasProjectiveDimensionLE_tensorProduct_of_flat {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [Small.{w} R]
    (M : ModuleCat.{w} R) (n : ℕ) (h : HasProjectiveDimensionLE M n) :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) n := by
  let F : ModuleCat.{w} R ⥤ ModuleCat.{max v w} S :=
    { obj N := ModuleCat.of S (S ⊗[R] N)
      map f := ModuleCat.ofHom (AlgebraTensorModule.lTensor S S f.hom)
      map_id _ := ModuleCat.hom_ext AlgebraTensorModule.lTensor_id
      map_comp f g := ModuleCat.hom_ext (AlgebraTensorModule.lTensor_comp (A := S) (M := S) g.hom f.hom) }
  haveI : F.Additive :=
    { map_add := fun {_ _} f g ↦ ModuleCat.hom_ext (map_add (AlgebraTensorModule.lTensor S S) f.hom g.hom) }
  haveI : F.PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro C hC
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hC ⊢
    exact Module.Flat.lTensor_exact S hC
  haveI : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  haveI : PreservesFiniteColimits F := F.preservesFiniteColimits_of_preservesHomology
  haveI : F.PreservesProjectiveObjects := by
    refine ⟨?_⟩
    intro P _
    change Projective (ModuleCat.of S (S ⊗[R] P))
    infer_instance
  exact ModuleCat.hasProjectiveDimensionLE_map F M n h

end ModuleCat
