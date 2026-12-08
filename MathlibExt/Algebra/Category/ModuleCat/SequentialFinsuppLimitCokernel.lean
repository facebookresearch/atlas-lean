/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppDiagonalLimit
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The actual uniform-support coefficient-limit obstruction quotient

The earned native image criterion makes uniform finite support a
submodule of the actual coefficient-system limit. Its equality with the
original comparison range gives the canonical native cokernel as the
quotient by uniform support. The original chosen cokernel projection is
the corresponding original quotient map.

Native limit and cokernel maps make this obstruction natural in system
maps. On the literal finite-prefix tower the actual diagonal gives a
nonzero cokernel class, earned from its failure of uniform finite support.
No obstruction quotient or nonzero class is a hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialFinsuppLimitCokernel

universe u

variable {R : Type u} [CommRing R] (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)

open SequentialFinsuppLimitComparison

/-- The carrier is the literal common-support condition. Closure is
earned from the established image dictionary and the native range module. -/
def uniformSubmodule : Submodule R (limit (mapped A)) where
  carrier := UniformSupport A
  zero_mem' := (mem_range_iff_uniformSupport A 0).mp (Submodule.zero_mem _)
  add_mem' hy hz := (mem_range_iff_uniformSupport A _).mp
    ((LinearMap.range (comparison A).hom).add_mem
      ((mem_range_iff_uniformSupport A _).mpr hy) ((mem_range_iff_uniformSupport A _).mpr hz))
  smul_mem' r _ hy := (mem_range_iff_uniformSupport A _).mp
    ((LinearMap.range (comparison A).hom).smul_mem r ((mem_range_iff_uniformSupport A _).mpr hy))

theorem range_eq_uniformSubmodule : LinearMap.range (comparison A).hom = uniformSubmodule A := by
  ext y
  exact mem_range_iff_uniformSupport A y

/-- This is the native cokernel quotient isomorphism through the
earned equality of the actual range with uniform support. -/
def cokernelIso : cokernel (comparison A) ≅
    ModuleCat.of R (limit (mapped A) ⧸ uniformSubmodule A) :=
  ModuleCat.cokernelIsoRangeQuotient (comparison A) ≪≫
    (Submodule.quotEquivOfEq _ _ (range_eq_uniformSubmodule A)).toModuleIso

@[reassoc]
theorem cokernel_projection : cokernel.π (comparison A) ≫ (cokernelIso A).hom =
    ModuleCat.ofHom (uniformSubmodule A).mkQ := by
  simp only [cokernelIso, Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  ext y
  exact Submodule.quotEquivOfEq_mk _ _ (range_eq_uniformSubmodule A) y

@[reassoc]
theorem comparison_naturality {B : ℕᵒᵖ ⥤ ModuleCat.{u} R} (f : A ⟶ B) :
    (SequentialFinsuppCoefficient.functor R).map (limMap f) ≫ comparison B =
      comparison A ≫ limMap (Functor.whiskerRight f (SequentialFinsuppCoefficient.functor R)) := by
  apply limit.hom_ext
  intro n
  simp only [comparison, Category.assoc]
  rw [limit.post_π, limMap_π, ← Functor.map_comp, limMap_π, Functor.map_comp,
    ← Category.assoc, limit.post_π]
  rfl

/-- Native cokernel functoriality uses the actual comparison square,
without selecting a map on the quotient after the fact. -/
def obstructionMap {B : ℕᵒᵖ ⥤ ModuleCat.{u} R} (f : A ⟶ B) :
    cokernel (comparison A) ⟶ cokernel (comparison B) :=
  cokernel.map (comparison A) (comparison B)
    ((SequentialFinsuppCoefficient.functor R).map (limMap f))
    (limMap (Functor.whiskerRight f (SequentialFinsuppCoefficient.functor R)))
    (comparison_naturality A f).symm

@[reassoc]
theorem obstructionMap_projection {B : ℕᵒᵖ ⥤ ModuleCat.{u} R} (f : A ⟶ B) :
    cokernel.π (comparison A) ≫ obstructionMap A f =
      limMap (Functor.whiskerRight f (SequentialFinsuppCoefficient.functor R)) ≫
        cokernel.π (comparison B) := by
  simp only [obstructionMap, cokernel.map, cokernel.π_desc]

section Diagonal

variable (M : ModuleCat.{u} R)

def diagonalClass (x : M) : cokernel (comparison (SequentialPrefixModules.tower M)) :=
  (cokernel.π (comparison (SequentialPrefixModules.tower M))).hom
    (SequentialFinsuppDiagonalLimit.diagonal M x)

/-- This class is nonzero in the actual chosen native cokernel, by its
canonical quotient projection and the earned original image criterion. -/
theorem diagonalClass_ne_zero (x : M) (hx : x ≠ 0) : diagonalClass M x ≠ 0 := by
  intro h
  have hq := congrArg (fun z =>
    (ModuleCat.cokernelIsoRangeQuotient (comparison (SequentialPrefixModules.tower M))).hom.hom z) h
  change (cokernel.π (comparison (SequentialPrefixModules.tower M)) ≫
    (ModuleCat.cokernelIsoRangeQuotient (comparison (SequentialPrefixModules.tower M))).hom).hom
      (SequentialFinsuppDiagonalLimit.diagonal M x) = 0 at hq
  rw [ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom] at hq
  exact SequentialFinsuppDiagonalLimit.diagonal_not_mem_range M x hx
    (Submodule.Quotient.mk_eq_zero.mp hq)

end Diagonal

end ModuleCat.SequentialFinsuppLimitCokernel
