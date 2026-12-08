/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppLimitCokernel

/-!
# A natural copy of the coefficient module in the limit obstruction

The original diagonal is linear in its coefficient element. Prefix
coordinate maps commute with every actual restriction, and native limit
maps retain the original diagonal after any coefficient module map.

The actual diagonal cokernel map is monomorphic: a nonzero coefficient
has the previously earned nonzero native cokernel class. Native cokernel
functoriality makes this monomorphism natural in the coefficient module.
Thus the obstruction contains a genuine natural copy of the coefficient
module, not merely a supplied isolated nonzero class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace ModuleCat.SequentialFinsuppDiagonalNaturality

universe u

variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}

def prefixMap (f : M ⟶ N) : SequentialPrefixModules.tower M ⟶ SequentialPrefixModules.tower N where
  app n := ModuleCat.ofHom
    { toFun := fun x i => f.hom (x i)
      map_add' x y := by funext i; exact f.hom.map_add _ _
      map_smul' r x := by funext i; exact f.hom.map_smul _ _ }
  naturality n m g := by ext x i; rfl

variable (M)

def diagonalMap : M ⟶ limit (SequentialFinsuppDiagonalLimit.mapped M) := ModuleCat.ofHom
  { toFun := SequentialFinsuppDiagonalLimit.diagonal M
    map_add' x y := by
      apply SequentialElementLimits.ext (SequentialFinsuppDiagonalLimit.mapped M)
      intro n
      simp only [map_add, SequentialFinsuppDiagonalLimit.diagonal_projection]
      ext i j
      by_cases h : i = j.val <;> simp only [SequentialFinsuppDiagonalLimit.stage_apply, h,
        if_pos, if_neg, Finsupp.add_apply, Pi.add_apply, zero_add]
    map_smul' r x := by
      apply SequentialElementLimits.ext (SequentialFinsuppDiagonalLimit.mapped M)
      intro n
      simp only [map_smul, SequentialFinsuppDiagonalLimit.diagonal_projection]
      ext i j
      by_cases h : i = j.val <;> simp only [SequentialFinsuppDiagonalLimit.stage_apply, h,
        if_pos, if_neg, Finsupp.smul_apply, Pi.smul_apply, smul_zero] }

def cokernelMap : M ⟶ cokernel (SequentialFinsuppLimitComparison.comparison
    (SequentialPrefixModules.tower M)) :=
  diagonalMap M ≫ cokernel.π (SequentialFinsuppLimitComparison.comparison (SequentialPrefixModules.tower M))

@[simp]
theorem cokernelMap_apply (x : M) : (cokernelMap M).hom x = SequentialFinsuppLimitCokernel.diagonalClass M x :=
  rfl

/-- Every nonzero coefficient has a nonzero original diagonal class,
so the actual diagonal cokernel map is a monomorphism. -/
instance cokernelMap_mono : Mono (cokernelMap M) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  by_contra hxy
  have hz : (cokernelMap M).hom (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact SequentialFinsuppLimitCokernel.diagonalClass_ne_zero M (x - y) (sub_ne_zero.mpr hxy) hz

variable {M}

@[reassoc]
theorem diagonal_naturality (f : M ⟶ N) :
    diagonalMap M ≫ limMap (Functor.whiskerRight (prefixMap f) (SequentialFinsuppCoefficient.functor R)) =
      f ≫ diagonalMap N := by
  ext x
  apply SequentialElementLimits.ext (SequentialFinsuppDiagonalLimit.mapped N)
  intro n
  change (limMap (Functor.whiskerRight (prefixMap f) (SequentialFinsuppCoefficient.functor R)) ≫
      limit.π (SequentialFinsuppDiagonalLimit.mapped N) n).hom
      (SequentialFinsuppDiagonalLimit.diagonal M x) = _
  rw [limMap_π]
  simp only [SequentialFinsuppDiagonalLimit.diagonal_projection]
  ext i j
  change f.hom (if i = j.val then x else 0) = if i = j.val then f.hom x else 0
  split_ifs <;> simp

/-- Native obstruction maps carry the actual coefficient-module
inclusion to the inclusion for its image coefficient. -/
@[reassoc]
theorem cokernel_naturality (f : M ⟶ N) :
    cokernelMap M ≫ SequentialFinsuppLimitCokernel.obstructionMap
        (SequentialPrefixModules.tower M) (prefixMap f) = f ≫ cokernelMap N := by
  rw [cokernelMap, Category.assoc, SequentialFinsuppLimitCokernel.obstructionMap_projection,
    ← Category.assoc, diagonal_naturality, cokernelMap, Category.assoc]

end ModuleCat.SequentialFinsuppDiagonalNaturality
