/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnLimit
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTails
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Cofinal u-adic tails and separated completion

The kernels of the projections onto cofinal finite widths form a tower of
u-adic tails. Its stage kernels are the corresponding negative-column tails,
and its kernel sequence with the constant full product and finite columns
is short exact.

The cofinal completion isomorphism identifies each tail with the kernel of
the corresponding limit projection. The inverse limit of the tail tower
is zero. This is a statement about the cochain inverse limit and does not
interchange inverse limits with homology.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalUAdicTails

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p) (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial]

def tower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  kernel (CofinalColumnLimit.projectionCone M ι).π

def inclusion : tower M ι ⟶ (Functor.const ℕᵒᵖ).obj M.complex :=
  kernel.ι (CofinalColumnLimit.projectionCone M ι).π

def stageIso (n : ℕᵒᵖ) :
    (tower M ι).obj n ≅ ColumnTails.tail M (CofinalColumnLimit.width ι n) :=
  PreservesKernel.iso
    ((evaluation ℕᵒᵖ (CochainComplex (ModuleCat.{u} R) ℤ)).obj n)
    (CofinalColumnLimit.projectionCone M ι).π

@[reassoc (attr := simp)]
theorem stageIso_hom_inclusion (n : ℕᵒᵖ) :
    (stageIso M ι n).hom ≫
        ColumnTails.inclusion M (CofinalColumnLimit.width ι n) =
      (inclusion M ι).app n := by
  rw [stageIso, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι _ _

def quotientSequence :
    ShortComplex (ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (inclusion M ι) (CofinalColumnLimit.projectionCone M ι).π
    (kernel.condition _)

theorem projection_epi : Epi (CofinalColumnLimit.projectionCone M ι).π := by
  refine ⟨fun Z a b h => ?_⟩
  apply NatTrans.ext
  intro n
  haveI : Epi ((CofinalColumnLimit.projectionCone M ι).π.app n) := by
    change Epi (FiniteColumns.projection M (CofinalColumnLimit.width ι n))
    infer_instance
  apply (cancel_epi ((CofinalColumnLimit.projectionCone M ι).π.app n)).1
  simpa only [NatTrans.comp_app] using congrArg (fun a => a.app n) h

theorem quotientSequence_shortExact : (quotientSequence M ι).ShortExact where
  exact := ShortComplex.exact_kernel (CofinalColumnLimit.projectionCone M ι).π
  mono_f := inferInstance
  epi_g := projection_epi M ι

def limitTail (n : ℕᵒᵖ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  kernel (limit.π (CofinalColumnLimit.tower M ι) n)

def toLimitTail (n : ℕᵒᵖ) :
    ColumnTails.tail M (CofinalColumnLimit.width ι n) ⟶ limitTail M ι n :=
  kernel.lift _ (ColumnTails.inclusion M (CofinalColumnLimit.width ι n) ≫
    (CofinalColumnLimit.strictIso M ι).hom) (by
      rw [Category.assoc, CofinalColumnLimit.strictIso_hom_π,
        ColumnTails.inclusion_projection])

def fromLimitTail (n : ℕᵒᵖ) :
    limitTail M ι n ⟶ ColumnTails.tail M (CofinalColumnLimit.width ι n) :=
  kernel.lift _ (kernel.ι (limit.π (CofinalColumnLimit.tower M ι) n) ≫
    (CofinalColumnLimit.strictIso M ι).inv) (by
      rw [Category.assoc, CofinalColumnLimit.strictIso_inv_projection,
        kernel.condition])

@[reassoc (attr := simp)]
theorem toLimitTail_inclusion (n : ℕᵒᵖ) :
    toLimitTail M ι n ≫ kernel.ι (limit.π (CofinalColumnLimit.tower M ι) n) =
      ColumnTails.inclusion M (CofinalColumnLimit.width ι n) ≫
        (CofinalColumnLimit.strictIso M ι).hom :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem fromLimitTail_inclusion (n : ℕᵒᵖ) :
    fromLimitTail M ι n ≫ ColumnTails.inclusion M (CofinalColumnLimit.width ι n) =
      kernel.ι (limit.π (CofinalColumnLimit.tower M ι) n) ≫
        (CofinalColumnLimit.strictIso M ι).inv :=
  kernel.lift_ι _ _ _

def fullTailIso (n : ℕᵒᵖ) :
    ColumnTails.tail M (CofinalColumnLimit.width ι n) ≅ limitTail M ι n where
  hom := toLimitTail M ι n
  inv := fromLimitTail M ι n
  hom_inv_id := by
    apply (cancel_mono (ColumnTails.inclusion M (CofinalColumnLimit.width ι n))).1
    simp only [Category.assoc, fromLimitTail_inclusion, toLimitTail_inclusion_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (limit.π (CofinalColumnLimit.tower M ι) n))).1
    simp only [Category.assoc, toLimitTail_inclusion, fromLimitTail_inclusion_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private def constantCone :
    Cone ((Functor.const ℕᵒᵖ).obj M.complex) where
  pt := M.complex
  π :=
    { app _ := 𝟙 M.complex
      naturality _ _ _ := by simp }

private def constantIsLimit : IsLimit (constantCone M) where
  lift s := s.π.app (op 0)
  fac s n := by
    have h := s.π.naturality (homOfLE (Nat.zero_le n.unop)).op
    simpa only [Functor.const_obj_map, Category.id_comp, Category.comp_id] using h
  uniq s m hm := by
    simpa only [constantCone, Category.comp_id] using hm (op 0)

private def constantIso :
    M.complex ≅ limit ((Functor.const ℕᵒᵖ).obj M.complex) :=
  (constantIsLimit M).conePointUniqueUpToIso
    (limit.isLimit ((Functor.const ℕᵒᵖ).obj M.complex))

private theorem constantIso_hom_π (n : ℕᵒᵖ) :
    (constantIso M).hom ≫ limit.π ((Functor.const ℕᵒᵖ).obj M.complex) n = 𝟙 _ :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

private theorem quotientLimit_factor :
    (constantIso M).hom ≫ limMap (CofinalColumnLimit.projectionCone M ι).π =
      (CofinalColumnLimit.strictIso M ι).hom := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limMap_π, ← Category.assoc, constantIso_hom_π,
    Category.id_comp, CofinalColumnLimit.strictIso_hom_π]

theorem quotientLimit_isIso :
    IsIso (limMap (CofinalColumnLimit.projectionCone M ι).π) := by
  have h : limMap (CofinalColumnLimit.projectionCone M ι).π =
      (constantIso M).inv ≫ (CofinalColumnLimit.strictIso M ι).hom := by
    apply (cancel_epi (constantIso M).hom).1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact quotientLimit_factor M ι
  rw [h]
  infer_instance

/-- The cochain inverse limit of the cofinally indexed u-adic tails is zero. -/
theorem limit_tower_isZero : IsZero (limit (tower M ι)) := by
  haveI := quotientLimit_isIso M ι
  let L : (ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) ⥤
      CochainComplex (ModuleCat.{u} R) ℤ := lim
  exact (Iso.isZero_iff
    (PreservesKernel.iso L (CofinalColumnLimit.projectionCone M ι).π)).mpr
      (isZero_kernel_of_mono (limMap (CofinalColumnLimit.projectionCone M ι).π))

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalUAdicTails
