/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSequenceFreeModRetraction

/-!
# A natural retraction of the level-zero free spectrum generator

The generator `freeι 0 K : K ⟶ (F_0 K)_0` of the free symmetric spectrum is the generator of the
free symmetric sequence followed by the free sphere-module unit in level zero
(`SymmetricSpectrum.freeι_eq`). The first is an isomorphism (`SymmetricSequence.isIso_freeι_zero`)
and the second has the retraction `freeModιRetraction`. Their composite gives a retraction
`freeιZeroRetraction K : (F_0 K)_0 ⟶ K` of `freeι 0 K` (`SymmetricSpectrum.freeι_zero_retraction`),
natural in `K` (`SymmetricSpectrum.freeιZeroRetraction_naturality`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

/-- The level-zero retraction of the free spectrum generator. -/
def freeιZeroRetraction (K : PointedSSet.{0}) :
    (evaluation 0).obj ((free 0).obj K) ⟶ K :=
  (freeModιRetraction ((SymmetricSequence.free 0).obj K)).natTrans.app (FiniteBijection.mk 0) ≫
    inv (SymmetricSequence.freeι 0 K)

/-- The retraction is a left inverse of the level-zero generator. -/
theorem freeι_zero_retraction (K : PointedSSet.{0}) :
    freeι 0 K ≫ freeιZeroRetraction K = 𝟙 K := by
  rw [freeι_eq, freeιZeroRetraction, Category.assoc, reassoc_of% freeModι_retraction_app,
    IsIso.hom_inv_id]

/-- The level-zero generator is a split monomorphism. -/
instance (K : PointedSSet.{0}) : IsSplitMono (freeι 0 K) :=
  IsSplitMono.mk' ⟨freeιZeroRetraction K, freeι_zero_retraction K⟩

/-- The retraction is natural in the pointed simplicial set. -/
theorem freeιZeroRetraction_naturality {K L : PointedSSet.{0}} (f : K ⟶ L) :
    (evaluation 0).map ((free 0).map f) ≫ freeιZeroRetraction L =
      freeιZeroRetraction K ≫ f := by
  have hseq : inv (SymmetricSequence.freeι 0 K) ≫ f =
      ((SymmetricSequence.free 0).map f).natTrans.app (FiniteBijection.mk 0) ≫
        inv (SymmetricSequence.freeι 0 L) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← SymmetricSequence.freeι_naturality,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hmod := congrArg (fun φ => φ.natTrans.app (FiniteBijection.mk 0))
    (freeModιRetraction_naturality ((SymmetricSequence.free 0).map f))
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at hmod
  rw [freeιZeroRetraction, freeιZeroRetraction, Category.assoc, hseq, ← Category.assoc,
    ← Category.assoc, ← hmod]
  rfl

end MathlibExt.SpectraSource.SymmetricSpectrum
