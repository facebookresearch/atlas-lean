/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyNatTrans
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Actual left-homology preservation under a functor isomorphism

A natural isomorphism transports preservation of the actual outgoing
kernel and actual incoming cokernel. Thus it transports preservation
of every native left homology datum of the original short complex.
The comparison and its naturality remain the native comparisons.
No preservation of unrelated kernels is imposed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
  (S : ShortComplex C) {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- An actual functor isomorphism transports native left homology preservation. -/
theorem preservesLeftHomologyOf_natIso (e : F ≅ G) [F.PreservesLeftHomologyOf S] :
    G.PreservesLeftHomologyOf S := by
  refine ⟨fun h => ?_⟩
  letI : h.IsPreservedBy F := infer_instance
  exact
    { g := preservesLimit_of_natIso (parallelPair S.g 0) e
      f' := preservesColimit_of_natIso (parallelPair h.f' 0) e }

/-- The canonical native homology comparisons agree through the actual natural isomorphism. -/
@[reassoc]
theorem mapHomologyIso_natIso_hom (e : F ≅ G) [F.PreservesLeftHomologyOf S]
    [G.PreservesLeftHomologyOf S] :
    homologyMap (S.mapNatTrans e.hom) ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ e.hom.app S.homology :=
  mapHomologyIso_hom_mapNatTrans S e.hom

/-- The canonical native cycles comparisons agree through the same actual natural isomorphism. -/
@[reassoc]
theorem mapCyclesIso_natIso_hom (e : F ≅ G) [F.PreservesLeftHomologyOf S]
    [G.PreservesLeftHomologyOf S] :
    cyclesMap (S.mapNatTrans e.hom) ≫ (S.mapCyclesIso G).hom =
      (S.mapCyclesIso F).hom ≫ e.hom.app S.cycles :=
  mapCyclesIso_hom_mapNatTrans S e.hom

end CategoryTheory.ShortComplex
