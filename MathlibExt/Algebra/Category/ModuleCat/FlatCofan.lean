/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Flat.Basic

/-!
# Flatness of native coproduct points

A colimit cofan of flat modules has a flat actual point. The native
direct-sum module supplies the coproduct comparison, and native flatness
of direct sums transports along that comparison. The index, scalar and
coefficient-carrier universes are retained.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

universe u v w

namespace ModuleCat

variable {R : Type u} [CommRing R] {I : Type w}
  (F : I → ModuleCat.{max u v w} R)

private def nativeDirectSumCofan : Cofan F :=
  Cofan.mk (ModuleCat.of R (⨁ i : I, F i))
    (fun i => ModuleCat.ofHom (DirectSum.lof R I (fun i => F i) i))

private def nativeDirectSumCofanIsColimit : IsColimit (nativeDirectSumCofan F) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom (DirectSum.toModule R I s.pt (fun i => (s.inj i).hom)))
    (fun s i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact DirectSum.toModule_lof R i x)
    (fun s f hf => by
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      have h := congrArg (fun g => g.hom x) (hf i)
      simpa only [nativeDirectSumCofan, DirectSum.toModule_lof] using h)

/-- Flatness of the actual coproduct point is earned from its cofan and native direct-sum flatness. -/
theorem flat_of_isColimit_cofan (c : Cofan F) (hc : IsColimit c)
    (hF : ∀ i : I, Module.Flat R (F i)) : Module.Flat R c.pt := by
  letI : ∀ i : I, Module.Flat R (F i) := hF
  letI : Module.Flat R (⨁ i : I, F i) := inferInstance
  let e := (nativeDirectSumCofanIsColimit F).coconePointUniqueUpToIso hc
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

end ModuleCat
