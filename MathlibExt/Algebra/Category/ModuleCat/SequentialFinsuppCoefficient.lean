/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The actual finitely supported coefficient functor and native coproduct chart

The coefficient functor sends an R-module to its finitely supported
countable family. Its original maps are the native mapRange linear maps.
The existing native finitely supported coproduct cocone identifies this
functor with the categorical countable copower.

Native CountableAB4 earns exactness of that copower. The comparison thus
proves exactness of the original finitely supported coefficient functor
without a new coproduct or exactness engine. Its actual coefficient maps
and original single inclusions are retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.SequentialFinsuppCoefficient

universe u

variable (R : Type u) [CommRing R]

def functor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (ℕ →₀ M)
  map f := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)
  map_id M := by
    ext x i
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.id_apply]
  map_comp f g := by
    ext x i
    rfl

@[simp]
theorem map_apply {M N : ModuleCat.{u} R} (f : M ⟶ N) (x : ℕ →₀ M) (i : ℕ) :
    ((functor R).map f).hom x i = f.hom (x i) := rfl

instance functor_additive : (functor R).Additive where
  map_add {M N} f g := by
    ext x i
    rfl

def copower : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  Functor.const (Discrete ℕ) ⋙ colim

theorem constDiagram_eq (M : ModuleCat.{u} R) :
    (Functor.const (Discrete ℕ)).obj M = Discrete.functor (fun _ : ℕ => M) :=
  Discrete.functor_ext (fun _ => rfl)

/-- This is the original native coproduct cocone, transported only by
the literal equality of the two constant discrete diagrams. -/
def copowerIso (M : ModuleCat.{u} R) : (copower R).obj M ≅ (functor R).obj M := by
  change colimit ((Functor.const (Discrete ℕ)).obj M) ≅ ModuleCat.of R (ℕ →₀ M)
  rw [constDiagram_eq]
  exact colimit.isoColimitCocone ⟨ModuleCat.finsuppCocone R M ℕ,
    ModuleCat.finsuppCoconeIsColimit R M ℕ⟩

@[reassoc]
theorem copowerIso_inclusion (M : ModuleCat.{u} R) (i : ℕ) :
    colimit.ι ((Functor.const (Discrete ℕ)).obj M) (Discrete.mk i) ≫ (copowerIso R M).hom =
      ModuleCat.ofHom (Finsupp.lsingle i (R := R) (M := M)) := by
  simp only [copowerIso, constDiagram_eq]
  exact colimit.isoColimitCocone_ι_hom _ _

/-- The native coproduct chart commutes with the original mapRange
coefficient map, as checked at every original single inclusion. -/
def copowerNatIso : copower R ≅ functor R :=
  NatIso.ofComponents (copowerIso R) (fun {M N} f => by
    apply colimit.hom_ext
    intro i
    rw [← Category.assoc, colimit.ι_map, Category.assoc,
      copowerIso_inclusion, copowerIso_inclusion_assoc]
    ext x j
    simp only [Finsupp.lsingle_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Finsupp.single_apply])

local instance : PreservesFiniteLimits (Functor.const (Discrete ℕ) :
    ModuleCat.{u} R ⥤ (Discrete ℕ ⥤ ModuleCat.{u} R)) :=
  preservesFiniteLimits_of_evaluation _ (fun i => by
    change PreservesFiniteLimits (𝟭 (ModuleCat.{u} R))
    infer_instance)
local instance : PreservesFiniteColimits (Functor.const (Discrete ℕ) :
    ModuleCat.{u} R ⥤ (Discrete ℕ ⥤ ModuleCat.{u} R)) :=
  preservesFiniteColimits_of_evaluation _ (fun i => by
    change PreservesFiniteColimits (𝟭 (ModuleCat.{u} R))
    infer_instance)
local instance : PreservesFiniteLimits (colim (J := Discrete ℕ) (C := ModuleCat.{u} R)) :=
  HasExactColimitsOfShape.preservesFiniteLimits

instance functor_preservesFiniteLimits : PreservesFiniteLimits (functor R) := by
  haveI : PreservesFiniteLimits (copower R) := by dsimp only [copower]; infer_instance
  exact preservesFiniteLimits_of_natIso (copowerNatIso R)

instance functor_preservesFiniteColimits : PreservesFiniteColimits (functor R) := by
  haveI : PreservesFiniteColimits (copower R) := by dsimp only [copower]; infer_instance
  exact preservesFiniteColimits_of_natIso (copowerNatIso R)

end ModuleCat.SequentialFinsuppCoefficient
