/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal

/-!
# Transport of local representatives of sheaf-module homology

A short-complex map sends a cycle representative to a representative of the image class.
After restriction the original covering sieve pulls back. If two representatives differ
locally by actual boundaries, the same boundary witnesses, mapped in degree one, work for
the images on the pulled-back sieve. These statements use the sheaf homology object.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (R : Sheaf J CommRingCat.{w})

attribute [local instance] CommRingObj.ofSheaf

local notation "E" => moduleSheafEquivalence
local notation "S" => underlyingRingSheaf

variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {K L : ShortComplex (SheafOfModules.{w} (S J R))} (φ : K ⟶ L)

/-- On the pullback of a chosen covering sieve, a representative of the source section at
`i ≫ k` maps by `cyclesMap` to a representative of the restricted image class. -/
theorem internalHomologyπ_map_restrict_local_cycles {U V : C} (k : V ⟶ U)
    (s : K.homology.val.obj (op U)) (T : Sieve U) (hT : T ∈ J U)
    (hrep : ∀ ⦃W : C⦄ (i : W ⟶ U), T i → ∃ t : K.cycles.val.obj (op W),
      ((E J R).inverse.map K.homologyπ).hom.hom.app (op W) t = K.homology.val.map i.op s) :
    T.pullback k ∈ J V ∧ ∀ ⦃W : C⦄ (i : W ⟶ V), T.pullback k i →
      ∃ t : K.cycles.val.obj (op W),
        ((E J R).inverse.map K.homologyπ).hom.hom.app (op W) t =
          K.homology.val.map (i ≫ k).op s ∧
        ((E J R).inverse.map L.homologyπ).hom.hom.app (op W)
          ((ShortComplex.cyclesMap φ).val.app (op W) t) =
          L.homology.val.map i.op (L.homology.val.map k.op
            ((ShortComplex.homologyMap φ).val.app (op U) s)) := by
  refine ⟨J.pullback_stable k hT, ?_⟩
  intro W i hi
  obtain ⟨t, ht⟩ := hrep (i ≫ k) hi
  refine ⟨t, ht, ?_⟩
  change L.homologyπ.val.app (op W) ((ShortComplex.cyclesMap φ).val.app (op W) t) = _
  change K.homologyπ.val.app (op W) t = _ at ht
  have hsq := congrArg (fun f : K.cycles ⟶ L.homology ↦ f.val.app (op W) t)
    (ShortComplex.homologyπ_naturality φ)
  change (ShortComplex.homologyMap φ).val.app (op W) (K.homologyπ.val.app (op W) t) =
    L.homologyπ.val.app (op W) ((ShortComplex.cyclesMap φ).val.app (op W) t) at hsq
  rw [← hsq, ht, PresheafOfModules.naturality_apply, op_comp,
    PresheafOfModules.map_comp_apply]

/-- Equal classes admit a covering sieve on which the difference of the two cycles is an
actual boundary. After any restriction, each such source witness is sent by the degree-one
component of the complex map to a witness for the difference of the corresponding images. -/
theorem internalHomologyπ_map_restrict_local_boundary_difference {U : C}
    (s t : K.cycles.val.obj (op U))
    (he : ((E J R).inverse.map K.homologyπ).hom.hom.app (op U) s =
      ((E J R).inverse.map K.homologyπ).hom.hom.app (op U) t) :
    ∃ D : Sieve U, D ∈ J U ∧ ∀ ⦃V : C⦄ (k : V ⟶ U), D.pullback k ∈ J V ∧
      ∀ ⦃W : C⦄ (i : W ⟶ V), D.pullback k i → ∃ b : K.X₁.val.obj (op W),
        K.toCycles.val.app (op W) b = K.cycles.val.map (i ≫ k).op (s - t) ∧
        L.toCycles.val.app (op W) (φ.τ₁.val.app (op W) b) =
          L.cycles.val.map (i ≫ k).op ((ShortComplex.cyclesMap φ).val.app (op U) s -
            (ShortComplex.cyclesMap φ).val.app (op U) t) := by
  change K.homologyπ.val.app (op U) s = K.homologyπ.val.app (op U) t at he
  have hz : ((E J R).inverse.map K.homologyπ).hom.hom.app (op U) (s - t) =
      (0 : K.homology.val.obj (op U)) :=
    (map_sub (K.homologyπ.val.app (op U)).hom s t).trans (sub_eq_zero.mpr he)
  obtain ⟨D, hD, hrep⟩ :=
    (internalHomologyπ_eq_zero_iff_local_boundaries J R K U (s - t)).mp hz
  refine ⟨D, hD, fun V k ↦ ⟨J.pullback_stable k hD, ?_⟩⟩
  intro W i hi
  obtain ⟨b, hb⟩ := hrep (i ≫ k) hi
  refine ⟨b, hb, ?_⟩
  have hsq := congrArg (fun f : K.X₁ ⟶ L.cycles ↦ f.val.app (op W) b)
    (ShortComplex.toCycles_naturality φ)
  change (ShortComplex.cyclesMap φ).val.app (op W) (K.toCycles.val.app (op W) b) =
    L.toCycles.val.app (op W) (φ.τ₁.val.app (op W) b) at hsq
  rw [← hsq, hb, PresheafOfModules.naturality_apply,
    map_sub ((ShortComplex.cyclesMap φ).val.app (op U)).hom]

end CategoryTheory.ModuleObj
