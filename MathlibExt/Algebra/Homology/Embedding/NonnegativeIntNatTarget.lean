/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.NonnegativeIntNatCohomology
public import MathlibExt.Algebra.Homology.Embedding.RestrictionTarget
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact target transport of supported integer-to-natural cohomology

The original supported-extension comparison has the native cycle-class
projection characteristic. Its cycle comparison is the inverse native
restriction-kernel comparison, which uses only the successor indices.
This retains the actual zero-incoming boundary at natural degree zero.

An additive homology-preserving target functor transports these kernels
and their original class projections. Their universal properties give the
target square for the same existing `nonnegativeIntNatHomologyIso` in every
natural degree. No predecessor identification at zero or outcome homology
isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uD vD uE vE

namespace HomologicalComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (K : CochainComplex D ℤ)

local notation "e" => ComplexShape.embeddingUpNat
local notation "KN" => K.restriction e

/-- The actual integer and natural cycle kernels have the same successor
differential, including degree zero; native restriction gives their isomorphism. -/
def nonnegativeIntNatCyclesIso (p : ℕ) : K.cycles (p : ℤ) ≅ KN.cycles p :=
  (K.restrictionCyclesIso e p (p + 1) (CochainComplex.next ℕ p)
    (j' := (p : ℤ)) (k' := (p : ℤ) + 1) rfl (by simp)
    (CochainComplex.next ℤ (p : ℤ))).symm

/-- The cycle comparison retains the literal original inclusion into the
degree-`p` object; no incoming-index identification is used. -/
@[reassoc]
theorem nonnegativeIntNatCyclesIso_iCycles (p : ℕ) :
    (nonnegativeIntNatCyclesIso K p).hom ≫ KN.iCycles p = K.iCycles (p : ℤ) := by
  simp only [nonnegativeIntNatCyclesIso, Iso.symm_hom, restrictionCyclesIso_inv_iCycles,
    restrictionXIso, eqToIso_refl, Iso.refl_inv, Category.comp_id]

section Supported

variable [K.IsStrictlySupported e]

/-- The existing supported-extension cohomology comparison has its actual
cycle-class projection characteristic, including the native boundary at zero. -/
@[reassoc]
theorem nonnegativeIntNatHomologyIso_π (p : ℕ) :
    K.homologyπ (p : ℤ) ≫ (K.nonnegativeIntNatHomologyIso p).hom =
      (nonnegativeIntNatCyclesIso K p).hom ≫ KN.homologyπ p := by
  let a := asIso (K.ιStupidTrunc e)
  have hc : cyclesMap a.hom (p : ℤ) ≫ (nonnegativeIntNatCyclesIso K p).hom =
      (KN.extendCyclesIso e (j := p) (j' := (p : ℤ)) rfl).hom := by
    apply (cancel_mono (KN.iCycles p)).1
    rw [Category.assoc, nonnegativeIntNatCyclesIso_iCycles, cyclesMap_i,
      extendCyclesIso_hom_iCycles]
    change (K.stupidTrunc e).iCycles (p : ℤ) ≫ (K.ιStupidTrunc e).f (p : ℤ) =
      (K.stupidTrunc e).iCycles (p : ℤ) ≫ (KN.extendXIso e rfl).hom
    rw [ιStupidTrunc_f, ιStupidTruncf_eq K e p]
  letI : Epi (cyclesMap a.hom (p : ℤ)) := by
    exact inferInstanceAs (Epi ((cyclesFunctor D (.up ℤ) (p : ℤ)).map a.hom))
  apply (cancel_epi (cyclesMap a.hom (p : ℤ))).1
  rw [← Category.assoc, ← homologyπ_naturality a.hom (p : ℤ), Category.assoc,
    nonnegativeIntNatHomologyIso_inclusion K p, homologyπ_extendHomologyIso_hom,
    ← hc, Category.assoc]

end Supported

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] [H.PreservesHomology]

local notation "KH" => (H.mapHomologicalComplex (.up ℤ)).obj K
local notation "KHN" => (H.mapHomologicalComplex (.up ℕ)).obj KN
local notation "κ" => (mapRestrictionIso K H e).hom

@[reassoc]
private theorem mapCyclesIso_inv_iCycles (S : ShortComplex D) :
    (S.mapCyclesIso H).inv ≫ (S.map H).iCycles = H.map S.iCycles := by
  apply (cancel_epi (S.mapCyclesIso H).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [ShortComplex.mapCyclesIso_hom_iCycles]

@[reassoc]
private theorem map_homologyπ_inv (S : ShortComplex D) :
    H.map S.homologyπ ≫ (S.mapHomologyIso H).inv =
      (S.mapCyclesIso H).inv ≫ (S.map H).homologyπ := by
  apply (cancel_mono (S.mapHomologyIso H).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [ShortComplex.homologyπ_comp_mapHomologyIso_hom,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem epi_map_homologyπ (i : ℤ) : Epi (H.map (K.homologyπ i)) where
  left_cancellation a b hab := by
    apply (cancel_epi (KH.homologyπ i ≫ ((K.sc i).mapHomologyIso H).hom)).1
    rw [ShortComplex.homologyπ_comp_mapHomologyIso_hom (K.sc i) H]
    simp only [Category.assoc, hab]

/-- The same actual cycle kernels commute with exact target transport
and native restriction, by their original monic inclusions. -/
@[reassoc]
theorem map_nonnegativeIntNatCyclesIso_hom (p : ℕ) :
    H.map (nonnegativeIntNatCyclesIso K p).hom ≫ ((KN.sc p).mapCyclesIso H).inv ≫
        cyclesMap κ p =
      ((K.sc (p : ℤ)).mapCyclesIso H).inv ≫ (nonnegativeIntNatCyclesIso KH p).hom := by
  apply (cancel_mono ((KH.restriction e).iCycles p)).1
  simp only [Category.assoc]
  rw [cyclesMap_i, mapCyclesIso_inv_iCycles_assoc H (KN.sc p),
    mapRestrictionIso_hom_f, Category.comp_id, ← Functor.map_comp,
    nonnegativeIntNatCyclesIso_iCycles K p,
    nonnegativeIntNatCyclesIso_iCycles KH p,
    mapCyclesIso_inv_iCycles H (K.sc (p : ℤ))]

variable (hz : ∀ i : ℤ, i < 0 → IsZero (K.X i))

local instance nonnegativeIntNatTarget_source_support : K.IsStrictlySupported e :=
  isStrictlySupported_embeddingUpNat_of_negative_zero K hz

local instance nonnegativeIntNatTarget_target_support : KH.IsStrictlySupported e :=
  isStrictlySupported_embeddingUpNat_of_negative_zero KH
    (fun i hi => H.map_isZero (hz i hi))

/-- Exact target transport preserves the SAME native supported
integer-to-natural cohomology comparison in every degree, including zero. -/
@[reassoc]
theorem map_nonnegativeIntNatHomologyIso_hom (p : ℕ) :
    H.map (K.nonnegativeIntNatHomologyIso p).hom ≫ ((KN.sc p).mapHomologyIso H).inv ≫
        homologyMap κ p =
      ((K.sc (p : ℤ)).mapHomologyIso H).inv ≫ (KH.nonnegativeIntNatHomologyIso p).hom := by
  letI := epi_map_homologyπ K H (p : ℤ)
  apply (cancel_epi (H.map (K.homologyπ (p : ℤ)))).1
  simp only [Category.assoc]
  rw [← Category.assoc, ← Functor.map_comp, nonnegativeIntNatHomologyIso_π K p,
    Functor.map_comp, Category.assoc, map_homologyπ_inv_assoc H (KN.sc p),
    homologyπ_naturality κ p,
    map_nonnegativeIntNatCyclesIso_hom_assoc K H p,
    ← nonnegativeIntNatHomologyIso_π KH p,
    ← map_homologyπ_inv_assoc H (K.sc (p : ℤ))]

end HomologicalComplex
