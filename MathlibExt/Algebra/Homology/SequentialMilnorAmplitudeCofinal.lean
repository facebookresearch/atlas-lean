/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeBands
public import MathlibExt.Algebra.Homology.SequentialRlimAmplitude
public import MathlibExt.Algebra.Homology.SequentialCofinalDerivedLimit
public import MathlibExt.Algebra.Homology.SequentialTailDerivedAgreement
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialTailConnecting
public meta import Lean.Elab.Tactic.Omega

/-!
# Cofinal and finite-tail transport of Milnor amplitude

In an abelian coefficient category with enough injectives and exact countable
products, finite-tail restriction preserves every cohomological bound on a
sequential homotopy limit. Thus a uniform stage bound after a finite prefix
gives the one-step bound on the original homotopy limit. Its sharp bound is
equivalent to vanishing of the top obstruction of that tail.

For complexes of inverse systems, cofinal restriction preserves the
cohomology of the unbounded derived limit. Uniform stage bounds on a cofinal
subsequence therefore give the same one-step and sharp criteria on the
original derived limit. No lower bound or Mittag-Leffler condition is required,
and no coefficient-functor exactness assumption is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeCofinal

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude SequentialMilnorAmplitudeBands

/-- Restriction along a cofinal index preserves a uniform stage upper bound. -/
theorem stage_le_reindex (u : SequentialCofinalIndex)
    (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) (hK : StageLE K a) :
    StageLE (u.functor ⋙ K) a :=
  fun n q hq => hK (u.index n) q hq

/-- Restriction along a cofinal index preserves a uniform stage lower bound. -/
theorem stage_ge_reindex (u : SequentialCofinalIndex)
    (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b : ℤ) (hK : StageGE K b) :
    StageGE (u.functor ⋙ K) b :=
  fun n q hq => hK (u.index n) q hq

/-- Uniform stage intervals restrict to every cofinal subsequence. -/
theorem stage_band_reindex (u : SequentialCofinalIndex)
    (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b a : ℤ) (hK : StageBand K b a) :
    StageBand (u.functor ⋙ K) b a :=
  ⟨stage_ge_reindex u K b hK.1, stage_le_reindex u K a hK.2⟩

/-- An upper stage bound from index k onward is a uniform bound on the k-th tail. -/
theorem stage_le_tail_of_eventual (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ n : ℕ, k ≤ n → ∀ q : ℤ, a < q → IsZero ((K.obj (op n)).homology q)) :
    StageLE (SequentialTailDifference.tail k K) a := by
  intro n q hq
  exact hK (n + k) (by omega) q hq

/-- The finite-tail homotopy-limit map identifies zero cohomology objects in every degree. -/
theorem tail_homology_zero_iff (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (q : ℤ) :
    IsZero ((sequentialHomotopyLimit K).homology q) ↔
      IsZero ((sequentialHomotopyLimit (SequentialTailDifference.tail k K)).homology q) := by
  letI : HasDerivedCategory C := HasDerivedCategory.standard
  letI : HasDerivedCategory (ℕᵒᵖ ⥤ C) := HasDerivedCategory.standard
  haveI : QuasiIso (SequentialTailNativeHolim.map k K) :=
    SequentialTailDerivedAgreement.map_quasiIso_tower k K
  exact Iso.isZero_iff (isoOfQuasiIsoAt (SequentialTailNativeHolim.map k K) q)

/-- Finite-tail restriction preserves and reflects homotopy-limit upper bounds. -/
theorem holim_le_tail_iff (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) :
    HolimLE K a ↔ HolimLE (SequentialTailDifference.tail k K) a := by
  constructor
  · intro h q hq
    exact (tail_homology_zero_iff k K q).mp (h q hq)
  · intro h q hq
    exact (tail_homology_zero_iff k K q).mpr (h q hq)

/-- Finite-tail restriction preserves and reflects homotopy-limit lower bounds. -/
theorem holim_ge_tail_iff (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b : ℤ) :
    HolimGE K b ↔ HolimGE (SequentialTailDifference.tail k K) b := by
  constructor
  · intro h q hq
    exact (tail_homology_zero_iff k K q).mp (h q hq)
  · intro h q hq
    exact (tail_homology_zero_iff k K q).mpr (h q hq)

/-- Finite-tail restriction preserves and reflects cohomological intervals on holim. -/
theorem holim_band_tail_iff (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b a : ℤ) :
    HolimBand K b a ↔ HolimBand (SequentialTailDifference.tail k K) b a :=
  and_congr (holim_ge_tail_iff k K b) (holim_le_tail_iff k K a)

/-- A stage upper bound on a finite tail gives the one-step bound on the original holim. -/
theorem one_step_of_tail_stages (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ)
    (hK : StageLE (SequentialTailDifference.tail k K) a) : HolimLE K (a + 1) :=
  (holim_le_tail_iff k K (a + 1)).mpr (SequentialMilnorAmplitude.one_step hK)

/-- Eventual uniform stage vanishing gives the one-step homotopy-limit bound. -/
theorem one_step_of_eventual_stages (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ)
    (hK : ∀ n : ℕ, k ≤ n → ∀ q : ℤ, a < q → IsZero ((K.obj (op n)).homology q)) :
    HolimLE K (a + 1) :=
  one_step_of_tail_stages k K a (stage_le_tail_of_eventual k K a hK)

/-- With a stage upper bound on the tail, sharpness is exactly its top R¹lim vanishing. -/
theorem sharp_iff_of_tail_stages (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ)
    (hK : StageLE (SequentialTailDifference.tail k K) a) :
    HolimLE K a ↔ IsZero (topObstruction (SequentialTailDifference.tail k K) a) :=
  (holim_le_tail_iff k K a).trans (SequentialMilnorAmplitude.sharp_iff_top_isZero hK)

/-- A uniform lower bound on a finite tail is also a lower bound on the original holim. -/
theorem lower_bound_of_tail_stages (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b : ℤ)
    (hK : StageGE (SequentialTailDifference.tail k K) b) : HolimGE K b :=
  (holim_ge_tail_iff k K b).mpr (SequentialMilnorAmplitudeBands.lower_bound hK)

/-- A stage interval on a finite tail gives the one-step interval on the original holim. -/
theorem one_step_band_of_tail_stages (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b a : ℤ)
    (hK : StageBand (SequentialTailDifference.tail k K) b a) : HolimBand K b (a + 1) :=
  (holim_band_tail_iff k K b (a + 1)).mpr
    (SequentialMilnorAmplitudeBands.one_step_band hK)

/-- A stage interval on the tail has the sharp holim interval exactly when its top R¹lim is zero. -/
theorem sharp_band_iff_of_tail_stages (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (b a : ℤ)
    (hK : StageBand (SequentialTailDifference.tail k K) b a) :
    HolimBand K b a ↔ IsZero (topObstruction (SequentialTailDifference.tail k K) a) :=
  (holim_band_tail_iff k K b a).trans
    (SequentialMilnorAmplitudeBands.sharp_band_iff_top_isZero hK)

/-- The first-derived tail map preserves and reflects vanishing of the top obstruction. -/
theorem top_obstruction_tail_zero_iff (k : ℕ) (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (a : ℤ) :
    IsZero (topObstruction K a) ↔
      IsZero (topObstruction (SequentialTailDifference.tail k K) a) := by
  letI : HasDerivedCategory C := HasDerivedCategory.standard
  letI : HasDerivedCategory (ℕᵒᵖ ⥤ C) := HasDerivedCategory.standard
  haveI : IsIso (SequentialTailConnecting.derivedMap k (sequentialHomologyTower K a)) :=
    SequentialTailConnecting.derivedMap_isIso k (sequentialHomologyTower K a)
  exact Iso.isZero_iff (asIso
    (SequentialTailConnecting.derivedMap k (sequentialHomologyTower K a)))

section DerivedLimits

variable [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

/-- Cofinal derived-limit comparison identifies vanishing of cohomology in every degree. -/
theorem rlim_homology_cofinal_zero_iff (u : SequentialCofinalIndex)
    (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) :
    IsZero ((SequentialRlimAmplitude.H (C := C) q).obj
      ((SequentialRlimAmplitude.RF (C := C)).obj (DerivedCategory.Q.obj I))) ↔
    IsZero ((SequentialRlimAmplitude.H (C := C) q).obj
      ((SequentialRlimAmplitude.RF (C := C)).obj
        (DerivedCategory.Q.obj ((SequentialCofinalReindexing.complexes u).obj I)))) :=
  Iso.isZero_iff ((SequentialRlimAmplitude.H (C := C) q).mapIso
    (asIso (SequentialCofinalDerivedLimit.reindexedMap u I)))

/-- Cofinal restriction preserves and reflects upper bounds on the unbounded derived limit. -/
theorem rlim_le_cofinal_iff (u : SequentialCofinalIndex)
    (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ) :
    SequentialRlimAmplitude.LE I a ↔
      SequentialRlimAmplitude.LE ((SequentialCofinalReindexing.complexes u).obj I) a := by
  constructor
  · intro h q hq
    exact (rlim_homology_cofinal_zero_iff u I q).mp (h q hq)
  · intro h q hq
    exact (rlim_homology_cofinal_zero_iff u I q).mpr (h q hq)

/-- Uniform stage upper bounds restrict to the associated tower of a reindexed system complex. -/
theorem rlim_stage_le_reindex (u : SequentialCofinalIndex)
    (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ)
    (hI : StageLE (SequentialRlimAmplitude.tower I) a) :
    StageLE (SequentialRlimAmplitude.tower
      ((SequentialCofinalReindexing.complexes u).obj I)) a := by
  change StageLE (u.functor ⋙ SequentialRlimAmplitude.tower I) a
  exact stage_le_reindex u (SequentialRlimAmplitude.tower I) a hI

/-- A uniform stage bound on a cofinal subsequence gives the one-step bound on the original Rlim. -/
theorem rlim_one_step_of_cofinal_stages (u : SequentialCofinalIndex)
    (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ)
    (hI : StageLE (SequentialRlimAmplitude.tower
      ((SequentialCofinalReindexing.complexes u).obj I)) a) :
    SequentialRlimAmplitude.LE I (a + 1) :=
  (rlim_le_cofinal_iff u I (a + 1)).mpr (SequentialRlimAmplitude.one_step hI)

/-- Under a cofinal stage bound, sharpness is the top obstruction of that subsequence. -/
theorem rlim_sharp_iff_of_cofinal_stages (u : SequentialCofinalIndex)
    (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ)
    (hI : StageLE (SequentialRlimAmplitude.tower
      ((SequentialCofinalReindexing.complexes u).obj I)) a) :
    SequentialRlimAmplitude.LE I a ↔
      IsZero (topObstruction (SequentialRlimAmplitude.tower
        ((SequentialCofinalReindexing.complexes u).obj I)) a) :=
  (rlim_le_cofinal_iff u I a).trans (SequentialRlimAmplitude.sharp_iff_top_isZero hI)

/-- Under the uniform stage bound, cofinal restriction preserves top-obstruction vanishing. -/
theorem rlim_top_obstruction_cofinal_zero_iff (u : SequentialCofinalIndex)
    (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (a : ℤ)
    (hI : StageLE (SequentialRlimAmplitude.tower I) a) :
    IsZero (topObstruction (SequentialRlimAmplitude.tower I) a) ↔
      IsZero (topObstruction (SequentialRlimAmplitude.tower
        ((SequentialCofinalReindexing.complexes u).obj I)) a) :=
  (SequentialRlimAmplitude.sharp_iff_top_isZero hI).symm.trans
    ((rlim_le_cofinal_iff u I a).trans
      (SequentialRlimAmplitude.sharp_iff_top_isZero (rlim_stage_le_reindex u I a hI)))

end DerivedLimits

end CochainComplex.SequentialMilnorAmplitudeCofinal
