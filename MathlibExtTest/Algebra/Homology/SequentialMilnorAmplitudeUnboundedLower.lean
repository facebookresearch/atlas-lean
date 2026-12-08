/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeConditions
public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyMaps
public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitudeEdge
public import MathlibExt.Algebra.Homology.SequentialConstantAdjunction
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A sharp native Milnor upper bound with genuinely unbounded lower cohomology

The literal zero-differential family is F2 in every nonpositive integer
degree and zero in positive degrees. The actual constant tower retains
this original complex. Its top homology bonds are original identity maps,
so their explicit sections earn top R1lim vanishing and sharp holim
cohomology vanishing above zero.

Every nonpositive cohomology object is nonzero and finite dimensional by
the actual native zero-family homology chart. Thus the lower cohomology
tail is unbounded; no bounded-below or output-computation hypothesis is
used. The example remains an actual native holim computation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace SequentialMilnorAmplitudeUnboundedLower

abbrev k := ZMod 2
abbrev C := ModuleCat k
abbrev M : C := ModuleCat.of k k
def X (q : ℤ) : C := if q ≤ 0 then M else 0
abbrev complex := ZeroDifferentialFamily.complex X
abbrev K : ℕᵒᵖ ⥤ CochainComplex C ℤ := (Functor.const ℕᵒᵖ).obj complex

theorem stage_bound : SequentialMilnorAmplitude.StageLE K 0 := by
  intro n q hq
  apply (Iso.isZero_iff (ZeroDifferentialFamily.homologyIso X q)).mpr
  rw [X, if_neg (by omega : ¬ q ≤ 0)]
  exact isZero_zero _

def negativeHomologyIso (q : ℤ) (hq : q ≤ 0) : complex.homology q ≅ M := by
  simpa only [X, if_pos hq] using ZeroDifferentialFamily.homologyIso X q

theorem negative_homology_not_isZero (q : ℤ) (hq : q ≤ 0) : ¬ IsZero (complex.homology q) := by
  intro h
  have hM := (Iso.isZero_iff (negativeHomologyIso q hq)).mp h
  have hid := hM.eq_of_src (𝟙 M) 0
  exact one_ne_zero (congrArg (fun f => f.hom (1 : k)) hid)

theorem negative_homology_finiteDimensional (q : ℤ) (hq : q ≤ 0) :
    FiniteDimensional k (complex.homology q) :=
  FiniteDimensional.of_injective (negativeHomologyIso q hq).hom.hom
    ((ModuleCat.mono_iff_injective (negativeHomologyIso q hq).hom).mp inferInstance)

def topSections (n : ℕ) (_ : 0 ≤ n) :
    (K.obj (op n)).homology 0 ⟶ (K.obj (op (n + 1))).homology 0 := 𝟙 _

theorem topSections_id (n : ℕ) (hn : 0 ≤ n) : topSections n hn ≫
    (sequentialHomologyTower K 0).map (homOfLE (Nat.le_succ n)).op = 𝟙 _ := by
  change 𝟙 _ ≫ homologyMap (𝟙 complex) 0 = 𝟙 _
  rw [homologyMap_id, Category.id_comp]

theorem top_isZero : IsZero (SequentialMilnorAmplitude.topObstruction K 0) :=
  SequentialMilnorAmplitudeConditions.top_isZero_of_eventual_sections 0 topSections topSections_id

theorem sharp_native_holim : SequentialMilnorAmplitude.HolimLE K 0 :=
  SequentialMilnorAmplitude.sharp stage_bound top_isZero

def allDegreeSections (q : ℤ) (n : ℕ) (_ : 0 ≤ n) :
    (K.obj (op n)).homology q ⟶ (K.obj (op (n + 1))).homology q := 𝟙 _

theorem allDegreeSections_id (q : ℤ) (n : ℕ) (hn : 0 ≤ n) : allDegreeSections q n hn ≫
    (sequentialHomologyTower K q).map (homOfLE (Nat.le_succ n)).op = 𝟙 _ := by
  change 𝟙 _ ≫ homologyMap (𝟙 complex) q = 𝟙 _
  rw [homologyMap_id, Category.id_comp]

theorem allDegree_limOne_zero (q : ℤ) :
    IsZero (SequentialMilnorAmplitude.topObstruction K q) :=
  SequentialMilnorAmplitudeConditions.top_isZero_of_eventual_sections 0
    (allDegreeSections q) (allDegreeSections_id q)

def homologyTowerIso (q : ℤ) :
    (Functor.const ℕᵒᵖ).obj (complex.homology q) ≅ sequentialHomologyTower K q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ homologyMap (𝟙 complex) q
    rw [homologyMap_id])

/-- The actual native edge and original constant-limit projection earn
the original complex cohomology value in every unbounded integer degree. -/
def holimHomologyIso (q : ℤ) : (sequentialHomotopyLimit K).homology q ≅ complex.homology q :=
  SequentialMilnorAmplitudeEdge.iso K (q - 1) q (by omega) (allDegree_limOne_zero (q - 1)) ≪≫
    HasLimit.isoOfNatIso (homologyTowerIso q).symm ≪≫
    SequentialConstantAdjunction.limitIso (complex.homology q)

theorem native_negative_homology_not_isZero (q : ℤ) (hq : q ≤ 0) :
    ¬ IsZero ((sequentialHomotopyLimit K).homology q) := by
  intro h
  exact negative_homology_not_isZero q hq ((Iso.isZero_iff (holimHomologyIso q)).mp h)

theorem native_negative_homology_finiteDimensional (q : ℤ) (hq : q ≤ 0) :
    FiniteDimensional k ((sequentialHomotopyLimit K).homology q) := by
  haveI := negative_homology_finiteDimensional q hq
  exact FiniteDimensional.of_injective (holimHomologyIso q).hom.hom
    ((ModuleCat.mono_iff_injective (holimHomologyIso q).hom).mp inferInstance)

example (q : ℤ) (hq : 0 < q) : IsZero ((sequentialHomotopyLimit K).homology q) :=
  sharp_native_holim q hq

end SequentialMilnorAmplitudeUnboundedLower
