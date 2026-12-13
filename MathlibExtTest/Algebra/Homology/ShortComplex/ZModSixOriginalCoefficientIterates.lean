/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ShortComplex.HomologyEpicCoverageZModSixTests
public import Mathlib.Logic.Function.Iterate

/-!
# Persistent original cycle iterates with zero homology iterates

The original multiplication by 2 on the short complex acts on the native
cycles of the ZMod6 integer-module complex. Starting at the cycle represented
by (1,0), its k-th cycle iterate has first coordinate 2^k, which is nonzero
modulo 6: reduction modulo 3 makes 2 an actual unit.

Every positive cycle iterate is nevertheless an original boundary.
The actual homology projection intertwines the two native coefficient
maps, and every positive homology iterate vanishes. Thus no cycle-map
iterate is the zero function, even though the original nonzero homology
class is killed after one step. No iterate or homology model is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.HomologyCoverageZModSix

namespace MathlibExtTest.ZModSixOriginalCoefficientIterates

abbrev originalCycle : S.cycles := cycle (1, 0) (by rw [g_apply]; simp)

abbrev cycleIterate (k : ℕ) : S.cycles :=
  (cyclesMap (scalarMap 2) : S.cycles → S.cycles)^[k] originalCycle

theorem cycle_iterate_coefficient (k : ℕ) :
    (cycleValue (cycleIterate k)).1 = (2 : R) ^ k := by
  induction k with
  | zero =>
    change (cycleValue originalCycle).1 = (2 : R) ^ 0
    rw [cycle_value, pow_zero]
  | succ k ih =>
    change (cycleValue
      ((cyclesMap (scalarMap 2) : S.cycles → S.cycles)^[k + 1] originalCycle)).1 = _
    rw [Function.iterate_succ_apply', cycleValue_scalar]
    change (2 : ℕ) • (cycleValue (cycleIterate k)).1 = (2 : R) ^ (k + 1)
    rw [nsmul_eq_mul, ih, pow_succ']

/-- Modulo 3 the original coefficient 2 has the explicit inverse 2. -/
theorem coefficient_two_power_ne_zero (k : ℕ) : (2 : R) ^ k ≠ 0 := by
  intro h
  let q : R →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  have hq : q (2 : R) = (2 : ZMod 3) := by norm_num [q]
  have e := congrArg q h
  have hz : (2 : ZMod 3) ^ k = 0 := by
    simpa only [map_pow, hq, map_zero] using e
  have hu : IsUnit (2 : ZMod 3) :=
    ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  obtain ⟨u, hu⟩ := IsUnit.pow k hu
  have hv : u.val = 0 := hu.trans hz
  have he := u.val_inv
  rw [hv, zero_mul] at he
  exact (zero_ne_one : (0 : ZMod 3) ≠ 1) he

theorem cycle_iterate_ne_zero (k : ℕ) : cycleIterate k ≠ 0 := by
  intro h
  have e := congrArg (fun z : S.cycles => (cycleValue z).1) h
  rw [cycle_iterate_coefficient] at e
  have hz : (cycleValue (0 : S.cycles)).1 = 0 := by
    change (S.iCycles.hom (0 : S.cycles)).1 = 0
    simp only [map_zero]
  exact coefficient_two_power_ne_zero k (e.trans hz)

/-- The positive iterate is the original boundary with coefficient 2^k. -/
theorem cycle_iterate_boundary (k : ℕ) :
    cycleIterate (k + 1) = S.toCycles ((2 : R) ^ k) := by
  change (cyclesMap (scalarMap 2) : S.cycles → S.cycles)^[k + 1] originalCycle = _
  rw [Function.iterate_succ_apply']
  change cyclesMap (scalarMap 2) (cycleIterate k) = _
  rw [scalar_two_cycles_boundary, cycle_iterate_coefficient]

theorem cycle_iterate_homology_zero (k : ℕ) :
    S.homologyπ (cycleIterate (k + 1)) = 0 := by
  rw [cycle_iterate_boundary]
  change (S.toCycles ≫ S.homologyπ) ((2 : R) ^ k) = 0
  rw [S.toCycles_comp_homologyπ]

theorem original_projection : S.homologyπ originalCycle = classA := rfl

/-- Native semiconjugacy preserves the actual original homology projection. -/
theorem projection_cycle_iterate (k : ℕ) :
    S.homologyπ (cycleIterate k) =
      (homologyMap (scalarMap 2) : S.homology → S.homology)^[k] classA := by
  have hs : Function.Semiconj (S.homologyπ : S.cycles → S.homology)
      (cyclesMap (scalarMap 2) : S.cycles → S.cycles)
      (homologyMap (scalarMap 2) : S.homology → S.homology) := by
    intro z
    have h := congrArg (fun f : S.cycles ⟶ S.homology => f z)
      (homologyπ_naturality (scalarMap 2))
    change homologyMap (scalarMap 2) (S.homologyπ z) =
      S.homologyπ (cyclesMap (scalarMap 2) z) at h
    exact h.symm
  have h := hs.iterate_right k originalCycle
  change S.homologyπ (cycleIterate k) =
    (homologyMap (scalarMap 2) : S.homology → S.homology)^[k]
      (S.homologyπ originalCycle) at h
  simpa only [original_projection] using h

theorem homology_iterate_succ_zero (k : ℕ) (x : S.homology) :
    (homologyMap (scalarMap 2) : S.homology → S.homology)^[k + 1] x = 0 := by
  simp only [Function.iterate_succ_apply', scalar_two_homology_zero]

/-- Every positive stage is a nonzero original boundary with zero homology class. -/
theorem persistent_boundary_and_zero_homology (k : ℕ) :
    cycleIterate (k + 1) ≠ 0 ∧
      cycleIterate (k + 1) = S.toCycles ((2 : R) ^ k) ∧
      S.homologyπ (cycleIterate (k + 1)) = 0 :=
  ⟨cycle_iterate_ne_zero (k + 1), cycle_iterate_boundary k, cycle_iterate_homology_zero k⟩

theorem no_cycle_iterate_is_zero_function (k : ℕ) :
    (cyclesMap (scalarMap 2) : S.cycles → S.cycles)^[k] ≠ fun _ => 0 := by
  intro h
  have he := congrFun h originalCycle
  exact cycle_iterate_ne_zero k he

theorem initial_class_nonzero : S.homologyπ (cycleIterate 0) ≠ 0 := by
  change S.homologyπ originalCycle ≠ 0
  rw [original_projection]
  exact classA_ne_zero

end MathlibExtTest.ZModSixOriginalCoefficientIterates
