/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SymbolicDynamics.CellularAutomatonOnSubshifts
import Mathlib.GroupTheory.Perm.Fin

namespace MathlibExt.Dynamics.SymbolicDynamics

open _root_.SymbolicDynamics.FullShift

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private abbrev P := Equiv.Perm (Fin 3)

-- The right-translate and left-translate of this configuration differ at `g`.
private def g : P := Equiv.swap 0 1
private def s : P := Equiv.swap 1 2
private def x : P → Bool := fun p => decide (p 0 = g (s 0))

example : x (g * s) = true ∧ x (s * g) = false := by decide

example : IsMemorySet
    (fun y : (mulFullShift Bool P).carrier =>
      (⟨fun p => y.val (p * s), Set.mem_univ _⟩ : (mulFullShift Bool P).carrier)) {s, 1} := by
  -- The enlarged rule reads `s` and ignores the additional cell.
  exact isMemorySet_of_localRule (fun q => q ⟨s, by simp⟩) (fun _ _ => rfl)

example : IsMemorySet (id : (mulFullShift Bool P).carrier → (mulFullShift Bool P).carrier) {1} :=
  isMemorySet_of_localRule (fun q => q ⟨1, by simp⟩) (by simp)

example : IsMemorySet (fun _ : (mulFullShift Bool P).carrier =>
    (⟨fun _ => false, Set.mem_univ _⟩ : (mulFullShift Bool P).carrier)) ∅ :=
  isMemorySet_of_localRule (fun _ => false) (fun _ _ => rfl)

private abbrev step : Multiplicative ℤ := Multiplicative.ofAdd 1

private def goldenMean : MulSubshift Bool (Multiplicative ℤ) where
  carrier := {y | ∀ j, ¬(y j = true ∧ y (j * step) = true)}
  isClosed := by
    suffices h : IsClosed (⋂ j : Multiplicative ℤ,
        (fun y : Multiplicative ℤ → Bool => (y j, y (j * step))) ⁻¹'
          ({(true, true)} : Set (Bool × Bool))ᶜ) by
      convert h using 1
      ext y
      simp
    exact isClosed_iInter fun j => (isClosed_discrete _).preimage
      ((continuous_apply j).prodMk (continuous_apply (j * step)))
  mapsTo := by
    intro j y hy i
    simpa only [mulShift_apply, mul_assoc] using hy (j * i)

private def elementaryRule (r : ℕ) (a b c : Bool) : Bool :=
  r.testBit (4 * a.toNat + 2 * b.toNat + c.toNat)

-- The full-shift rules already disagree on the three-cell window `011`.
example : elementaryRule 153 false true true ≠ elementaryRule 17 false true true := by decide

-- On the golden mean subshift the middle and right cells are never both `true`.
private theorem rules_agree (y : goldenMean.carrier) (j : Multiplicative ℤ) :
    elementaryRule 153 (y.val (j * step⁻¹)) (y.val j) (y.val (j * step)) =
    elementaryRule 17 (y.val (j * step⁻¹)) (y.val j) (y.val (j * step)) := by
  have hy := y.property j
  cases hj : y.val (j * step⁻¹) <;> cases h₀ : y.val j <;> cases h₁ : y.val (j * step) <;>
    simp_all [elementaryRule, Bool.toNat, Nat.testBit]

private def onGoldenMean (r : ℕ) (y : goldenMean.carrier) :
    (mulFullShift Bool (Multiplicative ℤ)).carrier :=
  ⟨fun j => elementaryRule r (y.val (j * step⁻¹)) (y.val j) (y.val (j * step)), Set.mem_univ _⟩

example : onGoldenMean 153 = onGoldenMean 17 := by
  funext y
  exact Subtype.ext (funext (rules_agree y))

example (r : ℕ) : IsMemorySet (onGoldenMean r) {step⁻¹, 1, step} := by
  apply isMemorySet_of_localRule (fun q =>
    elementaryRule r (q ⟨step⁻¹, by simp⟩) (q ⟨1, by simp⟩) (q ⟨step, by simp⟩))
  intro y j
  simp [onGoldenMean]

-- Client check: a rule on the proper subshift gives a full-shift extension.
example : ∃ F : (mulFullShift Bool (Multiplicative ℤ)).carrier →
    (mulFullShift Bool (Multiplicative ℤ)).carrier,
    IsCellularAutomaton F ∧ ∀ y : goldenMean.carrier,
      (F ⟨y.val, Set.mem_univ _⟩).val = (onGoldenMean 17 y).val := by
  apply (isCellularAutomaton_iff_exists_fullShift_extension _).mp
  refine (isMemorySet_of_localRule (S := {step⁻¹, 1, step}) (fun q =>
    elementaryRule 17 (q ⟨step⁻¹, by simp⟩) (q ⟨1, by simp⟩) (q ⟨step, by simp⟩)) ?_).isCellularAutomaton
  intro y j
  simp [onGoldenMean]

end MathlibExt.Dynamics.SymbolicDynamics
