/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FinsuppShift
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMittagLeffler
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual non-ML top coefficients for the native Milnor amplitude obstruction

The coefficient world is F2 and the original tower is prepend-zero shift
on finitely supported vectors. Its actual nonzero R1lim coefficient class
is retained from the public finite-support proof.

The original restriction to zero is the corresponding shift power. Its
range contains the matching shifted first-basis vector, while the next
range has zero in that coordinate. Native range stabilization would
contradict that original coordinate. Thus this actual top tower is
non-Mittag-Leffler, without an assumed obstruction or failure statement.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite LinearMap.SequentialFinsupp

namespace SequentialMilnorAmplitudeFinsuppData

abbrev k := ZMod 2
abbrev V := ℕ →₀ k
abbrev T : V →ₗ[k] V := vectorShift (R := k)
abbrev A := FinsuppShift.shiftTower (R := k) (M := k)
abbrev basis := FinsuppShift.rightDerivedBasis (R := k) (1 : k)

theorem basis_ne_zero : basis ≠ 0 := FinsuppShift.rightDerivedBasis_ne_zero 1 one_ne_zero

def zeroArrow (n : ℕ) : op n ⟶ op 0 := (homOfLE (Nat.zero_le n)).op

theorem restriction_zero (n : ℕ) : A.map (zeroArrow n) = ModuleCat.ofHom (T ^ n) := by
  induction n with
  | zero =>
    have hz : zeroArrow 0 = 𝟙 (op 0) := Subsingleton.elim _ _
    rw [hz, A.map_id]
    rfl
  | succ n ih =>
    have hc : zeroArrow (n + 1) = (homOfLE (Nat.le_succ n)).op ≫ zeroArrow n := Subsingleton.elim _ _
    rw [hc, A.map_comp, LinearEndomorphismTower.tower_transition, ih]
    ext v
    simp only [pow_succ, LinearMap.mul_apply]
    rfl

theorem shiftPower_zero_below (r : ℕ) (v : V) (i : ℕ) (hi : i < r) : (T ^ r) v i = 0 := by
  induction r generalizing i v with
  | zero => omega
  | succ r ih =>
    rw [pow_succ']
    change vectorShift (R := k) ((T ^ r) v) i = 0
    cases i with
    | zero => exact vectorShift_zero _
    | succ i =>
      rw [vectorShift_succ]
      exact ih (v := v) (i := i) (by omega)

theorem shiftPower_basis (r : ℕ) : (T ^ r) (firstBasisVector (1 : k)) r = 1 := by
  induction r with
  | zero => simp only [pow_zero, LinearMap.one_apply, firstBasisVector, Finsupp.single_eq_same]
  | succ r ih =>
    rw [pow_succ']
    change vectorShift (R := k) ((T ^ r) (firstBasisVector (1 : k))) (r + 1) = 1
    rw [vectorShift_succ]
    exact ih

/-- The actual range sequence into zero is strictly decreasing at every
possible chosen stabilization stage. -/
theorem not_MittagLeffler : ¬ A.IsSequentialMittagLeffler := by
  intro h
  rw [Functor.isSequentialMittagLeffler_iff_range_stabilizes] at h
  obtain ⟨m, h0m, hm⟩ := h 0
  have heq := hm (m + 1) (Nat.le_succ m)
  have hx : (T ^ m) (firstBasisVector (1 : k)) ∈ Set.range
      ((A ⋙ forget (ModuleCat k)).map (homOfLE h0m).op) := by
    refine ⟨firstBasisVector (1 : k), ?_⟩
    change (A.map (zeroArrow m)).hom (firstBasisVector (1 : k)) = _
    rw [restriction_zero]
    rfl
  rw [← heq] at hx
  obtain ⟨v, hv⟩ := hx
  change (A.map (zeroArrow (m + 1))).hom v = _ at hv
  rw [restriction_zero] at hv
  have hc := congrArg (fun w : V => w m) hv
  rw [shiftPower_zero_below (m + 1) v m (by omega), shiftPower_basis] at hc
  exact one_ne_zero hc.symm

end SequentialMilnorAmplitudeFinsuppData
