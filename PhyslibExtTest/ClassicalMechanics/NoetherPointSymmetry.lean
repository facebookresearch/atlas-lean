/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.ClassicalMechanics.NoetherPointSymmetry

/-!
# Noether point-symmetry checks

The one-coordinate examples use `q(t) = t`, unit translation, and
`L(t, x, v) = (t + k * x + m) * v + x` with boundary term `F(t, x) = t + k * x`.
The first example has uncorrected charge `t` and corrected charge zero. The second
has a nonzero configuration derivative of `F` and a nonzero corrected charge.
-/

open Set
open WantedExt.Physics (noether_pointSymmetry_charge)

/-- One configuration coordinate. -/
private abbrev Config := Fin 1 → ℝ

/-- Projection onto the sole coordinate. -/
private def coord : Config →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- The trajectory with sole coordinate `t`. -/
private def q : ℝ →L[ℝ] Config :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

/-- Unit translation generator. -/
private def ξ : Config → Config := fun _ => q 1

/-- Fixture Lagrangian with configurable spatial dependence and momentum offset. -/
private def lagrangian (k m t : ℝ) (x v : Config) : ℝ :=
  (t + k * coord x + m) * coord v + coord x

/-- Boundary term of the unit translation. -/
private def boundary (k t : ℝ) (x : Config) : ℝ := t + k * coord x

private theorem deriv_q (t : ℝ) : deriv q t = q 1 :=
  (q.hasFDerivAt (x := t)).hasDerivAt.deriv

private theorem velocityPartial (k m t : ℝ) (x v : Config) :
    fderiv ℝ (lagrangian k m t x) v = (t + k * coord x + m) • coord :=
  ((coord.hasFDerivAt (x := v)).const_mul (t + k * coord x + m) |>.add_const (coord x)).fderiv

private theorem positionPartial (k m t : ℝ) (x v : Config) :
    fderiv ℝ (fun y => lagrangian k m t y v) x = (k * coord v + 1) • coord := by
  have hd := coord.hasFDerivAt (x := x)
  have h : HasFDerivAt (fun y => lagrangian k m t y v) _ x :=
    ((((hd.const_mul k).const_add t).add_const m).mul_const (coord v)).add hd
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem boundarySpace (k t : ℝ) (x : Config) :
    fderiv ℝ (boundary k t) x = k • coord :=
  ((coord.hasFDerivAt (x := x)).const_mul k |>.const_add t).fderiv

private theorem boundaryTime (k t : ℝ) (x : Config) :
    deriv (fun s => boundary k s x) t = 1 :=
  ((hasDerivAt_id t).add_const (k * coord x)).deriv

private theorem fixtureCharge (k m s t : ℝ) :
    fderiv ℝ (lagrangian k m s (q s)) (deriv q s) (ξ (q s)) - boundary k s (q s) =
      fderiv ℝ (lagrangian k m t (q t)) (deriv q t) (ξ (q t)) - boundary k t (q t) := by
  have hL : ContDiff ℝ 2 (fun p : ℝ × Config × Config => lagrangian k m p.1 p.2.1 p.2.2) := by
    unfold lagrangian
    fun_prop
  have hF : ContDiff ℝ 1 (fun p : ℝ × Config => boundary k p.1 p.2) := by
    unfold boundary
    fun_prop
  have hEL (u : ℝ) :
      deriv (fun r => fderiv ℝ (lagrangian k m r (q r)) (deriv q r)) u =
        fderiv ℝ (fun y => lagrangian k m u y (deriv q u)) (q u) := by
    simp only [velocityPartial, positionPartial, deriv_q]
    change deriv (fun r : ℝ => (r + k * r + m) • coord) u = (k * 1 + 1) • coord
    simpa [add_comm] using
      ((((hasDerivAt_id u).add (hasDerivAt_const_mul k)).add_const m).smul_const coord).deriv
  have hSymm (u : ℝ) (x v : Config) :
      fderiv ℝ (fun y => lagrangian k m u y v) x (ξ x) +
          fderiv ℝ (lagrangian k m u x) v (fderiv ℝ ξ x v) =
        deriv (fun r => boundary k r x) u + fderiv ℝ (boundary k u) x v := by
    have hξ : fderiv ℝ ξ x = 0 := fderiv_const_apply _
    rw [positionPartial, velocityPartial, boundaryTime, boundarySpace, hξ]
    simp only [zero_apply, map_zero, add_zero]
    change (k * coord v + 1) * 1 = 1 + k * coord v
    ring
  exact noether_pointSymmetry_charge univ univ ⟨isOpen_univ, ordConnected_univ, univ_nonempty⟩
    isOpen_univ (lagrangian k m) hL.contDiffOn q q.contDiff.contDiffOn (fun _ _ => mem_univ _)
    (fun u _ => hEL u) ξ contDiffOn_const (boundary k) hF.contDiffOn
    (fun u _ x _ v => hSymm u x v) s (mem_univ _) t (mem_univ _)

/-- With `L = t v + x` and `F = t`, the theorem gives charge zero at every time. -/
example (t : ℝ) :
    fderiv ℝ (lagrangian 0 0 t (q t)) (deriv q t) (ξ (q t)) - boundary 0 t (q t) = 0 := by
  calc
    _ = _ - boundary 0 0 (q 0) := fixtureCharge 0 0 t 0
    _ = 0 := by simp [velocityPartial, boundary]

/-- The same fixture without the boundary correction has momentum `t`, not a constant. -/
example (t : ℝ) : fderiv ℝ (lagrangian 0 0 t (q t)) (deriv q t) (ξ (q t)) = t := by
  rw [velocityPartial]
  change (t + 0 * t + 0) * 1 = t
  ring

/-- When `F = t + x`, both partials contribute and the corrected charge is one. -/
example (t : ℝ) :
    fderiv ℝ (lagrangian 1 1 t (q t)) (deriv q t) (ξ (q t)) - boundary 1 t (q t) = 1 := by
  calc
    _ = _ - boundary 1 0 (q 0) := fixtureCharge 1 1 t 0
    _ = 1 := by
      rw [velocityPartial]
      change (0 + 1 * 0 + 1) * 1 - (0 + 1 * 0) = (1 : ℝ)
      norm_num
