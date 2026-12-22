/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Changing symmetry frames for equivariant discrete-time systems

A frame acts simultaneously on the state and the current input. Equivariance
allows a moving-frame recurrence to use only the relative increment between
consecutive frames. Reframing a run changes the increment by multiplication
on both sides, including when the group is not commutative. Arbitrary
increments can be integrated from a specified initial frame.
-/

public section

namespace ControlTheory

variable {G X U : Type*}

/-- Integrate left frame increments from the given initial frame. -/
@[expose] def frameFromIncrements [Mul G] (g₀ : G) (increment : ℕ → G) : ℕ → G
  | 0 => g₀
  | n + 1 => increment n * frameFromIncrements g₀ increment n

/-- The consecutive relative increment of the integrated frame is the original one. -/
theorem frameFromIncrements_relative [Group G] (g₀ : G) (increment : ℕ → G) (n : ℕ) :
    frameFromIncrements g₀ increment (n + 1) * (frameFromIncrements g₀ increment n)⁻¹ =
      increment n := by
  simp [frameFromIncrements, mul_assoc]

/-- A frame is recovered from its initial value and its consecutive increments. -/
theorem frameFromIncrements_eq [Group G] (frame : ℕ → G) (n : ℕ) :
    frameFromIncrements (frame 0) (fun k ↦ frame (k + 1) * (frame k)⁻¹) n = frame n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [frameFromIncrements, ih, mul_assoc]

/-- Evolve with the given input, then apply that step's relative frame increment. -/
@[expose] def relativeSymmetryRun [SMul G X] (S : Cslib.FLTS X U) (increment : ℕ → G)
    (x₀ : X) (input : ℕ → U) : ℕ → X
  | 0 => x₀
  | n + 1 => increment n • S.tr (relativeSymmetryRun S increment x₀ input n) (input n)

/-- With identity increments, the relative run is the ordinary trajectory. -/
theorem relativeSymmetryRun_one [Monoid G] [MulAction G X] (S : Cslib.FLTS X U)
    (x₀ : X) (input : ℕ → U) (n : ℕ) :
    relativeSymmetryRun S (fun _ ↦ (1 : G)) x₀ input n = trajectory S x₀ input n := by
  induction n with
  | zero => exact (trajectory_zero S x₀ input).symm
  | succ n ih => simp only [relativeSymmetryRun, one_smul, ih, trajectory_succ]

/-- Applying the same symmetry to state and input commutes with one plant step. -/
@[expose] def StepEquivariant (G : Type*) [SMul G X] [SMul G U] (S : Cslib.FLTS X U) : Prop :=
  ∀ (g : G) (x : X) (u : U), S.tr (g • x) (g • u) = g • S.tr x u

/-- Under a time-dependent frame change `h`, the new increment is
`h (n + 1) * increment n * (h n)⁻¹`; the input uses the current frame. -/
theorem relativeSymmetryRun_reframe [Group G] [MulAction G X] [MulAction G U]
    (S : Cslib.FLTS X U) (hS : StepEquivariant G S) (h increment : ℕ → G)
    (x₀ : X) (input : ℕ → U) (n : ℕ) :
    relativeSymmetryRun S (fun k ↦ h (k + 1) * increment k * (h k)⁻¹)
      (h 0 • x₀) (fun k ↦ h k • input k) n = h n • relativeSymmetryRun S increment x₀ input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [relativeSymmetryRun] at ⊢
    rw [ih, hS]
    rw [← mul_smul, mul_assoc (h (n + 1) * increment n), inv_mul_cancel, mul_one, mul_smul]

/-- Encoding an ordinary trajectory in moving symmetry frames yields the run
with precisely the consecutive relative increments and framed inputs. -/
theorem relativeSymmetryRun_eq_framed_trajectory [Group G] [MulAction G X] [MulAction G U]
    (S : Cslib.FLTS X U) (hS : StepEquivariant G S) (frame : ℕ → G)
    (x₀ : X) (input : ℕ → U) (n : ℕ) :
    relativeSymmetryRun S (fun k ↦ frame (k + 1) * (frame k)⁻¹)
      (frame 0 • x₀) (fun k ↦ frame k • input k) n = frame n • trajectory S x₀ input n := by
  simpa only [mul_one, relativeSymmetryRun_one] using
    relativeSymmetryRun_reframe S hS frame (fun _ ↦ (1 : G)) x₀ input n

end ControlTheory
