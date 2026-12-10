/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Hexagonal-lattice resonant-triad amplitude equations -/

@[expose] public section

namespace WantedExt.Biology.HexagonalLatticeWanted

noncomputable def vectorField (μ γ g₁ g₂ : ℝ) (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => μ • A j + γ • (star (A (j + 1)) * star (A (j + 2))) -
    (g₁ * ‖A j‖ ^ 2 + g₂ * (‖A (j + 1)‖ ^ 2 + ‖A (j + 2)‖ ^ 2)) • A j

def IsSolution (μ γ g₁ g₂ : ℝ) (A : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ t j, HasDerivAt (fun s => A s j) (vectorField μ γ g₁ g₂ (A t) j) t

def IsStripe (A : Fin 3 → ℂ) : Prop :=
  ∃ j, 0 < ‖A j‖ ∧ ∀ l, l ≠ j → A l = 0

def IsHexagon (A : Fin 3 → ℂ) : Prop :=
  (∃ R : ℝ, 0 < R ∧ ∀ j, ‖A j‖ = R) ∧
    (Complex.arg (A 0 * A 1 * A 2) = 0 ∨
      Complex.arg (A 0 * A 1 * A 2) = Real.pi)

/-- Rotation through one sixth of a turn on the six modes `±k₁, ±k₂, ±k₃`: it sends the
amplitudes `(A 0, A 1, A 2)` to `(star (A 1), star (A 2), star (A 0))`. -/
def rotation (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![star (A 1), star (A 2), star (A 0)]

/-- Reflection fixing the first wavevector and exchanging the other two: it sends the
amplitudes `(A 0, A 1, A 2)` to `(A 0, A 2, A 1)`. -/
def reflection (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![A 0, A 2, A 1]

def dihedralAction (d : DihedralGroup 6) (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  match d with
  | .r n => (rotation^[n.val]) A
  | .sr n => reflection ((rotation^[n.val]) A)

/-- The phase action of `(u, v)`: it multiplies the amplitudes `A 0`, `A 1` and `A 2` by
`u`, `v` and `(u * v)⁻¹`. -/
noncomputable def phaseAction (u v : Circle) (A : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(u : ℂ) * A 0, (v : ℂ) * A 1, ((u * v)⁻¹ : Circle) * A 2]

end WantedExt.Biology.HexagonalLatticeWanted
