/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.NuclearReactorPhysics.BareSlabCriticality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the one-group criticality of a bare slab

## i. Overview

The examples apply `WantedExt.Physics.bareSlab_criticality` to a slab of thickness $1$ with
diffusion coefficient $1$ and absorption cross-section $1$. At $k_\infty = 1 + \pi^2$, the
function $x \mapsto 2\cos(\pi x)$ is a flux, vanishing at the faces and nonnegative on the slab.
At $k_\infty = 1$, the flux equation reads $\phi'' = 0$, and a nonnegative solution vanishing at
both faces is identically zero.

## ii. References

M. Ragheb, *One Group Reactor Theory*, lecture notes for NPRE 402 / ME 405 Nuclear Power
Engineering, University of Illinois (2019), Section 7,
https://mragheb.com/NPRE%20402%20ME%20405%20Nuclear%20Power%20Engineering/One%20Group%20Reactor%20Theory.pdf.
-/

@[expose] public section

namespace PhyslibExtTest.NuclearReactorPhysics.BareSlabCriticality

open Real Set WantedExt.Physics

-- At criticality, `2 cos (π x)` vanishes at the faces of the unit slab and is nonnegative on it.
example : 2 * cos (π * (1 / 2) / 1) = 0 ∧
    ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ 2 * cos (π * x / 1) := by
  obtain ⟨-, -, -, -, h₁, h₂, -⟩ := (bareSlab_criticality (a := 1) (D := 1) (sa := 1)
    (kinf := 1 + π ^ 2) one_pos one_pos one_pos (by positivity)).2.2 (by ring) 2 two_pos
  exact ⟨h₁, h₂⟩

-- At `k∞ = 1`, a nonnegative solution of `φ'' = 0` vanishing at both faces is zero.
example (φ : ℝ → ℝ) (hc : ContinuousOn φ (Icc (-1 / 2) (1 / 2)))
    (hd : ContDiffOn ℝ 2 φ (Ioo (-1 / 2) (1 / 2)))
    (hode : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2), deriv (deriv φ) x = 0)
    (hl : φ (-1 / 2) = 0) (hr : φ (1 / 2) = 0) (hnn : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ φ x) :
    ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), φ x = 0 := by
  by_contra! h
  obtain ⟨x, hx, hφx⟩ := h
  have hk := (bareSlab_criticality (a := 1) (D := 1) (sa := 1) (kinf := 1) one_pos one_pos one_pos
    one_pos).1.1 ⟨φ, hc, hd, fun y hy => by rw [hode y hy]; ring, hl, hr, hnn, x, hx, hφx⟩
  nlinarith [Real.pi_pos]

-- Every flux of the slab of thickness `2` at `k∞ = 1 + (π / 2) ^ 2` is a positive multiple of
-- `cos (π x / 2)`.
example (φ : ℝ → ℝ) (hc : ContinuousOn φ (Icc (-2 / 2) (2 / 2)))
    (hd : ContDiffOn ℝ 2 φ (Ioo (-2 / 2) (2 / 2)))
    (hode : ∀ x ∈ Ioo (-2 / 2 : ℝ) (2 / 2),
      1 * deriv (deriv φ) x - 1 * φ x + (1 + (π / 2) ^ 2) * 1 * φ x = 0)
    (hl : φ (-2 / 2) = 0) (hr : φ (2 / 2) = 0) (hnn : ∀ x ∈ Icc (-2 / 2 : ℝ) (2 / 2), 0 ≤ φ x)
    (hne : ∃ x ∈ Icc (-2 / 2 : ℝ) (2 / 2), φ x ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-2 / 2 : ℝ) (2 / 2), φ x = A * cos (π * x / 2) :=
  (bareSlab_criticality (a := 2) (D := 1) (sa := 1) (kinf := 1 + (π / 2) ^ 2) two_pos one_pos
    one_pos (by positivity)).2.1 φ ⟨hc, hd, hode, hl, hr, hnn, hne⟩

end PhyslibExtTest.NuclearReactorPhysics.BareSlabCriticality
