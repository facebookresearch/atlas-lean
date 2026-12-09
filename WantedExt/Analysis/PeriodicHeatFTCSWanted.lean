/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Periodic FTCS discretization of the one-dimensional heat equation
-/

@[expose] public section

namespace MathlibExt.Analysis.PeriodicHeatFTCSWanted

open scoped BigOperators Matrix

/-- For a natural number $N$, the spatial step is $\Delta x=2\pi/N$, with division in $\mathbb R$
total at zero. -/
noncomputable def spatialStep (N : ℕ) : ℝ := 2 * Real.pi / N

/-- For $j\in\mathbb Z/N\mathbb Z$, the grid point is the class of $j.\mathrm{val}\,\Delta x$ in
$\mathbb R/(2\pi\mathbb Z)$, where $\Delta x=2\pi/N$ uses total real division and, for positive $N$,
$j.\mathrm{val}$ is the representative in $\{0,\ldots,N-1\}$. -/
noncomputable def gridPoint (N : ℕ) (j : ZMod N) : AddCircle (2 * Real.pi) :=
  ↑((j.val : ℝ) * spatialStep N)

/-- With row and column indices $i,j\in\mathbb Z/N\mathbb Z$, the real matrix has entry
$D_{ij}=\mathbf 1_{i-j=1}-2\mathbf 1_{i-j=0}+\mathbf 1_{i-j=-1}$. The indicators are added even when
their residues coincide. -/
def secondDifferenceMatrix (N : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.circulant (fun j =>
    (if j = 1 then 1 else 0) - (if j = 0 then 2 else 0) +
      (if j = -1 then 1 else 0))

/-- The real FTCS update matrix `I + r D₂`. -/
def updateMatrix (N : ℕ) (r : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  1 + r • secondDifferenceMatrix N

/-- For $N>0$ and $v:\mathbb Z/N\mathbb Z\to\mathbb C$, the weighted discrete ℓ² norm is
$\left(\Delta x\sum_{j\in\mathbb Z/N\mathbb Z}|v_j|^2\right)^{1/2}$, where $\Delta x=2\pi/N$. -/
noncomputable def discreteL2Norm (N : ℕ) [NeZero N] (v : ZMod N → ℂ) : ℝ :=
  Real.sqrt (spatialStep N * ∑ j, ‖v j‖ ^ 2)

/-- The forward-time central-space scheme for `u_t = u_xx` on the `2π`-periodic
circle: with `N ≥ 2`, spatial spacing `Δx = 2π / N`, a positive time step `Δt`
and mesh ratio `r = Δt / Δx² > 0`, arbitrary complex initial grid values admit
an evolution satisfying both three-point stencil formulas and the update
`uⁿ⁺¹ = Sᵣ uⁿ`. Here `Sᵣ = I + r D₂` is real symmetric and circulant, and `D₂`
acts by the periodic second difference. Grid positions are taken modulo `2π`.
The supremum norm of a grid vector is the maximum of its component magnitudes.

Sources: R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial
Differential Equations*, SIAM, 2007, §9.1, pp. 183–184,
https://doi.org/10.1137/1.9780898717839; J. C. Strikwerda, *Finite Difference
Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004, §6.3,
pp. 139–142, https://doi.org/10.1137/1.9780898717938. -/
theorem_wanted periodic_heat_ftcs (N : ℕ) (hN : 2 ≤ N)
    (Δt r : ℝ) (hΔt : 0 < Δt) (hr : 0 < r)
    (hRatio : r = Δt / spatialStep N ^ 2) (u₀ : ZMod N → ℂ) :
    letI : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hN)⟩
    (∀ k : ℤ, gridPoint N (k : ZMod N) =
      (↑((k : ℝ) * spatialStep N) : AddCircle (2 * Real.pi))) ∧
    (∀ (v : ZMod N → ℂ) (j : ZMod N),
      ((secondDifferenceMatrix N).map (fun a : ℝ => (a : ℂ)) *ᵥ v) j =
        v (j + 1) - 2 * v j + v (j - 1)) ∧
    (updateMatrix N r).IsSymm ∧
    (∃ c : ZMod N → ℝ, updateMatrix N r = Matrix.circulant c) ∧
    (∀ v : ZMod N → ℂ, ∃ j : ZMod N,
      ‖v‖ = ‖v j‖ ∧ ∀ k : ZMod N, ‖v k‖ ≤ ‖v‖) ∧
    ∃ u : ℕ → ZMod N → ℂ, u 0 = u₀ ∧
      (∀ (n : ℕ) (j : ZMod N),
        u (n + 1) j = u n j + (r : ℂ) *
          (u n (j + 1) - 2 * u n j + u n (j - 1))) ∧
      (∀ (n : ℕ) (j : ZMod N),
        u (n + 1) j = (r : ℂ) * u n (j - 1) +
          (1 - 2 * (r : ℂ)) * u n j + (r : ℂ) * u n (j + 1)) ∧
      (∀ n : ℕ, u (n + 1) =
        (updateMatrix N r).map (fun a : ℝ => (a : ℂ)) *ᵥ u n)

end MathlibExt.Analysis.PeriodicHeatFTCSWanted
