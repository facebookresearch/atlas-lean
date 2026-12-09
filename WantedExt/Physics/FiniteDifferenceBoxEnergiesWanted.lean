/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.Quantum.OneDimensionalModels
public import PhyslibExt.Chemistry.VariationalPerturbationHuckel
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Finite-difference energies of a particle in a box -/

open Filter Topology
open Chemistry.Quantum.OneDimensionalModels
open PhyslibExt.Chemistry.VariationalPerturbationHuckel

namespace WantedExt.Physics

/-- For positive mass `m`, length `L` and reduced Planck constant `ħ`, the Dirichlet
second-difference Hamiltonian on `N ≥ 1` interior points, with spacing `h N = L / (N + 1)`,
is the Hückel path matrix with `α = ħ ^ 2 / (m * h N ^ 2)` and
`β = -(ħ ^ 2 / (2 * m * h N ^ 2))`. Coordinate `j : Fin N` represents interior point `j.val + 1`.
For each `1 ≤ k ≤ N`, the vector with coordinate `sin(k * (j.val + 1) * π / (N + 1))` at
`j : Fin N` is a nonzero eigenvector with energy
`E N k = (ħ ^ 2 / (2 * m)) * (4 / h N ^ 2) * sin (k * π / (2 * (N + 1))) ^ 2`.
These `N` energies are distinct and exhaust the eigenvalues. Each is positive and strictly
below `boxEnergy k L m ħ`, with relative error at most `(k * π) ^ 2 / (12 * (N + 1) ^ 2)`.
For every fixed positive `k`, `E N k` tends to `boxEnergy k L m ħ` as `N` tends to infinity.
Positivity of `ħ` is assumed although the page only states `m, L > 0`: at `ħ = 0` both the
discrete and the exact energies vanish, so `0 < E` would be false.

Sources: G. Strang, MIT OpenCourseWare, 18.085 Computational Science and Engineering I,
Fall 2008, Lecture 26 transcript (sine eigenvectors of the second-difference matrix);
University of Oxford, Department of Physics, Physics Practical Course, CO22,
Schrödinger's equation (second-year computing practical). -/
public theorem_wanted finiteDifferenceBox_energies (m L ħ : ℝ)
    (hm : 0 < m) (hL : 0 < L) (hħ : 0 < ħ) :
    let h : ℕ → ℝ := fun N => L / ((N : ℝ) + 1)
    let H : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ := fun N =>
      huckelMatrix (ħ ^ 2 / (m * h N ^ 2)) (-(ħ ^ 2 / (2 * m * h N ^ 2)))
        (SimpleGraph.pathGraph N)
    let u : (N : ℕ) → ℕ → Fin N → ℝ := fun N k j =>
      Real.sin ((k * (j.val + 1) : ℕ) * Real.pi / ((N : ℝ) + 1))
    let E : ℕ → ℕ → ℝ := fun N k =>
      ħ ^ 2 / (2 * m) * (4 / h N ^ 2) *
        Real.sin ((k : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ^ 2
    (∀ N : ℕ, 1 ≤ N →
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        Module.End.HasEigenvector (H N).toLin' (E N k) (u N k)) ∧
      (∀ k l : ℕ, 1 ≤ k → k ≤ N → 1 ≤ l → l ≤ N → k ≠ l → E N k ≠ E N l) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (H N).toLin' μ ↔
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ μ = E N k) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ N → 0 < E N k ∧ E N k < boxEnergy k L m ħ) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ N →
        1 - E N k / boxEnergy k L m ħ ≤
          ((k : ℝ) * Real.pi) ^ 2 / (12 * ((N : ℝ) + 1) ^ 2))) ∧
    ∀ k : ℕ, 1 ≤ k → Tendsto (fun N => E N k) atTop (𝓝 (boxEnergy k L m ħ))

end WantedExt.Physics
