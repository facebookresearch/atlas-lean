/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

open scoped BigOperators Topology

namespace WantedExt.Physics

/-- On a periodic ring of `N ≥ 3` spin-half sites, the Hamiltonian
`H = -(A / 2) ∑ n, σₙ · σₙ₊₁` has polarized energy `Eg = -N * A / 2`.
The Pauli matrices are the prerequisite spin-half matrices evaluated at `hbar = 2`.
The tensor product is represented in its orthonormal computational basis by the complex
Euclidean space on configurations `ZMod N → Fin 2`, with `0` spin up and `1` spin down.

The polarized product state is an eigenvector. The one-flip product states span an invariant
subspace, with site energy `Eg + 2 * A` and nearest-neighbour hopping term `-A`.
For every integer `q`, the normalized wave at `k = 2 * pi * q / N` is an eigenvector of energy
`Eg + 2 * A * (1 - cos k)`. Representatives `q = 0, ..., N - 1` give `N` distinct vectors
forming an orthonormal basis of the one-flip span. If `A > 0`, `Eg` is the least eigenvalue of
the full Hamiltonian and the one-magnon energies belong to `[Eg, Eg + 4 * A]`.
The quadratic refinement is the punctured limit of the dispersion function as real `k → 0`;
the allowed momenta for a fixed finite ring are discrete.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Section 15-1, especially Eq. (15.6) and the spin-wave
dispersion, https://www.feynmanlectures.caltech.edu/III_15.html#Ch15-S1.
The source treats an infinite chain with the ground energy shifted to zero; this statement
uses periodic ends and restores the ground energy. -/
public theorem_wanted one_magnon_states (N : ℕ) (hN : 3 ≤ N) (A : ℝ) :
    letI : NeZero N := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
    letI : DecidableEq (ZMod N → Fin 2) := Classical.decEq _
    let Config := ZMod N → Fin 2
    let SpinSpace := EuclideanSpace ℂ Config
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod N → Matrix Config Config ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    let H : SpinSpace →ₗ[ℂ] SpinSpace :=
      Matrix.toEuclideanLin
        ((-(A : ℂ) / 2) • ∑ n : ZMod N, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
    let polarized : SpinSpace := EuclideanSpace.single (fun _ => 0) 1
    let flip : ZMod N → SpinSpace :=
      fun m => EuclideanSpace.single (fun n => if n = m then 1 else 0) 1
    let W : Submodule ℂ SpinSpace := Submodule.span ℂ (Set.range flip)
    let Eg : ℝ := -(N : ℝ) * A / 2
    let energy : ℝ → ℝ := fun k => Eg + 2 * A * (1 - Real.cos k)
    let wave : ℝ → SpinSpace := fun k =>
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
        ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m
    let momentum : ZMod N → ℝ := fun q => 2 * Real.pi * (q.val : ℝ) / (N : ℝ)
    polarized ≠ 0 ∧ H polarized = (Eg : ℂ) • polarized ∧
    (∀ m : ZMod N,
      H (flip m) = ((Eg + 2 * A : ℝ) : ℂ) • flip m -
        (A : ℂ) • (flip (m + 1) + flip (m - 1))) ∧
    (∀ v ∈ W, H v ∈ W) ∧
    (∀ q : ℤ, let k := 2 * Real.pi * (q : ℝ) / (N : ℝ)
      wave k ≠ 0 ∧ H (wave k) = (energy k : ℂ) • wave k) ∧
    (Orthonormal ℂ (fun q : ZMod N => wave (momentum q)) ∧
      Submodule.span ℂ (Set.range (fun q : ZMod N => wave (momentum q))) = W ∧
      Function.Injective (fun q : ZMod N => wave (momentum q)) ∧
      Fintype.card (ZMod N) = N) ∧
    (0 < A →
      IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} Eg ∧
      (∀ k : ℝ, Eg ≤ energy k ∧ energy k ≤ Eg + 4 * A) ∧
      Filter.Tendsto (fun k : ℝ => 2 * A * (1 - Real.cos k) / k ^ 2)
        (𝓝[≠] 0) (𝓝 A))

end WantedExt.Physics
