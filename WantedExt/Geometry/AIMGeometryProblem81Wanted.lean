/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `AIM-GEOMETRY-0081`
# Universal optimality of the hexagonal lattice `A₂` (AimPL discreteaf 1.1)

AimPL: Discrete geometry and automorphic forms, Section 1, Problem 1.1 (Musin, Cohn),
<http://aimpl.org/discreteaf/1/>: "Prove `A₂` is universally optimal. Or find magic function for
the sphere packing poblem in `ℝ²`."

Universal optimality (Cohn and Kumar, *Universally optimal distribution of points on spheres*,
J. Amer. Math. Soc. 20 (2007); Cohn, Kumar, Miller, Radchenko and Viazovska, Ann. of Math. 196
(2022)): a configuration `C ⊆ ℝ²` of density `1` is universally optimal if for every completely
monotone `f : (0, ∞) → ℝ` its lower `f`-energy
`E_f(C) = liminf_{R → ∞} |C ∩ B_R|⁻¹ ∑_{x ≠ y ∈ C ∩ B_R} f(|x - y|²)` is at most that of every
configuration of density `1`. Energies take values in `[0, ∞]` (completely monotone functions are
nonnegative). `A₂` is the hexagonal lattice scaled to covolume `1`. The alternative request (a
"magic function" for the planar sphere packing problem) is not formalized.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Geometry.AIMGeometryProblem81Wanted

open Filter Topology Metric
open scoped ContDiff

/-- The Euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- `f` is completely monotone on `(0, ∞)`: smooth there with `(-1)^k f^{(k)} ≥ 0` for all `k`. -/
def IsCompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
    ∀ (k : ℕ) (r : ℝ), 0 < r → 0 ≤ (-1) ^ k * iteratedDerivWithin k f (Set.Ioi 0) r

/-- `C ⊆ ℝ²` is locally finite with density `1`: `|C ∩ B_R| / (π R²) → 1`. -/
def HasDensityOne (C : Set E2) : Prop :=
  (∀ R : ℝ, (C ∩ closedBall 0 R).Finite) ∧
    Tendsto (fun R : ℝ => ((C ∩ closedBall 0 R).ncard : ℝ) / (Real.pi * R ^ 2)) atTop (𝓝 1)

/-- The lower `f`-energy `liminf_R |C ∩ B_R|⁻¹ ∑_{x ≠ y ∈ C ∩ B_R} f(|x - y|²)` in `[0, ∞]`. -/
noncomputable def lowerEnergy (f : ℝ → ℝ) (C : Set E2) : ENNReal :=
  liminf (fun R : ℝ => ((C ∩ closedBall 0 R).ncard : ENNReal)⁻¹ *
    ∑' p : {p : E2 × E2 // p.1 ∈ C ∩ closedBall 0 R ∧ p.2 ∈ C ∩ closedBall 0 R ∧ p.1 ≠ p.2},
      ENNReal.ofReal (f (dist p.1.1 p.1.2 ^ 2))) atTop

/-- The hexagonal lattice `A₂` scaled to covolume `1`: spanned by `a (1, 0)` and
`a (1/2, √3/2)` with `a² √3 / 2 = 1`. -/
noncomputable def hexagonalLattice : Set E2 :=
  let a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  {x | ∃ m n : ℤ, x = (m : ℝ) • (a • EuclideanSpace.single 0 1) +
    (n : ℝ) • (a • (EuclideanSpace.single 0 (1 / 2) + EuclideanSpace.single 1 (Real.sqrt 3 / 2)))}

/-- AimPL Discrete geometry and automorphic forms, Problem 1.1: `A₂` is universally optimal: for
every completely monotone `f` and every configuration `C` of density `1`,
`E_f(A₂) ≤ E_f(C)`. -/
def conjecture : Prop :=
  ∀ f : ℝ → ℝ, IsCompletelyMonotone f → ∀ C : Set E2, HasDensityOne C →
    lowerEnergy f hexagonalLattice ≤ lowerEnergy f C

-- Carried source audit `AIM-GEOMETRY-0081` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Lean statement matches the registered target definition for definition; no expert
review yet, but the brief's Lean criterion is met. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: OpenAI, An atomic
certificate for triangular-lattice universal optimality (preprint, Sep 26 2026; family 090),
https://raw.githubusercontent.com/openai/math/main/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf;
Published Lean statement and solution interface for AIMGeometryProblem81,
https://raw.githubusercontent.com/openai/math/main/lean/ComparatorChallenges/TriangularEnergy.lean;
J. Reilly, Comparator and nanoda replay of the openai/math Lean corpus (Zenodo, Oct 2026),
https://zenodo.org/records/23505836; Post-Cutoff family tracker (read 31 Oct 2026),
https://postcutoff.com/science/openai-math/. Moved from
`OpenConjectures/Geometry/AIMGeometryProblem81`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Geometry.AIMGeometryProblem81Wanted
