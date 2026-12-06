/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Factorization.NMF
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul

@[expose] public section

set_option autoImplicit false

namespace Cslib.ComputerScience.ExtendedFormulations

/-- A finite system of inequalities and equations whose projection onto the original
coordinates is `P`. The lifted feasible set need not be bounded. -/
structure ExtendedFormulation {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (P : Set (Fin d → K)) where
  auxDim : ℕ
  ineqRows : ℕ
  eqRows : ℕ
  ineqX : Matrix (Fin ineqRows) (Fin d) K
  ineqY : Matrix (Fin ineqRows) (Fin auxDim) K
  ineqRhs : Fin ineqRows → K
  eqX : Matrix (Fin eqRows) (Fin d) K
  eqY : Matrix (Fin eqRows) (Fin auxDim) K
  eqRhs : Fin eqRows → K
  mem_iff (x : Fin d → K) : x ∈ P ↔ ∃ y : Fin auxDim → K,
    ineqX.mulVec x + ineqY.mulVec y ≤ ineqRhs ∧ eqX.mulVec x + eqY.mulVec y = eqRhs

/-- The number of inequalities; equations and auxiliary variables are free. -/
def ExtendedFormulation.size {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {P : Set (Fin d → K)} (F : ExtendedFormulation P) : ℕ :=
  F.ineqRows

/-- The minimum formulation size, with value `⊤` when no formulation exists. -/
noncomputable def extensionComplexity {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (P : Set (Fin d → K)) : ℕ∞ :=
  ⨅ F : ExtendedFormulation P, (F.size : ℕ∞)

/-- The slack of each inequality at each listed point. For real matrices, the existing
`Cslib.MachineLearning.NMF.nonnegRank` applies to this matrix. -/
def slackMatrix {K : Type*} [Field K] {d m n : ℕ}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (v : Fin n → Fin d → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => b i - (A.mulVec (v j)) i

/-- **Extended formulations and extension complexity.** Over a linearly ordered field,
an extended formulation projects the finite system `Ex + Fy ≤ g`, `E'x + F'y = g'` onto `P`.
Its size counts inequalities only. Extension complexity is the minimum size, attained
whenever a formulation exists; `⊤` totalizes the definition for sets without one.
For `P = {x : Ax ≤ b} = convexHull K (Set.range v)`, the slack matrix has entries
`b i - (A.mulVec (v j)) i ≥ 0`. All dimensions may be zero, and no nonemptiness or
full-dimensionality assumption is needed for these definitions.

Sources: M. Yannakakis, "Expressing Combinatorial Optimization Problems by Linear Programs",
Journal of Computer and System Sciences 43(3) (1991), 441–466; S. Fiorini, S. Massar,
S. Pokutta, H. R. Tiwary, and R. de Wolf, "Exponential Lower Bounds for Polytopes in
Combinatorial Optimization", Journal of the ACM 62(2) (2015), Article 17, §§1.1 and 3.
The ordered-field formulation generalizes the sources' real setting. -/
public theorem_wanted extendedFormulations_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} (P : Set (Fin d → K)) :
    (∀ F : ExtendedFormulation P, F.size = F.ineqRows ∧
      ∀ x : Fin d → K, x ∈ P ↔ ∃ y : Fin F.auxDim → K,
        F.ineqX.mulVec x + F.ineqY.mulVec y ≤ F.ineqRhs ∧
        F.eqX.mulVec x + F.eqY.mulVec y = F.eqRhs) ∧
    (∀ r : ℕ, extensionComplexity P ≤ (r : ℕ∞) ↔
      ∃ F : ExtendedFormulation P, F.size ≤ r) ∧
    (Nonempty (ExtendedFormulation P) →
      ∃ F : ExtendedFormulation P, extensionComplexity P = (F.size : ℕ∞)) ∧
    (extensionComplexity P = ⊤ ↔ IsEmpty (ExtendedFormulation P)) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
      (v : Fin n → Fin d → K),
      P = {x | A.mulVec x ≤ b} → P = convexHull K (Set.range v) →
      ∀ (i : Fin m) (j : Fin n),
        slackMatrix A b v i j = b i - (A.mulVec (v j)) i ∧
        0 ≤ slackMatrix A b v i j)

end Cslib.ComputerScience.ExtendedFormulations
