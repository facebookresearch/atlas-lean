/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reaction systems, conservation classes and the matrix `M(x)`

The setting of the degree-theory criterion of Conradi, Feliu, Mincheva and Wiuf (2017) for unique
versus multiple equilibria: a reaction system `ẋ = f(x) = N v(x)` with `n` species and `ℓ`
reactions, its admissibility conditions, a row-reduced conservation matrix `W` with pivots, the
classes `P_c = {x ≥ 0 : W x = c}` and their positive parts, trajectories, dissipativity, the
matrix `M(x)`, and nondegenerate equilibria.

## References

* C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
  multistationarity", PLoS Computational Biology 13 (2017) e1005751, arXiv:1608.03993,
  Supporting Information, condition (22) and Definition 2 (main text: Theorem 1 and Eq. (2));
  numbers are those of the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

open Filter

variable {n ℓ d : ℕ}

/-- A **reaction system**: reactant and product coefficient matrices `α β` and rate functions
`v : ℝ^n → ℝ^ℓ`. -/
structure ReactionSystem (n ℓ : ℕ) where
  /-- Reactant coefficients `α_{ij}`. -/
  α : Matrix (Fin n) (Fin ℓ) ℕ
  /-- Product coefficients `β_{ij}`. -/
  β : Matrix (Fin n) (Fin ℓ) ℕ
  /-- Rate functions. -/
  v : (Fin n → ℝ) → Fin ℓ → ℝ

/-- The stoichiometric matrix `N = β - α`. -/
def ReactionSystem.N (G : ReactionSystem n ℓ) : Matrix (Fin n) (Fin ℓ) ℝ :=
  fun i j => (G.β i j : ℝ) - G.α i j

/-- The species-formation rate `f(x) = N v(x)`. -/
noncomputable def ReactionSystem.f (G : ReactionSystem n ℓ) (x : Fin n → ℝ) : Fin n → ℝ :=
  G.N.mulVec (G.v x)

/-- The rate functions are `C¹`, nonnegative on the nonnegative orthant, and satisfy assumption
(Supporting Information, condition (22)) on the nonnegative orthant: for every `x` with `x_k ≥ 0`
for all `k`, `v_j(x) = 0` whenever `x_i = 0` for some `i` with `α_{ij} > 0`. -/
def ReactionSystem.Admissible (G : ReactionSystem n ℓ) : Prop :=
  ContDiff ℝ 1 G.v ∧ (∀ x, (∀ i, 0 ≤ x i) → ∀ j, 0 ≤ G.v x j) ∧
    ∀ x, (∀ k, 0 ≤ x k) → ∀ j i, x i = 0 → 0 < G.α i j → G.v x j = 0

/-- `W` is a **row-reduced conservation matrix** with pivots `piv`: its rows form a basis of
`im(N)^⊥` (they are linearly independent, annihilate every column of `N`, and every vector
orthogonal to all columns of `N` is a combination of them), `piv` is strictly increasing,
`W k (piv k) = 1`, `W k j = 0` for `j < piv k`, and `W k' (piv k) = 0` for `k' ≠ k`. -/
def IsRowReducedConservation (N : Matrix (Fin n) (Fin ℓ) ℝ) (W : Matrix (Fin d) (Fin n) ℝ)
    (piv : Fin d → Fin n) : Prop :=
  LinearIndependent ℝ (fun k => W k) ∧ W * N = 0 ∧
    (∀ w : Fin n → ℝ, (∀ j, ∑ i, w i * N i j = 0) → w ∈ Submodule.span ℝ (Set.range W)) ∧
    StrictMono piv ∧ (∀ k, W k (piv k) = 1) ∧ (∀ k j, j < piv k → W k j = 0) ∧
    ∀ k k', k' ≠ k → W k' (piv k) = 0

/-- The class `P_c = {x ≥ 0 : W x = c}`. -/
def classSet (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ W.mulVec x = c}

/-- The positive class `P_c^+ = {x > 0 : W x = c}`. -/
def posClassSet (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ W.mulVec x = c}

/-- `y` is a **trajectory** of `ẋ = f(x)` from `x₀`: `y 0 = x₀` and `y` has derivative
`f(y t)` at every `t ≥ 0`. -/
def ReactionSystem.IsTrajectory (G : ReactionSystem n ℓ) (x₀ : Fin n → ℝ) (y : ℝ → Fin n → ℝ) :
    Prop :=
  y 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt y (G.f (y t)) t

/-- The semiflow is **dissipative** (Supporting Information, Definition 2): for every `c` with
`P_c^+ ≠ ∅` there is a compact `K ⊆ P_c` such that every point of `P_c` starts a trajectory, and
every trajectory from a point of `P_c` lies in `K` from some time on. -/
def ReactionSystem.Dissipative (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ c, (posClassSet W c).Nonempty → ∃ K ⊆ classSet W c, IsCompact K ∧
    ∀ x₀ ∈ classSet W c, (∃ y, G.IsTrajectory x₀ y) ∧
      ∀ y, G.IsTrajectory x₀ y → ∀ᶠ t in atTop, y t ∈ K

open Classical in
/-- The matrix `M(x)`: the Jacobian of `φ_c`, i.e. row `i` is the derivative of `f_i` at `x` for
`i` not a pivot, and row `piv k` is row `k` of `W`. -/
noncomputable def ReactionSystem.M (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ)
    (piv : Fin d → Fin n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if h : ∃ k, piv k = i then W h.choose j
    else fderiv ℝ G.f x (Pi.single j 1) i

/-- The equilibrium `x` is **nondegenerate**: no nonzero vector in `im(N)` is in the kernel of the
Jacobian of `f` at `x`. -/
def ReactionSystem.Nondegenerate (G : ReactionSystem n ℓ) (x : Fin n → ℝ) : Prop :=
  ∀ u : Fin ℓ → ℝ, fderiv ℝ G.f x (G.N.mulVec u) = 0 → G.N.mulVec u = 0

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
