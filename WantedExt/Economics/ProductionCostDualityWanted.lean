/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic

/-!
# Production–cost duality and the nonsubstitution theorem

Statements of Shephard's production–cost duality theorem and Samuelson's nonsubstitution
theorem, with regular input requirement correspondences, cost functions and cost
correspondences, and open Leontief technologies.
-/

@[expose] public section

namespace WantedExt.Economics.ProductionCostDualityWanted

/-- The nonnegative orthant `ℝᵏ₊ = {x | ∀ i, 0 ≤ x i}`.

Source: W. E. Diewert, Duality approaches to microeconomic theory (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def nonnegOrthant (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- The strictly positive orthant `ℝᵏ₊₊ = {w | ∀ i, 0 < w i}` of input prices.

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def positiveOrthant (k : ℕ) : Set (Fin k → ℝ) := {w | ∀ i, 0 < w i}

/-- An input requirement correspondence `L` on `Y` is regular: for all `y ∈ Y`, `L y ⊆ ℝⁿ₊`
is nonempty, closed and convex, and has free disposal (`x ∈ L y` and `x ≤ x'` give
`x' ∈ L y`); and for `y, y' ∈ Y` with `y ≤ y'`, `L y' ⊆ L y` (nestedness).

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def IsRegularInputRequirement {n m : ℕ} (Y : Set (Fin m → ℝ))
    (L : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  (∀ y ∈ Y, L y ⊆ nonnegOrthant n ∧ (L y).Nonempty ∧ IsClosed (L y) ∧ Convex ℝ (L y) ∧
    ∀ x ∈ L y, ∀ x' : Fin n → ℝ, x ≤ x' → x' ∈ L y) ∧
  ∀ y ∈ Y, ∀ y' ∈ Y, y ≤ y' → L y' ⊆ L y

/-- The cost function `C(y, w) = inf {∑ i, w i * x i | x ∈ L y}`; for regular `L` on `Y`, it
is a minimum at every `y ∈ Y` and `w ∈ ℝⁿ₊₊`.

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
noncomputable def costFunction {n m : ℕ} (L : (Fin m → ℝ) → Set (Fin n → ℝ))
    (y : Fin m → ℝ) (w : Fin n → ℝ) : ℝ :=
  sInf ((fun x => ∑ i, w i * x i) '' L y)

/-- The cost correspondence `X°(y, w) = {x ∈ L y | ∑ i, w i * x i = C(y, w)}` of
cost-minimizing input vectors, read at `y ∈ Y` and `w ∈ ℝⁿ₊₊`.

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def costCorrespondence {n m : ℕ} (L : (Fin m → ℝ) → Set (Fin n → ℝ)) (y : Fin m → ℝ)
    (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ L y ∧ ∑ i, w i * x i = costFunction L y w}

/-- The input requirement sets recovered from a function `c`:
`L^c(y) = {x ∈ ℝⁿ₊ | ∀ w ∈ ℝⁿ₊₊, c y w ≤ ∑ i, w i * x i}`.

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def recoveredInputSet {n m : ℕ} (c : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (y : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | x ∈ nonnegOrthant n ∧ ∀ w ∈ positiveOrthant n, c y w ≤ ∑ i, w i * x i}

/-- The superdifferential of `g` at `w` relative to `ℝⁿ₊₊`:
`{x | ∀ w' ∈ ℝⁿ₊₊, g w' ≤ g w + ∑ i, x i * (w' i - w i)}`.

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def superdifferential {n : ℕ} (g : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ w' ∈ positiveOrthant n, g w' ≤ g w + ∑ i, x i * (w' i - w i)}

/-- The admissible cost functions on `Y × ℝⁿ₊₊`: `c y w ≥ 0`, each `c y` nondecreasing,
positively homogeneous of degree one and concave on `ℝⁿ₊₊`, and each `c · w` nondecreasing
on `Y`.

Source: W. E. Diewert (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
def IsCostFunctionCandidate {n m : ℕ} (Y : Set (Fin m → ℝ))
    (c : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ y ∈ Y, (∀ w ∈ positiveOrthant n, 0 ≤ c y w) ∧ MonotoneOn (c y) (positiveOrthant n) ∧
    (∀ w ∈ positiveOrthant n, ∀ t : ℝ, 0 < t → c y (fun i => t * w i) = t * c y w) ∧
    ConcaveOn ℝ (positiveOrthant n) (c y)) ∧
  ∀ w ∈ positiveOrthant n, MonotoneOn (fun y => c y w) Y

/-- **Shephard's production–cost duality theorem.** Let `L` be a regular input requirement
correspondence on `Y ⊆ ℝᵐ₊` with cost function `C` and cost correspondence `X°`. Then
(1) each `C(y, ·)` is nonnegative, nondecreasing, positively homogeneous of degree one,
concave and continuous on `ℝⁿ₊₊`, and each `C(·, w)` is nondecreasing on `Y`;
(2) `L y = {x ∈ ℝⁿ₊ | ∀ w ∈ ℝⁿ₊₊, C(y, w) ≤ ∑ i, w i * x i}`;
(3) for every `c` with the properties in (1), `L^c` is a regular input requirement
correspondence with cost function `c`, and it is the only one;
(4) `X°(y, w)` is the superdifferential of `C(y, ·)` at `w`, and equals `{∇_w C(y, w)}`
when `C(y, ·)` is differentiable at `w`.

Sources: R. W. Shephard, Theory of Cost and Production Functions, Princeton University
Press (1970); W. E. Diewert, Duality approaches to microeconomic theory, Handbook of
Mathematical Economics 2, ch. 12 (1982),
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4). -/
theorem_wanted shephard_production_cost_duality {n m : ℕ} (Y : Set (Fin m → ℝ))
    (hY : Y ⊆ nonnegOrthant m) (L : (Fin m → ℝ) → Set (Fin n → ℝ))
    (hL : IsRegularInputRequirement Y L) :
    (IsCostFunctionCandidate Y (costFunction L) ∧
      ∀ y ∈ Y, ContinuousOn (costFunction L y) (positiveOrthant n)) ∧
    (∀ y ∈ Y, L y = recoveredInputSet (costFunction L) y) ∧
    (∀ c : (Fin m → ℝ) → (Fin n → ℝ) → ℝ, IsCostFunctionCandidate Y c →
      IsRegularInputRequirement Y (recoveredInputSet c) ∧
      (∀ y ∈ Y, ∀ w ∈ positiveOrthant n, costFunction (recoveredInputSet c) y w = c y w) ∧
      ∀ L' : (Fin m → ℝ) → Set (Fin n → ℝ), IsRegularInputRequirement Y L' →
        (∀ y ∈ Y, ∀ w ∈ positiveOrthant n, costFunction L' y w = c y w) →
        ∀ y ∈ Y, L' y = recoveredInputSet c y) ∧
    ∀ y ∈ Y, ∀ w ∈ positiveOrthant n,
      costCorrespondence L y w = superdifferential (costFunction L y) w ∧
      (DifferentiableAt ℝ (costFunction L y) w →
        costCorrespondence L y w =
          {fun i => fderiv ℝ (costFunction L y) w (Pi.single i 1)})

/-- An open Leontief technology with `n` produced goods and labor: for each good `j` a
nonempty finite set of activities `(a, ℓ)` with `a ∈ ℝⁿ₊` and `ℓ > 0`; operating `(a, ℓ)` at
level `z` makes `z` units of good `j` from `z • a` produced inputs and `z * ℓ` labor.

Sources: P. A. Samuelson, Abstract of a Theorem Concerning Substitutability in Open Leontief
Models (1951); J. A. Mirrlees, The Dynamic Nonsubstitution Theorem (1969),
[doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
structure OpenLeontiefTechnology (n : ℕ) where
  /-- The finite set `𝒜ⱼ` of activities `(a, ℓ)` available for good `j`. -/
  activities : Fin n → Finset ((Fin n → ℝ) × ℝ)
  /-- Every good has at least one activity. -/
  nonempty : ∀ j, (activities j).Nonempty
  /-- Produced-input vectors are nonnegative: `0 ≤ a i`. -/
  input_nonneg : ∀ j, ∀ act ∈ activities j, ∀ i, 0 ≤ act.1 i
  /-- Labor inputs are positive: `0 < ℓ`. -/
  labor_pos : ∀ j, ∀ act ∈ activities j, 0 < act.2

/-- A technique selects one activity `σ j ∈ 𝒜ⱼ` for each good `j`.

Source: J. A. Mirrlees (1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
def IsTechnique {n : ℕ} (T : OpenLeontiefTechnology n) (σ : Fin n → (Fin n → ℝ) × ℝ) :
    Prop :=
  ∀ j, σ j ∈ T.activities j

/-- The input matrix `A` of a technique `σ`, whose `j`-th column is the input vector of
`σ j`: `A i j = (σ j).1 i`.

Source: J. A. Mirrlees (1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
def techniqueMatrix {n : ℕ} (σ : Fin n → (Fin n → ℝ) × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (σ j).1 i

/-- A nonnegative square matrix `A` is productive: some `x ∈ ℝⁿ₊` has
`0 < x i - ∑ j, A i j * x j` for every `i`.

Source: J. E. Stiglitz, Non-Substitution Theorems with Durable Capital Goods (1970),
[doi:10.2307/2296484](https://doi.org/10.2307/2296484). -/
def IsProductiveMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < x i - ∑ j, A i j * x j

/-- The technology is productive: some technique has a productive input matrix.

Source: J. E. Stiglitz (1970), [doi:10.2307/2296484](https://doi.org/10.2307/2296484). -/
def OpenLeontiefTechnology.IsProductive {n : ℕ} (T : OpenLeontiefTechnology n) : Prop :=
  ∃ σ : Fin n → (Fin n → ℝ) × ℝ, IsTechnique T σ ∧ IsProductiveMatrix (techniqueMatrix σ)

/-- The gross output of good `j` under a plan `z`: `x j = ∑ act ∈ 𝒜ⱼ, z j act`.

Source: J. A. Mirrlees (1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
def planGrossOutput {n : ℕ} (T : OpenLeontiefTechnology n)
    (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) : Fin n → ℝ :=
  fun j => ∑ act ∈ T.activities j, z j act

/-- The produced inputs used by a plan `z`: `u i = ∑ j, ∑ act ∈ 𝒜ⱼ, z j act * act.1 i`.

Source: J. A. Mirrlees (1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
def planInputUse {n : ℕ} (T : OpenLeontiefTechnology n)
    (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, ∑ act ∈ T.activities j, z j act * act.1 i

/-- The labor input of a plan `z`: `∑ j, ∑ act ∈ 𝒜ⱼ, z j act * act.2`.

Source: J. A. Mirrlees (1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
def planLabor {n : ℕ} (T : OpenLeontiefTechnology n) (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) :
    ℝ :=
  ∑ j, ∑ act ∈ T.activities j, z j act * act.2

/-- A plan `z` with nonnegative levels produces the net output `y`:
`y i ≤ planGrossOutput T z i - planInputUse T z i` for every good `i`.

Source: J. A. Mirrlees (1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343). -/
def PlanProduces {n : ℕ} (T : OpenLeontiefTechnology n) (z : Fin n → (Fin n → ℝ) × ℝ → ℝ)
    (y : Fin n → ℝ) : Prop :=
  (∀ j, ∀ act ∈ T.activities j, 0 ≤ z j act) ∧
    ∀ i, y i ≤ planGrossOutput T z i - planInputUse T z i

/-- **Samuelson's nonsubstitution theorem.** For a productive open Leontief technology there
is a technique `σ` with productive input matrix `Â` and labor vector `ℓ̂` and a price vector
`p̂` with `p̂ = p̂ Â + ℓ̂` (wage `1`) and `p̂ j ≤ p̂ · a + ℓ` for every good `j` and activity
`(a, ℓ) ∈ 𝒜ⱼ`, such that for every `y ∈ ℝⁿ₊` the gross outputs `x = (I - Â)⁻¹ y`, the unique
solution of `x - Â x = y`, are nonnegative, `ℓ̂ · x = p̂ · y`, and `ℓ̂ · x` is the minimum labor
input over all plans producing `y`, attained by operating only the activities of `σ` at
gross outputs `x`. The price vector `p̂` does not depend on `y`.

Sources: P. A. Samuelson, in Activity Analysis of Production and Allocation, Cowles
Commission Monograph 13 (1951); J. A. Mirrlees, The Review of Economic Studies 36(1):67–76
(1969), [doi:10.2307/2296343](https://doi.org/10.2307/2296343); J. E. Stiglitz, The Review
of Economic Studies 37(4):543–553 (1970),
[doi:10.2307/2296484](https://doi.org/10.2307/2296484). -/
theorem_wanted samuelson_nonsubstitution {n : ℕ} (T : OpenLeontiefTechnology n)
    (hT : T.IsProductive) :
    ∃ σ : Fin n → (Fin n → ℝ) × ℝ, IsTechnique T σ ∧ IsProductiveMatrix (techniqueMatrix σ) ∧
      ∃ p : Fin n → ℝ,
        (∀ j, p j = ∑ i, p i * techniqueMatrix σ i j + (σ j).2) ∧
        (∀ j, ∀ act ∈ T.activities j, p j ≤ ∑ i, p i * act.1 i + act.2) ∧
        ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) →
          ∃ x : Fin n → ℝ, (∀ i, x i - ∑ j, techniqueMatrix σ i j * x j = y i) ∧
            (∀ x' : Fin n → ℝ, (∀ i, x' i - ∑ j, techniqueMatrix σ i j * x' j = y i) →
              x' = x) ∧
            (∀ i, 0 ≤ x i) ∧
            ∑ j, (σ j).2 * x j = ∑ j, p j * y j ∧
            IsLeast {L : ℝ | ∃ z : Fin n → (Fin n → ℝ) × ℝ → ℝ, PlanProduces T z y ∧
              planLabor T z = L} (∑ j, (σ j).2 * x j) ∧
            ∃ z : Fin n → (Fin n → ℝ) × ℝ → ℝ, PlanProduces T z y ∧
              planGrossOutput T z = x ∧ planLabor T z = ∑ j, (σ j).2 * x j ∧
              ∀ j, ∀ act ∈ T.activities j, act ≠ σ j → z j act = 0

end WantedExt.Economics.ProductionCostDualityWanted
