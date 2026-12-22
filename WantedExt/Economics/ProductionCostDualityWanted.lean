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
public import Mathlib.Data.Matrix.Mul

/-!
# Production–cost duality and the nonsubstitution theorem

Statements of Shephard's production–cost duality theorem and Samuelson's nonsubstitution
theorem for open Leontief technologies.
-/

set_option autoImplicit false

namespace WantedExt.Economics.ProductionCostDualityWanted

open Matrix

-- The nonnegative orthant: every coordinate is nonnegative.
private def nonnegOrthant (k : ℕ) : Set (Fin k → ℝ) := {x | ∀ i, 0 ≤ x i}

-- The strictly positive orthant of input prices: every coordinate is positive.
private def positiveOrthant (k : ℕ) : Set (Fin k → ℝ) := {w | ∀ i, 0 < w i}

-- A regular input requirement correspondence on a set of outputs: each value is a nonempty,
-- closed, convex set of nonnegative input vectors with free disposal, and larger outputs have
-- smaller input requirement sets.
private def IsRegularInputRequirement {n m : ℕ} (Y : Set (Fin m → ℝ))
    (L : (Fin m → ℝ) → Set (Fin n → ℝ)) : Prop :=
  (∀ y ∈ Y, L y ⊆ nonnegOrthant n ∧ (L y).Nonempty ∧ IsClosed (L y) ∧ Convex ℝ (L y) ∧
    ∀ x ∈ L y, ∀ x' : Fin n → ℝ, x ≤ x' → x' ∈ L y) ∧
  ∀ y ∈ Y, ∀ y' ∈ Y, y ≤ y' → L y' ⊆ L y

-- The cost function: the infimum of the input cost over the input requirement set.
private noncomputable def costFunction {n m : ℕ} (L : (Fin m → ℝ) → Set (Fin n → ℝ))
    (y : Fin m → ℝ) (w : Fin n → ℝ) : ℝ :=
  sInf ((fun x => w ⬝ᵥ x) '' L y)

-- The cost correspondence: the input vectors of the requirement set whose cost equals the
-- cost function.
private def costCorrespondence {n m : ℕ} (L : (Fin m → ℝ) → Set (Fin n → ℝ))
    (y : Fin m → ℝ) (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ L y ∧ w ⬝ᵥ x = costFunction L y w}

-- The input requirement sets recovered from a function of outputs and input prices.
private def recoveredInputSet {n m : ℕ} (c : (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (y : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ nonnegOrthant n ∧ ∀ w ∈ positiveOrthant n, c y w ≤ w ⬝ᵥ x}

-- The superdifferential relative to the positive orthant.
private def superdifferential {n : ℕ} (g : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∀ w' ∈ positiveOrthant n, g w' ≤ g w + x ⬝ᵥ (w' - w)}

-- The admissible cost functions: nonnegative, nondecreasing, positively homogeneous of
-- degree one and concave in positive input prices, and nondecreasing in outputs.
private def IsCostFunctionCandidate {n m : ℕ} (Y : Set (Fin m → ℝ))
    (c : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ y ∈ Y, (∀ w ∈ positiveOrthant n, 0 ≤ c y w) ∧ MonotoneOn (c y) (positiveOrthant n) ∧
    (∀ w ∈ positiveOrthant n, ∀ t : ℝ, 0 < t → c y (fun i => t * w i) = t * c y w) ∧
    ConcaveOn ℝ (positiveOrthant n) (c y)) ∧
  ∀ w ∈ positiveOrthant n, MonotoneOn (fun y => c y w) Y

/-- **Shephard's production–cost duality theorem.** Let $m$ and $n$ be natural numbers, let
$\mathbb{R}^n_{+}$ and $\mathbb{R}^n_{++}$ be the sets of vectors in $\mathbb{R}^n$ with all
coordinates nonnegative and positive, order vectors coordinatewise, and let
$Y \subseteq \mathbb{R}^m$. Call a map $L'$ from $\mathbb{R}^m$ to subsets of $\mathbb{R}^n$ a
regular input requirement correspondence on $Y$ if, for all $y \in Y$, the set $L'(y)$ is
contained in $\mathbb{R}^n_{+}$, nonempty, closed and convex, and $x \in L'(y)$ with
$x \le x'$ implies $x' \in L'(y)$, and if $y \le y'$ in $Y$ implies $L'(y') \subseteq L'(y)$.
Write $C_{L'}(y, w) = \inf \lbrace w \cdot x : x \in L'(y) \rbrace$ for its cost function. Let
$L$ be a regular input requirement correspondence on $Y$, let $C = C_L$, and let
$X^{\circ}(y, w) = \lbrace x \in L(y) : w \cdot x = C(y, w) \rbrace$. Then:

1. for every $y \in Y$, the function $C(y, \cdot)$ is nonnegative, nondecreasing and continuous
   on $\mathbb{R}^n_{++}$; for every $w \in \mathbb{R}^n_{++}$, the function $C(\cdot, w)$ is
   nondecreasing on $Y$;
2. for every $y \in Y$, the set $L(y)$ equals
   $\lbrace x \in \mathbb{R}^n_{+} : C(y, w) \le w \cdot x$
   $\text{ for all } w \in \mathbb{R}^n_{++} \rbrace$;
3. let $c : \mathbb{R}^m \times \mathbb{R}^n \to \mathbb{R}$ be such that, for every $y \in Y$,
   the function $c(y, \cdot)$ is nonnegative, nondecreasing and concave on $\mathbb{R}^n_{++}$
   and satisfies $c(y, t w) = t\, c(y, w)$ for all $w \in \mathbb{R}^n_{++}$ and $t > 0$, and,
   for every $w \in \mathbb{R}^n_{++}$, the function $c(\cdot, w)$ is nondecreasing on $Y$; then
   $L^{c}(y) = \lbrace x \in \mathbb{R}^n_{+} : c(y, w) \le w \cdot x$
   $\text{ for all } w \in \mathbb{R}^n_{++} \rbrace$
   defines a regular input requirement correspondence on $Y$ with $C_{L^{c}}(y, w) = c(y, w)$
   for all $y \in Y$ and $w \in \mathbb{R}^n_{++}$, and every regular input requirement
   correspondence $L'$ on $Y$ with $C_{L'}(y, w) = c(y, w)$ for all $y \in Y$ and
   $w \in \mathbb{R}^n_{++}$ satisfies $L'(y) = L^{c}(y)$ for all $y \in Y$;
4. for all $y \in Y$ and $w \in \mathbb{R}^n_{++}$, the set $X^{\circ}(y, w)$ equals
   $\lbrace x \in \mathbb{R}^n : C(y, w') \le C(y, w) + x \cdot (w' - w)$
   $\text{ for all } w' \in \mathbb{R}^n_{++} \rbrace$,
   and if $C(y, \cdot)$ is differentiable at $w$, then $X^{\circ}(y, w)$ consists of the single
   vector whose $i$-th coordinate is the derivative of $C(y, \cdot)$ at $w$ applied to the
   $i$-th standard basis vector.

Sources: A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford
University Press, 1995, Section 5.C, Proposition 5.C.2 (pp. 140–141) (not read; unverified);
W. E. Diewert, "Duality approaches to microeconomic theory", in *Handbook of Mathematical
Economics*, Vol. 2, Ch. 12, North-Holland, 1982,
[doi:10.1016/s1573-4382(82)02007-4](https://doi.org/10.1016/s1573-4382(82)02007-4),
pp. 537–545 (not read; unverified); R. W. Shephard, *Theory of Cost and Production
Functions*, Princeton University Press, 1970, Ch. 4 (pp. 79–95) and Ch. 8 (pp. 159–177)
(not read; unverified). -/
public theorem_wanted shephard_production_cost_duality {n m : ℕ} (Y : Set (Fin m → ℝ))
    (L : (Fin m → ℝ) → Set (Fin n → ℝ)) (hL : IsRegularInputRequirement Y L) :
    ((∀ y ∈ Y, (∀ w ∈ positiveOrthant n, 0 ≤ costFunction L y w) ∧
        MonotoneOn (costFunction L y) (positiveOrthant n) ∧
        ContinuousOn (costFunction L y) (positiveOrthant n)) ∧
      ∀ w ∈ positiveOrthant n, MonotoneOn (fun y => costFunction L y w) Y) ∧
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

-- An open Leontief technology: for each produced good a nonempty finite set of activities,
-- each a nonnegative produced-input vector together with a positive labor input.
private structure OpenLeontiefTechnology (n : ℕ) where
  -- The finite set of activities available for each good.
  activities : Fin n → Finset ((Fin n → ℝ) × ℝ)
  -- Every good has at least one activity.
  nonempty : ∀ j, (activities j).Nonempty
  -- Produced-input vectors are nonnegative.
  input_nonneg : ∀ j, ∀ act ∈ activities j, ∀ i, 0 ≤ act.1 i
  -- Labor inputs are positive.
  labor_pos : ∀ j, ∀ act ∈ activities j, 0 < act.2

-- A technique selects one available activity for each good.
private def IsTechnique {n : ℕ} (T : OpenLeontiefTechnology n)
    (σ : Fin n → (Fin n → ℝ) × ℝ) : Prop :=
  ∀ j, σ j ∈ T.activities j

-- The input matrix of a technique: its j-th column is the input vector of the activity
-- selected for good j.
private def techniqueMatrix {n : ℕ} (σ : Fin n → (Fin n → ℝ) × ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (σ j).1 i

-- The labor vector of a technique.
private def techniqueLabor {n : ℕ} (σ : Fin n → (Fin n → ℝ) × ℝ) : Fin n → ℝ :=
  fun j => (σ j).2

-- A nonnegative square matrix is productive: some nonnegative vector exceeds its image
-- in every coordinate.
private def IsProductiveMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, 0 < x i - Matrix.mulVec A x i

-- The technology is productive: some technique has a productive input matrix.
private def IsProductiveTechnology {n : ℕ} (T : OpenLeontiefTechnology n) : Prop :=
  ∃ σ : Fin n → (Fin n → ℝ) × ℝ, IsTechnique T σ ∧ IsProductiveMatrix (techniqueMatrix σ)

-- The gross output of each good under a production plan.
private def planGrossOutput {n : ℕ} (T : OpenLeontiefTechnology n)
    (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) : Fin n → ℝ :=
  fun j => ∑ act ∈ T.activities j, z j act

-- The produced inputs used by a production plan.
private def planInputUse {n : ℕ} (T : OpenLeontiefTechnology n)
    (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, ∑ act ∈ T.activities j, z j act * act.1 i

-- The labor input of a production plan.
private def planLabor {n : ℕ} (T : OpenLeontiefTechnology n)
    (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) : ℝ :=
  ∑ j, ∑ act ∈ T.activities j, z j act * act.2

-- A production plan with nonnegative levels produces a net output: gross output minus
-- produced inputs is at least the net output in every coordinate.
private def PlanProduces {n : ℕ} (T : OpenLeontiefTechnology n)
    (z : Fin n → (Fin n → ℝ) × ℝ → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ j, ∀ act ∈ T.activities j, 0 ≤ z j act) ∧
    ∀ i, y i ≤ planGrossOutput T z i - planInputUse T z i

/-- **Samuelson's nonsubstitution theorem.** Let $n$ be a natural number and let
$\mathbb{R}^n_{+}$ be the set of vectors in $\mathbb{R}^n$ with all coordinates nonnegative.
An open Leontief technology assigns to each good $j = 1, \dots, n$ a nonempty finite set
$\mathcal{A}_j$ of activities $(a, \ell)$ with $a \in \mathbb{R}^n_{+}$ and $\ell > 0$. A
technique $\sigma$ selects an activity $\sigma_j = (a^j, \ell_j) \in \mathcal{A}_j$ for each $j$;
its input matrix $A_\sigma$ has $j$-th column $a^j$ and its labor vector is
$\ell_\sigma = (\ell_1, \dots, \ell_n)$. A matrix $A$ with nonnegative entries is productive if
some $x \in \mathbb{R}^n_{+}$ has every coordinate of $x - A x$ positive. A production plan
assigns a level $z_{j,(a,\ell)}$ to every good $j$ and activity $(a, \ell) \in \mathcal{A}_j$;
its gross output of good $j$ is $\sum_{(a,\ell) \in \mathcal{A}_j} z_{j,(a,\ell)}$, its use of
produced inputs is $\sum_{j} \sum_{(a,\ell) \in \mathcal{A}_j} z_{j,(a,\ell)}\, a$, and its labor
input is $\sum_{j} \sum_{(a,\ell) \in \mathcal{A}_j} z_{j,(a,\ell)}\, \ell$; it produces
$y \in \mathbb{R}^n$ if all its levels are nonnegative and its gross output minus its use of
produced inputs is at least $y$ in every coordinate. Assume that some technique has a
productive input matrix.

Then there are a technique $\sigma$ with productive input matrix $\hat A = A_\sigma$ and labor
vector $\hat \ell = \ell_\sigma$, and a price vector $\hat p \in \mathbb{R}^n$ with
$\hat p = \hat p \hat A + \hat \ell$ and $\hat p_j \le \hat p \cdot a + \ell$ for every good $j$
and every activity $(a, \ell) \in \mathcal{A}_j$, such that for every $y \in \mathbb{R}^n_{+}$
there is a unique $x \in \mathbb{R}^n$ with $x - \hat A x = y$, and this $x$ satisfies
$\hat \ell \cdot x = \hat p \cdot y$; the number $\hat \ell \cdot x$ is the least labor input
of a production plan that produces $y$; and some production plan that produces $y$ has gross
output $x$, labor input $\hat \ell \cdot x$, and level $0$ at every activity
$(a, \ell) \in \mathcal{A}_j$ other than $\sigma_j$, for every $j$.

Sources: A. Mas-Colell, M. D. Whinston and J. R. Green, *Microeconomic Theory*, Oxford
University Press, 1995, Appendix A to Chapter 5, Proposition 5.AA.2 (p. 159)
(not read; unverified); K. J. Arrow, "Alternative Proof of the Substitution Theorem of
Leontief Models in the General Case", in T. C. Koopmans (ed.), *Activity Analysis of
Production and Allocation*, Cowles Commission Monograph 13, Wiley, 1951, Ch. IX
(not read; unverified); P. A. Samuelson, "Abstract of a Theorem Concerning Substitutability
in Open Leontief Models", in the same volume, Ch. VII (not read; unverified). -/
public theorem_wanted samuelson_nonsubstitution {n : ℕ} (T : OpenLeontiefTechnology n)
    (hT : IsProductiveTechnology T) :
    ∃ σ : Fin n → (Fin n → ℝ) × ℝ, IsTechnique T σ ∧ IsProductiveMatrix (techniqueMatrix σ) ∧
      ∃ p : Fin n → ℝ,
        p = Matrix.vecMul p (techniqueMatrix σ) + techniqueLabor σ ∧
        (∀ j, ∀ act ∈ T.activities j, p j ≤ p ⬝ᵥ act.1 + act.2) ∧
        ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) →
          ∃ x : Fin n → ℝ, x - Matrix.mulVec (techniqueMatrix σ) x = y ∧
            (∀ x' : Fin n → ℝ, x' - Matrix.mulVec (techniqueMatrix σ) x' = y → x' = x) ∧
            techniqueLabor σ ⬝ᵥ x = p ⬝ᵥ y ∧
            IsLeast {L : ℝ | ∃ z : Fin n → (Fin n → ℝ) × ℝ → ℝ, PlanProduces T z y ∧
              planLabor T z = L} (techniqueLabor σ ⬝ᵥ x) ∧
            ∃ z : Fin n → (Fin n → ℝ) × ℝ → ℝ, PlanProduces T z y ∧
              planGrossOutput T z = x ∧ planLabor T z = techniqueLabor σ ⬝ᵥ x ∧
              ∀ j, ∀ act ∈ T.activities j, act ≠ σ j → z j act = 0

end WantedExt.Economics.ProductionCostDualityWanted
