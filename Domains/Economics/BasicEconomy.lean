/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Separation.Basic

/-!
# Basic economies with a vector lattice of commodities

Shannon and Zame's basic exchange economy has $m$ consumers with utilities $U_i$ and endowments
$e_i$; commodities form a vector lattice $X$ under a Hausdorff locally convex topology, and prices
are the continuous linear functionals on $X$. `basicEconomyPredicates` gives two predicates, each
with its defining law: that the economy meets their assumptions A1–A7, and that an allocation and a
price form a weighted-price certificate.

## Main definitions

* `WantedExt.Economics.BasicEconomyWanted.basicEconomyPredicates`: the predicates of a basic
  economy, `IsBasic` and `HasWeightedPriceCertificate`, defined by their laws.

## Implementation notes

* The declarations keep the names, namespace, statements and docstring of the wanted statement
  that the page links, so the page stays linked; the definitions it uses are unchanged.
* Each predicate is the right-hand side of its law, so both laws hold by `Iff.rfl`.
* The definitions other than `basicEconomyPredicates` carry no docstring and get no page; each has
  a comment.

## References

* C. Shannon and W. R. Zame, "Quadratic concavity and determinacy of equilibrium", Institute of
  Business and Economic Research, University of California, Berkeley, Working Paper No. E99-271,
  December 1999: Section 2, assumptions A1–A7 (pp. 5–6), and Section 4, Lemma 4.3 (pp. 20–21);
  published in Econometrica 70 (2002), https://doi.org/10.1111/1468-0262.00298.
-/

@[expose] public section

namespace WantedExt.Economics.BasicEconomyWanted

open Topology Filter

-- The positive cone `{x | 0 ≤ x}`.
@[nolint docBlame]
def positiveCone (X : Type*) [Zero X] [LE X] : Set X := {x | 0 ≤ x}

-- Compactness of a set for the weak topology `σ(X, X⋆)`.
@[nolint docBlame]
def IsWeaklyCompact (X : Type*) [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    (s : Set X) : Prop :=
  IsCompact (toWeakSpace ℝ X '' s)

-- Density of a set for the weak topology `σ(X, X⋆)`.
@[nolint docBlame]
def IsWeaklyDense (X : Type*) [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    (s : Set X) : Prop :=
  Dense (toWeakSpace ℝ X '' s)

-- A linear functional that is nonnegative on the positive cone.
@[nolint docBlame]
def IsPositiveLinearMap (X : Type*) [LE X] [AddCommMonoid X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ positiveCone X, 0 ≤ f x

-- A linear functional bounded in absolute value by a positive one on the positive cone.
@[nolint docBlame]
def IsOrderBounded (X : Type*) [LE X] [AddCommMonoid X] [Module ℝ X]
    (f : X →ₗ[ℝ] ℝ) : Prop :=
  ∃ g : X →ₗ[ℝ] ℝ, IsPositiveLinearMap X g ∧
    ∀ x ∈ positiveCone X, |f x| ≤ g x

-- `g` is the positive part of `f`: the least positive functional above `f` on the cone.
@[nolint docBlame]
def IsPosPart (X : Type*) [LE X] [AddCommMonoid X] [Module ℝ X]
    (f g : X →ₗ[ℝ] ℝ) : Prop :=
  IsPositiveLinearMap X g ∧
    (∀ x ∈ positiveCone X, f x ≤ g x) ∧
    ∀ h : X →ₗ[ℝ] ℝ, IsPositiveLinearMap X h →
      (∀ x ∈ positiveCone X, f x ≤ h x) → ∀ x ∈ positiveCone X, g x ≤ h x

-- A continuous functional that is positive on every nonzero element of the cone.
@[nolint docBlame]
def IsStrictlyPositiveMap (X : Type*) [LE X] [AddCommMonoid X] [TopologicalSpace X]
    [Module ℝ X] (p : X →L[ℝ] ℝ) : Prop :=
  ∀ x ∈ positiveCone X, x ≠ 0 → 0 < p x

-- A vector whose principal order ideal is weakly dense.
@[nolint docBlame]
def IsStrictlyPositiveVector (X : Type*) [Lattice X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (e : X) : Prop :=
  IsWeaklyDense X {x | ∃ k : ℝ, 0 < k ∧ |x| ≤ k • e}

-- `j` is the supremum of the functionals `F i`, compared on the positive cone.
@[nolint docBlame]
def IsFinSup (m : ℕ) (X : Type*) [LE X] [AddCommMonoid X] [Module ℝ X]
    (j : X →ₗ[ℝ] ℝ) (F : Fin m → X →ₗ[ℝ] ℝ) : Prop :=
  (∀ i, ∀ x ∈ positiveCone X, F i x ≤ j x) ∧
    ∀ h : X →ₗ[ℝ] ℝ, (∀ i, ∀ x ∈ positiveCone X, F i x ≤ h x) →
      ∀ x ∈ positiveCone X, j x ≤ h x

-- `D` is the derivative of `U` at `x` along the rays that stay in the positive cone.
@[nolint docBlame]
def HasPositiveConeRayDerivAt (X : Type*) [LE X] [AddCommMonoid X] [TopologicalSpace X]
    [Module ℝ X] (U : X → ℝ) (D : X →L[ℝ] ℝ) (x : X) : Prop :=
  x ∈ positiveCone X ∧
    ∀ h : X, (∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • h ∈ positiveCone X) →
      HasDerivWithinAt (fun t : ℝ => U (x + t • h)) (D h) (Set.Ioi 0) 0

-- The social endowment `∑ i, e i`.
@[nolint docBlame]
def totalEndowment (m : ℕ) (X : Type*) [AddCommMonoid X] (e : Fin m → X) : X :=
  ∑ i, e i

-- An allocation of positive bundles that sums to the social endowment.
@[nolint docBlame]
def IsFeasibleAllocation (m : ℕ) (X : Type*) [AddCommMonoid X] [LE X]
    (e x : Fin m → X) : Prop :=
  (∀ i, x i ∈ positiveCone X) ∧ ∑ i, x i = totalEndowment m X e

-- The feasible Pareto-optimal allocations.
@[nolint docBlame]
def paretoSet (m : ℕ) (X : Type*) [AddCommMonoid X] [LE X]
    (U : Fin m → X → ℝ) (e : Fin m → X) : Set (Fin m → X) :=
  {x | IsFeasibleAllocation m X e x ∧ ¬∃ y, IsFeasibleAllocation m X e y ∧
    (∀ i, U i (x i) ≤ U i (y i)) ∧ ∃ i, U i (x i) < U i (y i)}

-- The feasible Pareto-optimal allocations in which no consumer's bundle is zero.
@[nolint docBlame]
def paretoSetPos (m : ℕ) (X : Type*) [AddCommMonoid X] [LE X]
    (U : Fin m → X → ℝ) (e : Fin m → X) : Set (Fin m → X) :=
  {x ∈ paretoSet m X U e | ∀ i, x i ≠ 0}

-- The `i`-th coordinates of the feasible Pareto-optimal allocations.
@[nolint docBlame]
def paretoCoord (m : ℕ) (X : Type*) [AddCommMonoid X] [LE X]
    (U : Fin m → X → ℝ) (e : Fin m → X) (i : Fin m) : Set X :=
  {z | ∃ x ∈ paretoSet m X U e, x i = z}

-- The `i`-th coordinates of the allocations in `paretoSetPos`.
@[nolint docBlame]
def paretoCoordPos (m : ℕ) (X : Type*) [AddCommMonoid X] [LE X]
    (U : Fin m → X → ℝ) (e : Fin m → X) (i : Fin m) : Set X :=
  {z | ∃ x ∈ paretoSetPos m X U e, x i = z}

-- The two predicates of a basic economy, each with its defining law.
@[nolint docBlame]
structure BasicEconomyPredicates (m : ℕ) (X : Type*) [Lattice X] [AddCommGroup X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [TopologicalSpace X]
    [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] (U : Fin m → X → ℝ) (e : Fin m → X) where
  IsBasic : Prop
  HasWeightedPriceCertificate : (Fin m → X) → (X →L[ℝ] ℝ) → Prop
  basic_iff : IsBasic ↔
    (∀ p : X →L[ℝ] ℝ, IsOrderBounded X p.toLinearMap ∧
      (∃ q : X →L[ℝ] ℝ, IsPosPart X p.toLinearMap q.toLinearMap) ∧
      ∃ r : X →L[ℝ] ℝ, IsPosPart X (-p.toLinearMap) r.toLinearMap) ∧
    (∀ a b : X, IsWeaklyCompact X (Set.Icc a b)) ∧
    ((∀ i, e i ∈ positiveCone X) ∧
      IsStrictlyPositiveVector X (totalEndowment m X e)) ∧
    (∀ i, ContinuousOn (U i) (positiveCone X) ∧
      StrictMonoOn (U i) (positiveCone X) ∧
      StrictConcaveOn ℝ (positiveCone X) (U i)) ∧
    ∀ i, ∀ x ∈ paretoCoordPos m X U e i, ∃ D : X →L[ℝ] ℝ,
      IsStrictlyPositiveMap X D ∧ HasPositiveConeRayDerivAt X (U i) D x
  weightedPriceCertificate_iff : ∀ x p, HasWeightedPriceCertificate x p ↔
    x ∈ paretoSet m X U e ∧
    (∃ lam : Fin m → ℝ, (∀ i, 0 < lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ y, IsFeasibleAllocation m X e y →
        ∑ i, lam i * U i (y i) ≤ ∑ i, lam i * U i (x i)) ∧
      (∃ D : Fin m → X →L[ℝ] ℝ,
        (∀ i, HasPositiveConeRayDerivAt X (U i) (D i) (x i)) ∧
        ∃ j : X →ₗ[ℝ] ℝ, IsFinSup m X j (fun i => lam i • (D i).toLinearMap) ∧
          ∃ c : ℝ, 0 < c ∧ p.toLinearMap = c • j)) ∧
    ∀ i, p (x i - e i) = 0

-- The two predicates are documented by `basicEconomyPredicates`, which defines them.
attribute [nolint docBlame] BasicEconomyPredicates.IsBasic
  BasicEconomyPredicates.HasWeightedPriceCertificate

/-- **Basic exchange economy with a vector lattice of commodities.** With consumers
indexed by `Fin m`, commodity space `X`, price space the topological dual
`X →L[ℝ] ℝ`, utilities `U i`, and endowments `e i`, `IsBasic` means: `X` is a vector
lattice carrying a Hausdorff locally convex topology; the topological dual is a
sublattice of the order dual, in that every continuous linear functional is
order-bounded and its positive and negative parts are continuous; every order
interval is weakly compact; each consumption set is the positive cone; each
endowment is positive and the social endowment is strictly positive, with a weakly
dense order ideal; each utility is continuous, strictly monotone, and strictly
concave on the positive cone; and each utility is Gateaux differentiable with
strictly positive derivative at every coordinate of a feasible Pareto-optimal
allocation in which every consumer receives a nonzero bundle.
An allocation $x$ and price $p$ satisfy the weighted-price certificate if $x$ is feasible and Pareto
optimal, there are positive welfare weights summing to one for which $x$ maximises weighted utility
over feasible allocations, $p$ is a positive multiple of the join of the weighted utility
derivatives at the individual bundles, and $p(x_i-e_i)=0$ for each consumer $i$.

Utilities are total functions examined only on the positive cone; weak compactness
and density use the weak topology `σ(X, X⋆)`; Gateaux differentiability is stated
through right derivatives along rays remaining in the positive cone.

Source: C. Shannon and W. R. Zame, "Quadratic concavity and determinacy of
equilibrium", Econometrica, 2002, https://doi.org/10.1111/1468-0262.00298,
Section 2 (assumptions A1–A7) and Section 4 (equilibrium and budget equations). -/
public def basicEconomyPredicates (m : ℕ) (X : Type*) [Lattice X]
    [AddCommGroup X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [TopologicalSpace X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] (U : Fin m → X → ℝ) (e : Fin m → X) :
    BasicEconomyPredicates m X U e :=
  ⟨_, _, Iff.rfl, fun _ _ => Iff.rfl⟩

end WantedExt.Economics.BasicEconomyWanted
