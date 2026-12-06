/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuationWanted

open Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-- Tail probabilities of a prior on `n + 1` values, with a terminal zero quantile. -/
noncomputable def tailQuantile (n : ℕ) (mass : Fin (n + 1) → ℝ) (j : Fin (n + 2)) : ℝ :=
  ∑ i : Fin (n + 1) with j.val ≤ i.val, mass i

/-- Posted-price revenue at a tail quantile; the terminal knot is `(0, 0)`. -/
noncomputable def revenueKnot (n : ℕ) (value mass : Fin (n + 1) → ℝ)
    (j : Fin (n + 2)) : ℝ :=
  if hj : j.val < n + 1 then value ⟨j.val, hj⟩ * tailQuantile n mass j else 0

/-- Affine interpolation of the posted-price revenue knots on consecutive quantile intervals.
For a normalized positive prior these intervals cover `[0, 1]`. -/
def IsRevenueCurve (n : ℕ) (value mass : Fin (n + 1) → ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ i : Fin (n + 1), ∀ t ∈ Icc (0 : ℝ) 1,
    R ((1 - t) * tailQuantile n mass i.succ + t * tailQuantile n mass i.castSucc) =
      (1 - t) * revenueKnot n value mass i.succ + t * revenueKnot n value mass i.castSucc

/-- A concave majorant of `R` on `[0, 1]` that is pointwise below every concave majorant. -/
def IsLeastConcaveMajorant (R C : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc 0 1) C ∧
    (∀ q ∈ Icc 0 1, R q ≤ C q) ∧
    ∀ D : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) D → (∀ q ∈ Icc 0 1, R q ≤ D q) →
      ∀ q ∈ Icc 0 1, C q ≤ D q

/-- **Ironed virtual valuation**, in continuous and finite-support form.

The first predicate characterizes an ironed value `bar` for a normalized density `f` on
`[0, h]`: it is nondecreasing, its density-weighted tail integrals dominate those of
`SingleParameter.virtualValue`, the total integrals agree, and it is locally constant on the
strict-gap set relative to the support. We use the nondegenerate, everywhere-positive-density
setting of Myerson; normalization ensures that the density is integrable.

The second predicate characterizes ironed values for `n + 1` strictly increasing values with
positive masses summing to one. This represents a nonempty finite support, omitting zero-mass
values. Tail quantiles include the terminal zero; the revenue curve interpolates its prescribed
knots, and ironed values are slopes of its least concave majorant between consecutive quantiles.
Positive masses make those intervals nondegenerate. The predicates are specified by equivalences;
no existence of an ironed valuation or optimality of an auction is asserted.

Sources: Roger B. Myerson, "Optimal Auction Design", *Mathematics of Operations Research*
6(1) (1981), 58–73, §6; Jason D. Hartline and Anna R. Karlin, "Profit Maximization in
Mechanism Design", Chapter 13 of *Algorithmic Game Theory*, Cambridge University Press (2007).
-/
def_wanted ironedVirtualValuation :
    { predicates :
        ((f : ℝ → ℝ) → (h : ℝ) → (∫ t in 0..h, f t = 1) → (ℝ → ℝ) → Prop) ×
        ((n : ℕ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → Prop) //
      (∀ (f : ℝ → ℝ) (h : ℝ) (hf1 : ∫ t in 0..h, f t = 1) (bar : ℝ → ℝ),
        predicates.1 f h hf1 bar ↔
          0 < h ∧ (∀ t ∈ Icc 0 h, 0 < f t) ∧ MonotoneOn bar (Icc 0 h) ∧
          (∀ v ∈ Icc 0 h,
            (∫ t in v..h, virtualValue f 0 h hf1 t * f t) ≤ ∫ t in v..h, bar t * f t) ∧
          ((∫ t in 0..h, bar t * f t) = ∫ t in 0..h, virtualValue f 0 h hf1 t * f t) ∧
          (∀ v ∈ Icc 0 h,
            (∫ t in v..h, virtualValue f 0 h hf1 t * f t) < (∫ t in v..h, bar t * f t) →
              ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → bar t = bar v)) ∧
      (∀ (n : ℕ) (value mass bar : Fin (n + 1) → ℝ),
        predicates.2 n value mass bar ↔
          StrictMono value ∧ (∀ i, 0 < mass i) ∧ (∑ i, mass i = 1) ∧
          ∃ R C : ℝ → ℝ, IsRevenueCurve n value mass R ∧ IsLeastConcaveMajorant R C ∧
            ∀ i : Fin (n + 1),
              bar i = slope C (tailQuantile n mass i.succ) (tailQuantile n mass i.castSucc)) }

end MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuationWanted
