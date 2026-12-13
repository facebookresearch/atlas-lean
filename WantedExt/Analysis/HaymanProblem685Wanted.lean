/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.HaymanProblem685Wanted

/-- Hayman Research Problems in Function Theory (2018), Problem 6.85 ([AMR-022-6085],
arXiv:1809.07200, P. L. Duren): radiality of the asymptotic half-line for the
coefficient functional. Clauses formalized: (n : ℕ) with 2 ≤ n; (f : ℂ → ℂ) analytic
on the unit disc `Metric.ball 0 1`; injective on that disc; normalized by `f 0 = 0`
and `deriv f 0 = 1`; nonzero denominator Taylor coefficient of `f^2`; extremal
maximality of `Re` of the Taylor coefficient over all normalized analytic injective
competitors `g`; conclusion that `Λₙ(f^3) / Λₙ(f^2)^2` is real, with `Λₙ` as the
Taylor coefficient `iteratedDeriv n _ 0 / n!`. General continuous linear functionals
and slit-arc geometry have no Mathlib counterpart and are specialized to this grounded
coefficient form. Recorded source status: verified for n = 2, 3, 4, 5, 6.
UnsolvedMath record `AMR-022-6085`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
def conjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (f : ℂ → ℂ),
      AnalyticOn ℂ f (Metric.ball (0 : ℂ) 1) →
      Set.InjOn f (Metric.ball (0 : ℂ) 1) →
      f 0 = 0 →
      deriv f 0 = 1 →
      (iteratedDeriv n (fun z => (f z) ^ 2) 0 / (Nat.factorial n : ℂ) ≠ 0) →
      (∀ (g : ℂ → ℂ),
        AnalyticOn ℂ g (Metric.ball (0 : ℂ) 1) →
        Set.InjOn g (Metric.ball (0 : ℂ) 1) →
        g 0 = 0 →
        deriv g 0 = 1 →
        (iteratedDeriv n g 0 / (Nat.factorial n : ℂ)).re ≤
          (iteratedDeriv n f 0 / (Nat.factorial n : ℂ)).re) →
      ∃ (r : ℝ), (r : ℂ) =
        (iteratedDeriv n (fun z => (f z) ^ 3) 0 / (Nat.factorial n : ℂ)) /
        ((iteratedDeriv n (fun z => (f z) ^ 2) 0 / (Nat.factorial n : ℂ)) ^ 2)

/--
Resolved true: The source's question is exactly the coefficient-functional case: 'For the
coefficient functional Lambda_n(f) = a_n, show that ... Lambda_n(f^3)/[Lambda_n(f^2)]^2 is real
(true for n = 2..6)'. By de Branges (|a_n| <= n with equality only for Koebe rotations,
Hayman-Lingham Problem 6.1 / Update 6.1), a maximizer of Re a_n over S is f = conj(w) k(w z)
with w^(n-1) = 1; then Lambda_n(f^3)/Lambda_n(f^2)^2 = w^(1-n) [k^3]_n/[k^2]_n^2, which is real.
So the Lean target holds for every n >= 2. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: W. K. Hayman, E. F. Lingham, Research
Problems in Function Theory (2018), Problem 6.85 (P. L. Duren), Update 6.85 ('See Update 6.1'),
Problem 6.1 and Update 6.1, https://arxiv.org/abs/1809.07200; L. de Branges, A proof of the
Bieberbach conjecture, Acta Math. 154 (1985) 137-152, https://doi.org/10.1007/BF02392821. Moved
from `OpenConjectures/Analysis/HaymanProblem685`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.HaymanProblem685Wanted
