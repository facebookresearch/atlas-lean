/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1150
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped Polynomial

namespace MathlibExt.Analysis.ErdosProblem1150Wanted

/-! Source record `FC-ErdosProblem1150`, ported from FormalConjectures
`ErdosProblems/1150.lean` (`theorem erdos_1150` and the Parseval lower
bound variant) and checked against erdosproblems.com/1150. All names are
Mathlib's. The ultraflat-polynomial question is the conjectural target
`conjecture`; the Parseval `√(n+1)` lower bound is proved in
`Results/ParsevalBound`. Status: listed as open at erdosproblems.com; the current status is unknown
(not independently reverified; reviewed 2026-10-05). -/

/-- Littlewood polynomials are unbounded by `(1 + c)√n` on the unit circle. -/
def conjecture : Prop :=
  ∃ c > 0, ∀ᶠ n in Filter.atTop,
    ∀ P : ℂ[X], (∀ i ≤ P.natDegree, P.coeff i = -1 ∨ P.coeff i = 1) → P.natDegree = n →
      ⨆ z : Metric.sphere (0 : ℂ) 1, ‖P.eval (z : ℂ)‖ > (1 + c) * Real.sqrt n

/--
Claimed not to hold (unrefereed): Target: exists c>0, eventually every degree-n +-1 polynomial has sup > (1+c)
sqrt n on the circle. Lean gives, for N=n+1 coefficients, a polynomial with natDegree n and sup
<= (1+eta) sqrt(n+1) < (1+c) sqrt n for small eta and large n. Replayed
AsymptoticallyMinimalLittlewood gives, for every c>0 and large n, a degree-n +-1 polynomial with
sup <= (1+eta) sqrt(n+1) < (1+c) sqrt n, negating the target. This records only the registered
targets as reported, unrefereed. Retained companion definitions are not promoted to proved or
wanted assertions; no external proof was replayed or imported by this migration. Source: OpenAI,
"Asymptotically minimal maxima of real Littlewood polynomials" (Sep 23 2026); see also
"Ultraflat real Littlewood polynomials" (Oct 5 2026),
https://github.com/openai/math/blob/main/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/AsymptoticallyMinimalLittlewood.json (solution module
OAI.Analysis.Littlewood.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv.
Moved from `OpenConjectures/Analysis/ErdosProblem1150`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.ErdosProblem1150Wanted
