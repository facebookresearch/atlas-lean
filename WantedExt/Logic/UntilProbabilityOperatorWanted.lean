/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The until probability operator
-/

@[expose] public section

open scoped ENNReal BigOperators
open Set Cslib.Probabilistic

namespace MathlibExt.Logic.UntilProbabilityOperatorWanted

/-- Positive-probability successors `R(s) = {t | P(s, t) > 0}` of a state `s`. -/
def succSet {S AP : Type*} [Countable S]
    (D : Cslib.Probabilistic.DTMC S AP) (s : S) : Set S :=
  {t | 0 < D.transition s t}

/-- The until probability operator `F_{A,B}` as bundled data: the endomorphism `op` on
`[0,1]`-valued state functions (modelled as `S → ℝ≥0∞` with the bound `≤ 1`), together with
its defining equation, its values on `B`, off `A ∪ B` and on `A \ B`, monotonicity for the
pointwise order, and preservation of `[0,1]`-valued functions. `Set.indicator` is the `0`–`1`
indicator `χ`. -/
structure UntilOperator {S AP : Type*} [Countable S]
    (D : Cslib.Probabilistic.DTMC S AP) (A B : Set S)
    (hfin : ∀ s, (succSet D s).Finite) where
  /-- The endomorphism on `[0,1]`-valued state functions. -/
  op : (S → ℝ≥0∞) → (S → ℝ≥0∞)
  /-- Defining equation: `χ_B + χ_{A\B} · one-step expectation`. -/
  op_eq : ∀ f s, op f s =
    Set.indicator B 1 s + Set.indicator (A \ B) 1 s *
      ∑ t ∈ (hfin s).toFinset, D.transition s t * f t
  /-- Value `1` on `B` (hence on `A ∩ B`). -/
  on_B : ∀ s ∈ B, ∀ f : S → ℝ≥0∞, op f s = 1
  /-- Value `0` off `A ∪ B`. -/
  off_union : ∀ s, s ∉ A ∪ B → ∀ f : S → ℝ≥0∞, op f s = 0
  /-- One-step expectation on `A \ B`. -/
  on_diff : ∀ s ∈ A \ B, ∀ f : S → ℝ≥0∞,
    op f s = ∑ t ∈ (hfin s).toFinset, D.transition s t * f t
  /-- Monotonicity for the pointwise order. -/
  mono : Monotone op
  /-- Sends `[0,1]`-valued functions to `[0,1]`-valued functions. -/
  mem_Icc : ∀ f : S → ℝ≥0∞, (∀ t, f t ≤ 1) → ∀ s, op f s ≤ 1

/-- The until probability operator `F_{A,B}` on a countable discrete-time Markov chain with
finite positive-probability successor sets at each state, as bundled data: the endomorphism
on `[0,1]`-valued state functions with its defining equation, value `1` on `B` (hence on
`A ∩ B`), value `0` off `A ∪ B`, the one-step expectation on `A \ B`, monotonicity for the
pointwise order, and preservation of `[0,1]`-valued functions.

Sources: I. Tkachev and A. Abate, "Characterization and computation of infinite-horizon
specifications over Markov processes", Theoretical Computer Science 515 (2014), pp. 1-18,
doi:10.1016/j.tcs.2013.09.032, Section 2.1 and Section 3.1, equations (3.2)-(3.3);
P. Castro, C. Kilmurray and N. Piterman, "Tractable probabilistic mu-calculus that expresses
probabilistic temporal logics", STACS 2015, LIPIcs 30, pp. 211-223,
doi:10.4230/LIPIcs.STACS.2015.211, Section 2 and Section 3. -/
public def_wanted untilOperator {S AP : Type*} [Countable S]
    (D : Cslib.Probabilistic.DTMC S AP) (A B : Set S)
    (hfin : ∀ s, (succSet D s).Finite) : UntilOperator D A B hfin

end MathlibExt.Logic.UntilProbabilityOperatorWanted
