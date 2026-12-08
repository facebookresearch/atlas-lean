/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace MathlibExt.Economics.DyadicLinkFormationWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The link surplus index `∑ k, w k * β k + ai + aj`: homophily plus the two
degree-heterogeneity terms. -/
def dyadicLinkIndex (K : ℕ) (w β : Fin K → ℝ) (ai aj : ℝ) : ℝ :=
  (∑ k, w k * β k) + ai + aj

/-- Unordered dyads of `Fin N`, represented by ordered pairs below the diagonal. -/
abbrev Dyad (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

/-- The link indicator for dyad `(i, j)`: `0` on the diagonal, else `1` exactly
when the total surplus `dyadicLinkIndex … - U i j ω` is nonnegative. -/
noncomputable def dyadicLink (N K : ℕ) (XType : Type*) (X : Fin N → XType)
    (A0 : Fin N → ℝ) (wFun : XType → XType → (Fin K → ℝ)) (β0 : Fin K → ℝ)
    (Ω : Type*) (U : Fin N → Fin N → Ω → ℝ) (i j : Fin N) (ω : Ω) : ℕ :=
  if i = j then 0
  else if 0 ≤ dyadicLinkIndex K (wFun (X i) (X j)) β0 (A0 i) (A0 j) - U i j ω
  then 1 else 0

/-- The degree of agent `i`: the number of links incident to `i`. -/
noncomputable def dyadicDegree (N K : ℕ) (XType : Type*) (X : Fin N → XType)
    (A0 : Fin N → ℝ) (wFun : XType → XType → (Fin K → ℝ)) (β0 : Fin K → ℝ)
    (Ω : Type*) (U : Fin N → Fin N → Ω → ℝ) (ω : Ω) (i : Fin N) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    dyadicLink N K XType X A0 wFun β0 Ω U i j ω

/-- **Dyadic link formation with degree heterogeneity.**
Agents `Fin N` have observed attributes `X i` and unobserved scalar
degree-heterogeneity terms `A0 i`; dyad attributes `wFun (X i) (X j)` are
symmetric on dyads (`hW`), evaluated at the homophily parameter `β0`. On a
probability space `(Ω, P)`, idiosyncratic surpluses `U i j` are given primitives:
symmetric, measurable, independent across unordered dyads, and standard logistic
(`hUsymm`, `hUmeas`, `hUindep`, `hUlaw`). Links are the threshold rule
`dyadicLink …` against the surplus index `dyadicLinkIndex …`: values in
`{0, 1}`, symmetric with no self-links, measurable and independent across dyads.
Link probabilities follow the logistic distribution function, and degrees are
`dyadicDegree …`, summing the incident links.

`(X, A0)` are fixed conditioning values (the source treats `A0` as fixed effects
and conditions on `X`), so independence of `U` from `(X, A0)` and conditioning on
`(X, A0)` are encoded by parameterization; all laws are stated at those fixed
values. The diagonal `D i i = 0` encodes the page's `i < j` indexing in Lean's
total functions; `U` on the diagonal is unconstrained by the law hypotheses.
`Real.sigmoid` is the source's `Λ(u) = e^u / (1 + e^u)` (`Real.sigmoid_def` gives
`(1 + exp (-u))⁻¹`, which equals the page's form). `N` and `K` are general; the
model is nontrivial for `2 ≤ N`. Measurability is the source's standard
random-variable hypothesis.

Source: B. S. Graham, "An econometric model of network formation with degree
heterogeneity", Econometrica 85(4):1033–1063, 2017,
https://doi.org/10.3982/ECTA12679: Section 1, link rule (1) and Assumption 1,
with the discussion of conditional independence. -/
def_wanted dyadicLinkFormationModel
    (N K : ℕ) (XType : Type*)
    (X : Fin N → XType) (A0 : Fin N → ℝ)
    (wFun : XType → XType → (Fin K → ℝ))
    (β0 : Fin K → ℝ)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Fin N → Fin N → Ω → ℝ)
    (hW : ∀ (i j : Fin N), i ≠ j → wFun (X i) (X j) = wFun (X j) (X i))
    (hUsymm : ∀ (i j : Fin N) (ω : Ω), U i j ω = U j i ω)
    (hUmeas : ∀ d : Dyad N, Measurable (U d.1.1 d.1.2))
    (hUindep : iIndepFun (fun d : Dyad N => U d.1.1 d.1.2) P)
    (hUlaw : ∀ (i j : Fin N) (_ : i ≠ j) (u : ℝ),
      P.real { ω : Ω | U i j ω ≤ u } = Real.sigmoid u) :
    { M : (Fin N → Fin N → Ω → ℕ) × (Ω → Fin N → ℕ) //
      (∀ (i j : Fin N) (ω : Ω),
        M.1 i j ω = dyadicLink N K XType X A0 wFun β0 Ω U i j ω) ∧
      (∀ (i : Fin N) (ω : Ω), M.1 i i ω = 0) ∧
      (∀ (i j : Fin N) (ω : Ω), M.1 i j ω = M.1 j i ω) ∧
      (∀ (i j : Fin N) (ω : Ω), M.1 i j ω ≤ 1) ∧
      (∀ d : Dyad N, Measurable (M.1 d.1.1 d.1.2)) ∧
      iIndepFun (fun d : Dyad N => M.1 d.1.1 d.1.2) P ∧
      (∀ (i j : Fin N) (_ : i ≠ j),
        P.real { ω : Ω | M.1 i j ω = 1 } =
          P.real { ω : Ω |
            U i j ω ≤ dyadicLinkIndex K (wFun (X i) (X j)) β0 (A0 i) (A0 j) } ∧
        P.real { ω : Ω | M.1 i j ω = 1 } =
          Real.sigmoid (dyadicLinkIndex K (wFun (X i) (X j)) β0 (A0 i) (A0 j))) ∧
      (∀ (ω : Ω) (i : Fin N),
        M.2 ω i = dyadicDegree N K XType X A0 wFun β0 Ω U ω i) }

end MathlibExt.Economics.DyadicLinkFormationWanted
