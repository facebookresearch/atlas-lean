/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1023
-/
module

public import MathlibExt.Data.Finset.SubfamilyUnionFree
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1023Wanted

/-! Source record `FC-ErdosProblem1023`, ported from FormalConjectures
`ErdosProblems/1023.lean` (`noncomputable def F`,
`theorem erdos_1023`, `erdos_kleitman`, `hunter`) and checked against
erdosproblems.com/1023. The upstream `answer(True)` is dropped; the
right-hand sides are stated directly. Union-freeness is MathlibExt's
`Finset.SubfamilyUnionFree`. Status: resolved true (follows from 447;
Erdős–Kleitman and Hunter bounds; formalized in Lean). The three
conjoined established variants are split into separate targets. -/

/-- `F n` is the maximal size of a family of subsets of `{1, …, n}` such
that no set in this family is the union of other members of the family. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {m | ∃ S ⊆ (Finset.Icc 1 n).powerset, S.SubfamilyUnionFree ∧ S.card = m}

/-- The exact asymptotic for `F` (established). -/
def exactAsymptotic : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ((fun n : ℕ => (F n : ℝ)) ~[atTop]
      (fun n : ℕ => c * 2 ^ n / (n : ℝ) ^ (1 / 2 : ℝ)))

/-- The Theta bound for `F` (established). -/
def thetaBound : Prop :=
  (fun n : ℕ => (F n : ℝ)) =Θ[atTop]
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ))

/-- The binomial form for `F` (established). -/
def binomialForm : Prop :=
  (fun n : ℕ => (F n : ℝ)) ~[atTop]
    (fun n : ℕ => (n.choose (n / 2) : ℝ))

/--
Resolved true: binomialForm follows from Kleitman's 447 bound plus the middle-layer lower bound
(SubfamilyUnionFree forbids A = union of a nonempty subfamily of other members, so an antichain
qualifies); exactAsymptotic (c = sqrt(2/pi)) and thetaBound follow from Stirling. All three
targets hold. This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target holds: Follows from binomialForm with c = sqrt(2/pi), since
binom(n, floor(n/2)) ~ sqrt(2/pi) 2^n / n^(1/2). Source: Erdős Problems #1023,
https://www.erdosproblems.com/1023; Erdős Problems #447 (Kleitman [Kl71]),
https://www.erdosproblems.com/447. Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
-/
public theorem_wanted exactAsymptotic_holds : exactAsymptotic

/--
Resolved true: binomialForm follows from Kleitman's 447 bound plus the middle-layer lower bound
(SubfamilyUnionFree forbids A = union of a nonempty subfamily of other members, so an antichain
qualifies); exactAsymptotic (c = sqrt(2/pi)) and thetaBound follow from Stirling. All three
targets hold. This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target holds: Follows from binomialForm and binom(n, floor(n/2)) ~
sqrt(2/pi) 2^n / n^(1/2); also the Erdős–Kleitman bound recorded at erdosproblems.com/1023.
Source: Erdős Problems #1023, https://www.erdosproblems.com/1023; Erdős Problems #447 (Kleitman
[Kl71]), https://www.erdosproblems.com/447. Moved from
`OpenConjectures/Combinatorics/ErdosProblem1023`.
-/
public theorem_wanted thetaBound_holds : thetaBound

/--
Resolved true: binomialForm follows from Kleitman's 447 bound plus the middle-layer lower bound
(SubfamilyUnionFree forbids A = union of a nonempty subfamily of other members, so an antichain
qualifies); exactAsymptotic (c = sqrt(2/pi)) and thetaBound follow from Stirling. All three
targets hold. This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target holds: F(n) ~ binom(n, floor(n/2)): upper bound from Kleitman's
solution of Erdős Problem 447 (a family with no member a union of others has no A ∪ B = C),
lower bound from the middle layer; recorded at erdosproblems.com/1023 and /447. Source: Erdős
Problems #1023, https://www.erdosproblems.com/1023; Erdős Problems #447 (Kleitman [Kl71]),
https://www.erdosproblems.com/447. Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
-/
public theorem_wanted binomialForm_holds : binomialForm

end MathlibExt.Combinatorics.ErdosProblem1023Wanted
