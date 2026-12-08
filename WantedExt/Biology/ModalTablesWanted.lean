/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Basic.Real.Basic
public import WantedExt.Biology.QuaternaryScoreWanted

@[expose] public section

namespace WantedExt.Biology.ModalTablesWanted

open Finset WantedExt.Biology.QuaternaryScoreWanted

def correctnessScore3 (t : Matrix (Fin 3) (Fin 3) ℕ) : ℤ :=
  (t 0 0 : ℤ) + t 1 1 - ((t 0 1 : ℤ) + t 1 0)

noncomputable def tableProb3 (t : Matrix (Fin 3) (Fin 3) ℕ) : ℝ :=
  1 / ∏ a : Fin 3, ∏ b : Fin 3, (Nat.factorial (t a b) : ℝ)

def sigma1 (t : Matrix (Fin 3) (Fin 3) ℕ) : Matrix (Fin 3) (Fin 3) ℕ :=
  fun a b =>
    if a = 0 ∧ b = 1 then t a b + 1
    else if a = 1 ∧ b = 0 then t a b - 1
    else if a = 0 ∧ b = 2 then t a b - 1
    else if a = 1 ∧ b = 2 then t a b + 1
    else if a = 2 ∧ b = 0 then t a b + 1
    else if a = 2 ∧ b = 1 then t a b - 1
    else t a b

def fixedScoreClass (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ) :
    Set (Matrix (Fin 3) (Fin 3) ℕ) :=
  {t | HasMargins 3 3 t q n ∧ correctnessScore3 t = S ∧ t 0 0 = cPP ∧ t 1 1 = cMM}

/-- **At most two modal tables in a fixed-score class.** For `3 x 3` prediction-observation
tables with rows `q+`, `q-`, `q0` (predicted up, down, unregulated), columns `n+`, `n-`, `n0`
(observed up, down, unchanged), fixed margins, and null probability `P(T)` proportional to
`1 / ∏_{a,b} n_{ab}! `, let `S(T) = n_{++} + n_{--} - n_{+-} - n_{-+}` be the correctness score
and `M[S, n_{++}, n_{--}]` the tables with given score `S` and given cells `n_{++}`, `n_{--}`.
The move `sigma1` preserves the margins, `S`, `n_{++}` and `n_{--}`, steps `n_{-+}` down by
one, and consecutive tables differ by `sigma1`, so each class is a one-parameter family indexed
by `n_{-+}`. In every class there are at most two tables of maximal probability; two maxima are
adjacent (differ by one application of `sigma1`); the probability is unimodal along the family.

The statement formalizes the unnormalized weight `1 / ∏ cell! `, whose maximizers coincide with
the null's modes at fixed margins. The preservation claim carries the explicit side condition
that the decremented cells are positive, left implicit by the page's move formula.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Model", Definitions 1-2, Theorem 1 and Eqs. (9)-(10),
https://doi.org/10.1186/s12859-016-1181-8. -/
public theorem_wanted atMostTwo_modal_tables (q n : Fin 3 → ℕ) (S : ℤ) (cPP cMM : ℕ) :
  (∀ t ∈ fixedScoreClass q n S cPP cMM,
    1 ≤ t 1 0 → 1 ≤ t 0 2 → 1 ≤ t 2 1 →
      sigma1 t ∈ fixedScoreClass q n S cPP cMM ∧ (sigma1 t) 1 0 + 1 = t 1 0) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    a 1 0 = b 1 0 → a = b) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    ∀ k : ℕ, a 1 0 ≤ k → k ≤ b 1 0 →
      ∃ c ∈ fixedScoreClass q n S cPP cMM, c 1 0 = k) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    a 1 0 = b 1 0 + 1 → sigma1 a = b) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    ∀ c ∈ fixedScoreClass q n S cPP cMM,
      (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 a) →
      (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 b) →
      (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 c) →
        a = b ∨ b = c ∨ a = c) ∧
  (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
    (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 a) →
    (∀ t ∈ fixedScoreClass q n S cPP cMM, tableProb3 t ≤ tableProb3 b) →
      a ≠ b → sigma1 a = b ∨ sigma1 b = a) ∧
  ∃ m : ℕ,
    (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
      a 1 0 ≤ b 1 0 → b 1 0 ≤ m → tableProb3 a ≤ tableProb3 b) ∧
    (∀ a ∈ fixedScoreClass q n S cPP cMM, ∀ b ∈ fixedScoreClass q n S cPP cMM,
      m ≤ a 1 0 → a 1 0 ≤ b 1 0 → tableProb3 b ≤ tableProb3 a)

end WantedExt.Biology.ModalTablesWanted
