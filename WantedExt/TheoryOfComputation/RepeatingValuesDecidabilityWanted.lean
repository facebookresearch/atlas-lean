/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.RepeatingValues
public import Mathlib.Computability.RE

@[expose] public section

namespace Cslib.Logic.RepeatingValuesWanted

open Cslib.Logic.LRV

/-- Countable variable names, with environment names on the left and system names on the right. -/
abbrev GameFormula := Formula (ℕ ⊕ ℕ) (ℕ ⊕ ℕ)

/-- Encode a variable name together with its owner. -/
def codeVariable : ℕ ⊕ ℕ → ℕ
  | .inl n => 2 * n
  | .inr n => 2 * n + 1

/-- Encode a signed temporal offset. -/
def codeInteger : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Gödel numbering of LRV formulas by distinct constructor tags and natural-number pairing.
Variable ownership, signed offsets, obligation direction, comparison and guards are encoded. -/
def codeFormula : GameFormula → ℕ
  | .atom q => Nat.pair 0 (codeVariable q)
  | .top => Nat.pair 1 0
  | .offsetEq x j y =>
      Nat.pair 2 (Nat.pair (codeVariable x) (Nat.pair (codeInteger j) (codeVariable y)))
  | .obligation d c x p y =>
      Nat.pair 3 (Nat.pair (if d = .past then 1 else 0)
        (Nat.pair (if c = .different then 1 else 0)
          (Nat.pair (codeVariable x) (Nat.pair (codeFormula p) (codeVariable y)))))
  | .neg p => Nat.pair 4 (codeFormula p)
  | .conj p q => Nat.pair 5 (Nat.pair (codeFormula p) (codeFormula q))
  | .next p => Nat.pair 6 (codeFormula p)
  | .prev p => Nat.pair 7 (codeFormula p)
  | .until p q => Nat.pair 8 (Nat.pair (codeFormula p) (codeFormula q))
  | .since p q => Nat.pair 9 (Nat.pair (codeFormula p) (codeFormula q))

/-- `LRV[⊤, ←]`: truth guards and past obligations, allowing both comparisons and all
ordinary temporal operators and signed-offset equality tests. -/
def pastFragment : Fragment :=
  ⟨true, false, false, true⟩

/-- Every Boolean variable occurring in the formula, including in obligation guards,
belongs to the environment. -/
def environmentBooleansOnly : GameFormula → Prop
  | .atom q => q.isLeft = true
  | .top | .offsetEq _ _ _ => True
  | .obligation _ _ _ p _ => environmentBooleansOnly p
  | .neg p | .next p | .prev p => environmentBooleansOnly p
  | .conj p q | .until p q | .since p q =>
      environmentBooleansOnly p ∧ environmentBooleansOnly q

/-- Winning-strategy existence for single-sided `LRV[⊤, ←]` games is decidable over any
infinite data domain. More precisely, the set of codes of formulas in this fragment
that mention only environment Boolean variables and system data variables and admit a
winning system strategy is computable. The ownership restrictions include the source's
condition that no system Boolean variable occurs (§5). Each formula has finite syntax over
countable variable names; ownership is included in its code. Invalid codes are rejected.

The imported LRV syntax and semantics extend `Cslib.LTL.Formula` and
`Cslib.LTL.Word.Satisfies` via `Formula.ofLTL` and `Formula.satisfies_ofLTL`.
In `Game.HasWinningStrategy`, the environment moves first, the system sees its current
valuation, and the resulting infinite word must satisfy the formula at zero (the source's
position one) against every environment strategy. The proof reduces to decidable
single-sided games on vector addition systems with states.

Source: D. Figueira, A. Majumdar and M. Praveen, "Playing with Repetitions in Data Words
Using Energy Games", Logical Methods in Computer Science 16(3):1 (2020),
doi:10.23638/LMCS-16(3:1)2020; arXiv:1802.07435v7, §§2–3 and 5. -/
public theorem_wanted single_sided_lrv_past_decidable (D : Type*) [Infinite D] :
    ComputablePred (fun n : ℕ => ∃ φ : GameFormula,
      codeFormula φ = n ∧ φ.InFragment pastFragment ∧ φ.SingleSided ∧
        environmentBooleansOnly φ ∧ Game.HasWinningStrategy D φ)

end Cslib.Logic.RepeatingValuesWanted
