/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.PenultsOfTak.CrossNonempty
public import MathlibExt.GameTheory.PenultsOfTak.DualPenultBound
public import MathlibExt.GameTheory.PenultsOfTak.FifthBound
public import MathlibExt.GameTheory.PenultsOfTak.LargestPenult
public import MathlibExt.GameTheory.PenultsOfTak.SnakePenult
public import MathlibExt.GameTheory.PenultsOfTak.TicParity
public import MathlibExt.GameTheory.PenultsOfTak.VariableDiamond
public import MathlibExt.GameTheory.PenultsOfTak.WeightedCrossBound
public import MathlibExt.GameTheory.PenultsOfTakImpartialTakNotFirstPlayerWinsOfEven

/-! # Remaining targets concerning penults of Impartial Tak -/

namespace MetaMathlibExt

@[expose] public section

/-- **Every Thick Cross holds three tokens of an Impartial Tak penult.** Impartial Tak is the
placement game on the $n \times n$ board whose play ends once the tokens contain a road. Index the
rows and columns by $0, \dots, n - 1$, let $S$ be an Impartial Tak penult on the $n \times n$
board, and let $r, c$ be natural numbers with $r + 4 \le n$ and $c + 4 \le n$. The Thick Cross at
$(r, c)$ is the $4 \times 4$ window of cells in rows $r, \dots, r + 3$ and columns
$c, \dots, c + 3$ with its four corners $(r, c)$, $(r, c + 3)$, $(r + 3, c)$ and
$(r + 3, c + 3)$ removed. Then at least $3$ cells of the Thick Cross belong to $S$.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 11 (`integers-2025-G1-prop-11`). -/
public theorem_wanted impartialTak_penult_thickCross {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : placementPenult takHasRoad S) {r c : ℕ} (hr : r + 4 ≤ n) (hc : c + 4 ≤ n) :
    3 ≤ (S.filter fun p => r ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < r + 4 ∧ c ≤ (p.2 : ℕ) ∧
      (p.2 : ℕ) < c + 4 ∧
      ¬(((p.1 : ℕ) = r ∨ (p.1 : ℕ) = r + 3) ∧ ((p.2 : ℕ) = c ∨ (p.2 : ℕ) = c + 3))).card

end

end MetaMathlibExt
