/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Sentence
public import CSLibExt.Complexity.KeyTheorems.Fagin.Tableau

/-!
# What the tableau sentence says

Machine-free statement of the tableau that the sentence `Sentence.Data.tableau` describes: the
first row holds the canonical encoding of the graph, a separator and certificate bits on the
input stack (`Data.inRow`), every row follows from the previous one by the situation tables
(`Data.StepD`), and the last row accepts (`Data.TabOK`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

/-- **Horner evaluation** of the polynomial with coefficients `cs` (lowest degree first). -/
def hornerVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => c + x * hornerVal cs x

namespace Data

variable (D : Data)

/-- **Table-driven row update** of situation `i` with stack cap `H`, as in the Cook–Levin
encoding: pushed symbols, then the old cells shifted, then empty cells. -/
def tabRowD (H i : ℕ) (old : ℕ → ℕ → ℕ) (s j : ℕ) : ℕ :=
  if j < D.pl i s then D.pu i s j
  else if j < H - max (D.pl i s) (D.cn i s) + D.pl i s then old s (j - D.pl i s + D.cn i s)
  else 0

/-- **Step constraint** of a tableau with label codes `lab` and cell codes `cell`. -/
def StepD (H : ℕ) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i < D.N, D.la i = lab t → (∀ s < D.KK, ∀ r < D.d, D.wa i s r = cell t s r) →
    lab (t + 1) = D.na i ∧ ∀ s < D.KK, ∀ j < H, cell (t + 1) s j = D.tabRowD H i (cell t) s j

/-- **Input-stack code** at depth `j` of the first row, for the graph `(n, t)` and certificate
`y`: the bits of the canonical encoding of `(n, t)`, then the separator, then the certificate
bits, then empty cells. -/
def inRow (n : ℕ) (t y : List Bool) (j : ℕ) : ℕ :=
  if j < 2 * n.size + 1 + 3 * t.length then D.cBit ((Tableau.xLayout n t j).getD false)
  else if j = 2 * n.size + 1 + 3 * t.length then D.cSep
  else (y[j - (2 * n.size + 1 + 3 * t.length) - 1]?).elim 0 D.cY

/-- **An accepting tableau** with `T + 1` rows and stack cap `H` for the graph `(n, t)` and the
certificate `y`, with codes in range. -/
structure TabOK (n : ℕ) (t y : List Bool) (lab : ℕ → ℕ) (cell : ℕ → ℕ → ℕ → ℕ) (T H : ℕ) :
    Prop where
  init_lab : lab 0 = D.uInit
  init_cell : ∀ s < D.KK, ∀ j < H, cell 0 s j = if s = D.sIn then D.inRow n t y j else 0
  step : ∀ t' < T, D.StepD H lab cell t'
  acc_lab : lab T = D.uAcc
  acc_cell : cell T D.sOut 0 = D.cAcc
  lab_lt : ∀ t' ≤ T, lab t' < D.A0
  cell_lt : ∀ t' ≤ T, ∀ s < D.KK, ∀ j < H, cell t' s j < D.g

end Data

end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
