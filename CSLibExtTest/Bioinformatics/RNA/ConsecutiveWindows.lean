/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.ConsecutiveWindows

/-!
# Tests for consecutive-window MFE folding

* Four tables of closed-structure energies over `WithTop ℤ`: `V₁` with single-base blocks of
  energy `0`, `V₂` without them (`V(i, i) = ⊤`, as in Eq. (1) of the source) and with ties
  between `V(i, j)` and a split, `V₃` with a split value attained by two candidates, and `V₄`
  with finite junk below the diagonal and past the end of the sequence. Evaluated with
  `decide +kernel`: `mfe`, `splitMin`, the candidates and the closed optima, row by row.
* `provisional` on explicit lists and `rowScan` row by row, with the true table `mfe` and with
  the junk table `T₀`; the band after all rows and after some rows (`⊤` outside the filled
  rows and columns), the window energies, the row and band operation counts, the trace-back
  labels and trace-backs.
* `IsTiling` on tilings and non-tilings, `psi` with `c = 2` and with `c = 0`, `shiftEnergy` on a
  loop energy model that records positions, and `zukerBlock` on a single base, on a two-base
  hairpin and on a block that cannot be closed.
-/

@[expose] public section

namespace Cslib.Bioinformatics.RNA.ConsecutiveWindows

/-- A table of closed-structure energies on a sequence of length `6`, with single-base blocks of
energy `0` (unpaired bases); `⊤` marks the other segments. -/
def V₁ : ℕ → ℕ → WithTop ℤ
  | 0, 0 => (0 : WithTop ℤ)
  | 0, 1 => (1 : WithTop ℤ)
  | 0, 3 => ((-3 : ℤ) : WithTop ℤ)
  | 0, 5 => ((-6 : ℤ) : WithTop ℤ)
  | 1, 1 => (0 : WithTop ℤ)
  | 1, 2 => ((-2 : ℤ) : WithTop ℤ)
  | 1, 4 => ((-4 : ℤ) : WithTop ℤ)
  | 2, 2 => (0 : WithTop ℤ)
  | 2, 4 => ((-1 : ℤ) : WithTop ℤ)
  | 2, 5 => ((-5 : ℤ) : WithTop ℤ)
  | 3, 3 => (0 : WithTop ℤ)
  | 3, 4 => ((-1 : ℤ) : WithTop ℤ)
  | 4, 4 => (0 : WithTop ℤ)
  | 5, 5 => (0 : WithTop ℤ)
  | _, _ => ⊤

/-- A table on a sequence of length `6` with no single-base blocks (`V(i, i) = ⊤`), as in Eq. (1) of
the source, and the ties `V(0, 3) = V(0, 1) + W(2, 3)` and `V(0, 5) = V(0, 1) + W(2, 5)`. -/
def V₂ : ℕ → ℕ → WithTop ℤ
  | 0, 1 => ((-1 : ℤ) : WithTop ℤ)
  | 0, 3 => ((-3 : ℤ) : WithTop ℤ)
  | 0, 5 => ((-5 : ℤ) : WithTop ℤ)
  | 1, 2 => (2 : WithTop ℤ)
  | 1, 3 => (1 : WithTop ℤ)
  | 1, 5 => ((-6 : ℤ) : WithTop ℤ)
  | 2, 3 => ((-2 : ℤ) : WithTop ℤ)
  | 2, 5 => ((-4 : ℤ) : WithTop ℤ)
  | 3, 5 => ((-3 : ℤ) : WithTop ℤ)
  | 4, 5 => ((-1 : ℤ) : WithTop ℤ)
  | _, _ => ⊤

/-- A table on a sequence of length `7` with single-base blocks, where `W(0, 2) = -1` is attained by
the two splits `0` and `1`. -/
def V₃ : ℕ → ℕ → WithTop ℤ
  | 0, 0 => (0 : WithTop ℤ)
  | 0, 1 => ((-1 : ℤ) : WithTop ℤ)
  | 0, 6 => ((-4 : ℤ) : WithTop ℤ)
  | 1, 1 => (0 : WithTop ℤ)
  | 1, 2 => ((-1 : ℤ) : WithTop ℤ)
  | 2, 2 => (0 : WithTop ℤ)
  | 2, 4 => ((-1 : ℤ) : WithTop ℤ)
  | 2, 6 => (1 : WithTop ℤ)
  | 3, 3 => (0 : WithTop ℤ)
  | 3, 5 => ((-2 : ℤ) : WithTop ℤ)
  | 4, 4 => (0 : WithTop ℤ)
  | 4, 6 => ((-2 : ℤ) : WithTop ℤ)
  | 5, 5 => (0 : WithTop ℤ)
  | 6, 6 => (0 : WithTop ℤ)
  | _, _ => ⊤

/-- A table on a sequence of length `4` with finite junk entries below the diagonal (`V(1, 0)`,
`V(2, 1)`, `V(3, 2)`) and past the end (`V(3, 4)`, `V(4, 4)`). -/
def V₄ : ℕ → ℕ → WithTop ℤ
  | 0, 0 => (0 : WithTop ℤ)
  | 0, 2 => ((-3 : ℤ) : WithTop ℤ)
  | 0, 3 => ((-1 : ℤ) : WithTop ℤ)
  | 1, 0 => ((-5 : ℤ) : WithTop ℤ)
  | 1, 1 => (0 : WithTop ℤ)
  | 1, 3 => ((-2 : ℤ) : WithTop ℤ)
  | 2, 1 => ((-9 : ℤ) : WithTop ℤ)
  | 2, 2 => (0 : WithTop ℤ)
  | 3, 2 => ((-8 : ℤ) : WithTop ℤ)
  | 3, 3 => (0 : WithTop ℤ)
  | 3, 4 => ((-7 : ℤ) : WithTop ℤ)
  | 4, 4 => ((-6 : ℤ) : WithTop ℤ)
  | _, _ => ⊤

/-- A junk table of later rows (not `W`), `T₀ i j = i - 2 j`, to check which entries a row reads. -/
def T₀ (i j : ℕ) : WithTop ℤ := ((i : ℤ) - 2 * j : ℤ)

-- `mfe` (Eq. (1)) of `V₁`, row by row.
unseal mfe in
example : (List.range 6).map (mfe V₁ 0) =
    [0, 0, -2, -3, -4, -6] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₁ 1) =
    [⊤, 0, -2, -2, -4, -5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₁ 2) =
    [⊤, ⊤, 0, 0, -1, -5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₁ 3) =
    [⊤, ⊤, ⊤, 0, -1, -1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₁ 4) =
    [⊤, ⊤, ⊤, ⊤, 0, 0] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₁ 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0] := by
  decide +kernel

-- `splitMin` (Eq. (2a)) of `V₁`.
unseal mfe in
example : (List.range 6).map (splitMin V₁ 0) =
    [⊤, 0, -2, -2, -4, -5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₁ 1) =
    [⊤, ⊤, 0, -2, -3, -5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₁ 2) =
    [⊤, ⊤, ⊤, 0, -1, -1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₁ 3) =
    [⊤, ⊤, ⊤, ⊤, 0, -1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₁ 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₁ 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

-- Candidates (Definition 3) and closed optima of `V₁`, row by row.
unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₁ 0 j)) =
    [0, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₁ 0 j)) =
    [0, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₁ 1 j)) =
    [0, 1, 2, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₁ 1 j)) =
    [0, 1, 2, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₁ 2 j)) =
    [0, 1, 2, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₁ 2 j)) =
    [0, 1, 2, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₁ 3 j)) =
    [0, 1, 2, 3, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₁ 3 j)) =
    [0, 1, 2, 3, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₁ 4 j)) =
    [0, 1, 2, 3, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₁ 4 j)) =
    [0, 1, 2, 3, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₁ 5 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₁ 5 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

-- `mfe` (Eq. (1)) of `V₂`, row by row.
unseal mfe in
example : (List.range 6).map (mfe V₂ 0) =
    [⊤, -1, ⊤, -3, ⊤, -5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₂ 1) =
    [⊤, ⊤, 2, 1, ⊤, -6] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₂ 2) =
    [⊤, ⊤, ⊤, -2, ⊤, -4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₂ 3) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -3] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₂ 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₂ 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

-- `splitMin` (Eq. (2a)) of `V₂`.
unseal mfe in
example : (List.range 6).map (splitMin V₂ 0) =
    [⊤, ⊤, ⊤, -3, ⊤, -5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₂ 1) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₂ 2) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -3] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₂ 3) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₂ 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₂ 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

-- Candidates (Definition 3) and closed optima of `V₂`, row by row.
unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₂ 0 j)) =
    [0, 1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₂ 0 j)) =
    [0, 1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₂ 1 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₂ 1 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₂ 2 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₂ 2 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₂ 3 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₂ 3 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₂ 4 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₂ 4 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsCandidate V₂ 5 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 6).filter (fun j => decide (IsClosedOptimal V₂ 5 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

-- `mfe` (Eq. (1)) of `V₃`, row by row.
unseal mfe in
example : (List.range 7).map (mfe V₃ 0) =
    [0, -1, -1, -1, -2, -3, -4] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (mfe V₃ 1) =
    [⊤, 0, -1, -1, -1, -3, -3] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (mfe V₃ 2) =
    [⊤, ⊤, 0, 0, -1, -2, -2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (mfe V₃ 3) =
    [⊤, ⊤, ⊤, 0, 0, -2, -2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (mfe V₃ 4) =
    [⊤, ⊤, ⊤, ⊤, 0, 0, -2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (mfe V₃ 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0, 0] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (mfe V₃ 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, 0] := by
  decide +kernel

-- `splitMin` (Eq. (2a)) of `V₃`.
unseal mfe in
example : (List.range 7).map (splitMin V₃ 0) =
    [⊤, 0, -1, -1, -2, -3, -3] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitMin V₃ 1) =
    [⊤, ⊤, 0, -1, -1, -3, -3] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitMin V₃ 2) =
    [⊤, ⊤, ⊤, 0, 0, -2, -2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitMin V₃ 3) =
    [⊤, ⊤, ⊤, ⊤, 0, 0, -2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitMin V₃ 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0, 0] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitMin V₃ 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, 0] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitMin V₃ 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

-- Candidates (Definition 3) and closed optima of `V₃`, row by row.
unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 0 j)) =
    [0, 1, 6] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 0 j)) =
    [0, 1, 6] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 1 j)) =
    [0, 1, 2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 1 j)) =
    [0, 1, 2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 2 j)) =
    [0, 1, 2, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 2 j)) =
    [0, 1, 2, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 3 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 3 j)) =
    [0, 1, 2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 4 j)) =
    [0, 1, 2, 3, 4, 6] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 4 j)) =
    [0, 1, 2, 3, 4, 6] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 5 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 5 j)) =
    [0, 1, 2, 3, 4, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsCandidate V₃ 6 j)) =
    [0, 1, 2, 3, 4, 5, 6] := by
  decide +kernel

unseal mfe in
example : (List.range 7).filter (fun j => decide (IsClosedOptimal V₃ 6 j)) =
    [0, 1, 2, 3, 4, 5, 6] := by
  decide +kernel

-- Fourth fixture: finite junk below the diagonal and past the end of the sequence. The recursions
-- read it only at entries outside the sequence (`j < i` or `j ≥ 4`); the band never reads it.
unseal mfe in
example : (List.range 6).map (mfe V₄ 0) =
    [0, 0, -3, -3, -10, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₄ 0) =
    [⊤, 0, 0, -3, -10, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₄ 1) =
    [-5, 0, 0, -2, -8, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₄ 1) =
    [⊤, ⊤, 0, 0, -8, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₄ 2) =
    [⊤, -9, 0, 0, -7, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₄ 2) =
    [⊤, ⊤, ⊤, 0, -7, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₄ 3) =
    [⊤, ⊤, -8, 0, -7, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₄ 3) =
    [⊤, ⊤, ⊤, ⊤, -6, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (mfe V₄ 4) =
    [⊤, ⊤, ⊤, ⊤, -6, ⊤] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitMin V₄ 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 6).map (band V₄ 4 2 4 0) =
    [0, 0, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 6).map (band V₄ 4 2 4 1) =
    [⊤, 0, 0, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 6).map (band V₄ 4 2 4 2) =
    [⊤, ⊤, 0, 0, ⊤, ⊤] := by
  decide +kernel

example : (List.range 6).map (band V₄ 4 2 4 3) =
    [⊤, ⊤, ⊤, 0, ⊤, ⊤] := by
  decide +kernel

example : (List.range 6).map (band V₄ 4 2 4 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 3).map (windowEnergy V₄ 4 2) =
    [0, 0, 0] := by
  decide +kernel

-- Provisional values over explicit lists, with the true table and with the junk table `T₀`.
unseal mfe in
example : provisional V₁ (mfe V₁) 0 5 [0, 3] = -5 := by
  decide +kernel

unseal mfe in
example : provisional V₁ (mfe V₁) 0 5 [3, 0, 1] = -5 := by
  decide +kernel

unseal mfe in
example : provisional V₁ T₀ 1 4 [1, 2] = -7 := by
  decide +kernel

unseal mfe in
example : provisional V₁ T₀ 0 5 [] = ⊤ := by
  decide +kernel

unseal mfe in
example : provisional V₃ T₀ 2 6 [4, 2, 3] = -9 := by
  decide +kernel

-- One row at a time: the candidate list and the entries (unscanned columns are `⊤`).
unseal mfe in
example : (rowScan V₁ (mfe V₁) 0 6).1 = [0, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₁ (mfe V₁) 0 6).2 =
    [0, 0, -2, -3, -4, -6, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₁ (mfe V₁) 0 3).1 = [0] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₁ (mfe V₁) 0 3).2 =
    [0, 0, -2, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₁ (mfe V₁) 1 5).1 = [1, 2, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₁ (mfe V₁) 1 5).2 =
    [⊤, 0, -2, -2, -4, -5, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₁ (mfe V₁) 2 4).1 = [2, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₁ (mfe V₁) 2 4).2 =
    [⊤, ⊤, 0, 0, -1, -5, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₂ (mfe V₂) 0 6).1 = [1] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₂ (mfe V₂) 0 6).2 =
    [⊤, -1, ⊤, -3, ⊤, -5, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₂ (mfe V₂) 1 5).1 = [2, 3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₂ (mfe V₂) 1 5).2 =
    [⊤, ⊤, 2, 1, ⊤, -6, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₂ (mfe V₂) 2 4).1 = [3, 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₂ (mfe V₂) 2 4).2 =
    [⊤, ⊤, ⊤, -2, ⊤, -4, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₃ (mfe V₃) 0 7).1 = [0, 1, 6] := by
  decide +kernel

unseal mfe in
example : (List.range 8).map (rowScan V₃ (mfe V₃) 0 7).2 =
    [0, -1, -1, -1, -2, -3, -4, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₃ (mfe V₃) 2 5).1 = [2, 4] := by
  decide +kernel

unseal mfe in
example : (List.range 8).map (rowScan V₃ (mfe V₃) 2 5).2 =
    [⊤, ⊤, 0, 0, -1, -2, -2, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₁ T₀ 0 6).1 = [0] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₁ T₀ 0 6).2 =
    [0, -1, -3, -5, -7, -9, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₁ T₀ 1 4).1 = [1] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (rowScan V₁ T₀ 1 4).2 =
    [⊤, 0, -2, -4, -6, ⊤, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₃ T₀ 0 5).1 = [0] := by
  decide +kernel

unseal mfe in
example : (List.range 8).map (rowScan V₃ T₀ 0 5).2 =
    [0, -1, -3, -5, -7, ⊤, ⊤, ⊤] := by
  decide +kernel

unseal mfe in
example : (rowScan V₃ T₀ 3 4).1 = [3] := by
  decide +kernel

unseal mfe in
example : (List.range 8).map (rowScan V₃ T₀ 3 4).2 =
    [⊤, ⊤, ⊤, 0, -4, -6, -8, ⊤] := by
  decide +kernel

-- The band, filled rows and `⊤` elsewhere, after all rows and after two rows.
example : (List.range 7).map (band V₁ 6 3 6 0) =
    [0, 0, -2, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 6 1) =
    [⊤, 0, -2, -2, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 6 2) =
    [⊤, ⊤, 0, 0, -1, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 6 3) =
    [⊤, ⊤, ⊤, 0, -1, -1, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 6 4) =
    [⊤, ⊤, ⊤, ⊤, 0, 0, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 6 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 6 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 1) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 2) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 3) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 4) =
    [⊤, ⊤, ⊤, ⊤, 0, 0, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₁ 6 3 2 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 0) =
    [⊤, -1, ⊤, -3, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 1) =
    [⊤, ⊤, 2, 1, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 2) =
    [⊤, ⊤, ⊤, -2, ⊤, -4, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 3) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -3, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 4) =
    [⊤, ⊤, ⊤, ⊤, ⊤, -1, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 7).map (band V₂ 6 4 6 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 0) =
    [0, -1, -1, -1, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 1) =
    [⊤, 0, -1, -1, -1, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 2) =
    [⊤, ⊤, 0, 0, -1, -2, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 3) =
    [⊤, ⊤, ⊤, 0, 0, -2, -2, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 4) =
    [⊤, ⊤, ⊤, ⊤, 0, 0, -2, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0, 0, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, 0, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 4 7 7) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 0) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 1) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 2) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 3) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 4) =
    [⊤, ⊤, ⊤, ⊤, 0, 0, ⊤, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 5) =
    [⊤, ⊤, ⊤, ⊤, ⊤, 0, 0, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 6) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, 0, ⊤] := by
  decide +kernel

example : (List.range 8).map (band V₃ 7 2 3 7) =
    [⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤] := by
  decide +kernel

-- Window energies (lines 8–9).
example : (List.range 4).map (windowEnergy V₁ 6 3) =
    [-2, -2, -1, -1] := by
  decide +kernel

example : (List.range 3).map (windowEnergy V₁ 6 4) =
    [-3, -4, -5] := by
  decide +kernel

example : (List.range 4).map (windowEnergy V₂ 6 3) =
    [⊤, 1, ⊤, -3] := by
  decide +kernel

example : (List.range 3).map (windowEnergy V₂ 6 4) =
    [-3, ⊤, -4] := by
  decide +kernel

example : (List.range 4).map (windowEnergy V₃ 7 4) =
    [-1, -1, -2, -2] := by
  decide +kernel

example : (List.range 7).map (windowEnergy V₃ 7 1) =
    [0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

-- Operation counts of rows and of the band.
example : (List.range 6).map (fun i => rowCost V₁ (band V₁ 6 3 6) i (min 3 (6 - i))) =
    [5, 6, 5, 6, 3, 1] := by
  decide +kernel

example : bandCost V₁ 6 3 6 = 26 := by
  decide +kernel

example : (List.range 6).map (fun i => rowCost V₂ (band V₂ 6 4 6) i (min 4 (6 - i))) =
    [6, 7, 6, 3, 2, 1] := by
  decide +kernel

example : bandCost V₂ 6 4 6 = 25 := by
  decide +kernel

example : (List.range 7).map (fun i => rowCost V₃ (band V₃ 7 4 7) i (min 4 (7 - i))) =
    [9, 9, 8, 8, 5, 3, 1] := by
  decide +kernel

example : bandCost V₃ 7 4 7 = 43 := by
  decide +kernel

example : rowCost V₁ T₀ 0 6 = 11 := by
  decide +kernel

example : bandCost V₃ 7 4 3 = 9 := by
  decide +kernel

-- Trace-back labels and trace-backs.
unseal mfe in
example : (List.range 6).map (splitLabel V₁ 0) =
    [none, some 0, some 0, none, some 0, none] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitLabel V₁ 1) =
    [none, none, none, some 2, none, some 1] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitLabel V₁ 2) =
    [none, none, none, some 2, none, none] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitLabel V₁ 3) =
    [none, none, none, none, none, some 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitLabel V₁ 4) =
    [none, none, none, none, none, some 4] := by
  decide +kernel

unseal mfe in
example : (List.range 6).map (splitLabel V₁ 5) =
    [none, none, none, none, none, none] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 0) =
    [none, none, some 0, some 0, some 1, some 0, none] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 1) =
    [none, none, none, some 2, some 1, some 2, some 2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 2) =
    [none, none, none, some 2, none, some 2, some 2] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 3) =
    [none, none, none, none, some 3, none, some 3] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 4) =
    [none, none, none, none, none, some 4, none] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 5) =
    [none, none, none, none, none, none, some 5] := by
  decide +kernel

unseal mfe in
example : (List.range 7).map (splitLabel V₃ 6) =
    [none, none, none, none, none, none, none] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₃ 0 3 = [(0, 0), (1, 2), (3, 3)] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₃ 1 6 = [(1, 2), (3, 3), (4, 6)] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₃ 0 4 = [(0, 1), (2, 4)] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₃ 0 6 = [(0, 6)] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₃ 2 6 = [(2, 2), (3, 3), (4, 6)] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₁ 1 5 = [(1, 1), (2, 5)] := by
  decide +kernel

unseal mfe traceback in
example : traceback V₁ 0 5 = [(0, 5)] := by
  decide +kernel

-- `ψ(L) = b ∑_{q = 1}^{L} q^{-c}`: with `c = 2` (`ψ = 2 (1 + 1/4 + 1/9)`) and with `c = 0` (one per
-- term, so `ψ = b L`).
example : psi 2 2 3 = 49 / 18 := by
  norm_num [psi, Finset.sum_Icc_succ_top, Real.rpow_neg, Real.rpow_two]

example : psi 3 0 4 = 12 := by
  norm_num [psi, Finset.sum_Icc_succ_top]

-- Tilings of an interval by consecutive blocks.
example : IsTiling 0 5 [(0, 1), (2, 2), (3, 5)] := by
  simp [IsTiling]

example : IsTiling 3 3 [(3, 3)] := by
  simp [IsTiling]

example : ¬ IsTiling 0 5 [(0, 1), (3, 5)] := by
  simp [IsTiling]

example : ¬ IsTiling 0 5 [] := by
  simp [IsTiling]

example : ¬ IsTiling 0 5 [(0, 5), (6, 6)] := by
  simp [IsTiling]

example : ¬ IsTiling 1 5 [(0, 5)] := by
  simp [IsTiling]

example : ¬ IsTiling 1 5 [(0, 2), (3, 5)] := by
  simp [IsTiling]

example : ¬ IsTiling 0 5 [(0, 0), (1, 4)] := by
  simp [IsTiling]

example : ¬ IsTiling 0 5 [(0, 3), (4, 2), (3, 5)] := by
  simp [IsTiling]

example : ¬ IsTiling 0 5 [(0, 5), (6, 5)] := by
  simp [IsTiling]

example : ¬ IsTiling 5 3 [(5, 3)] := by
  simp [IsTiling]

/-- A loop energy model whose energies record their positions: `hairpin i j = 10 i + j`,
`interior i j k l = 1000 i + 100 j + 10 k + l`, and multiloop parameters `1`, `2`, `3`. -/
noncomputable def E₀ : Zuker.LoopEnergy where
  hairpin i j := 10 * i + j
  interior i j k l := 1000 * i + 100 * j + 10 * k + l
  multiA := 1
  multiB := 2
  multiC := 3

-- The shifted energy model reads `E₀` at positions moved by the shift.
example : (shiftEnergy E₀ 3).hairpin 1 2 = 45 := by
  norm_num [shiftEnergy, E₀]

example : (shiftEnergy E₀ 2).interior 0 5 1 4 = 2736 := by
  norm_num [shiftEnergy, E₀]

example : (shiftEnergy E₀ 7).multiA = 1 ∧ (shiftEnergy E₀ 7).multiB = 2 ∧
    (shiftEnergy E₀ 7).multiC = 3 := by
  norm_num [shiftEnergy, E₀]

-- Blocks of the exterior loop: a single base has energy `0`, and a two-base block that can be
-- closed (minimum hairpin `0`) is its hairpin, read at its own positions.
example : zukerBlock (fun _ _ : Unit => True) 0 [(), (), ()] E₀ 1 1 = 0 := by
  rw [zukerBlock, ite_eq_left rfl]

example : zukerBlock (fun _ _ : Unit => True) 0 [(), (), ()] E₀ 1 2 = ((12 : ℝ) : WithTop ℝ) := by
  rw [zukerBlock, ite_eq_right (by decide), Zuker.zukerVW]
  dsimp only
  rw [ite_eq_left (by decide), min_eq_left (le_min ?_ ?_)]
  · norm_num [E₀]
  · refine Finset.le_inf fun a _ => Finset.le_inf fun d _ => ?_
    rw [ite_eq_right (by omega)]
    exact le_top
  · refine Finset.le_inf fun a _ => ?_
    rw [ite_eq_right (by omega)]
    exact le_top

-- A block whose ends cannot pair (the third position lies outside the sequence) is `⊤`.
example : zukerBlock (fun _ _ : Unit => True) 0 [(), ()] E₀ 0 2 = ⊤ := by
  rw [zukerBlock, ite_eq_right (by decide), Zuker.zukerVW]
  dsimp only
  rw [ite_eq_right (by decide)]

end Cslib.Bioinformatics.RNA.ConsecutiveWindows
