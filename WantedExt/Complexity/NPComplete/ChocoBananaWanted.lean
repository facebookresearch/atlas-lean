/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHOCO BANANA is NP-complete

Source:
C. Iwamoto and T. Tokunaga, "Choco Banana is NP-complete", IEICE Transactions on Fundamentals
of Electronics, Communications and Computer Sciences E107-A(9) (2024), 1488-1491,
doi:10.1587/transfun.2023DML0001.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Set.Card

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChocoBanana

/-!
# CHOCO BANANA is NP-complete

INSTANCE: a rectangular grid of cells, where some of the cells contain a positive number.
QUESTION: can some of the cells be painted black, the others white, so that
(1) each set of connected black cells forms a rectangle area,
(2) each set of connected white cells does not form a rectangle area (squares included), and
(3) each number equals the number of cells of the connected area containing it?

A connected area is a maximal set of same-colored cells connected through orthogonally
adjacent same-colored cells. The grid with `h` rows and `w` columns is Mathlib's grid graph
`pathGraph h □ pathGraph w` on `Fin h × Fin w`; keeping only its edges between cells of the same
color gives `areaGraph`, whose connected components are the connected areas.

The instance lists the rows of the grid, top to bottom; entry `0` is a cell without a number
and an entry `n ≥ 1` is a cell containing the number `n`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the rows of the grid, top to bottom; entry `0` is a cell without a number and
an entry `n ≥ 1` a cell containing the number `n`. -/
abbrev ChocoBananaInstance := List (List ℕ)

/-- The number of rows. -/
abbrev rows (i : ChocoBananaInstance) : ℕ := i.length

/-- The number of columns, the length of the first row. -/
abbrev cols (i : ChocoBananaInstance) : ℕ := (i.headD []).length

/-- The entry of the cell in row `p.1` and column `p.2` (`0`: no number). -/
def clue (i : ChocoBananaInstance) (p : Fin (rows i) × Fin (cols i)) : ℕ :=
  (i.getD p.1 []).getD p.2 0

/-- The grid graph: cells are adjacent when they share a side. -/
abbrev grid (h w : ℕ) : SimpleGraph (Fin h × Fin w) :=
  SimpleGraph.pathGraph h □ SimpleGraph.pathGraph w

/-- The grid edges between cells of the same color (`true`: black); its connected components
are the connected areas of the painting. -/
def areaGraph {h w : ℕ} (black : Fin h × Fin w → Bool) : SimpleGraph (Fin h × Fin w) :=
  grid h w ⊓ SimpleGraph.fromRel fun p q => black p = black q

/-- A set of cells is a rectangle area: all cells in rows `r₁ … r₂` and columns `c₁ … c₂`, for
some `r₁ ≤ r₂` and `c₁ ≤ c₂`. -/
def IsRectangle {h w : ℕ} (S : Set (Fin h × Fin w)) : Prop :=
  ∃ r₁ r₂ : Fin h, ∃ c₁ c₂ : Fin w, r₁ ≤ r₂ ∧ c₁ ≤ c₂ ∧
    S = {p | r₁ ≤ p.1 ∧ p.1 ≤ r₂ ∧ c₁ ≤ p.2 ∧ p.2 ≤ c₂}

/-- The connected area containing cell `p`. -/
def area {h w : ℕ} (black : Fin h × Fin w → Bool) (p : Fin h × Fin w) : Set (Fin h × Fin w) :=
  ((areaGraph black).connectedComponentMk p).supp

/-- Well-formedness of an instance: the grid has at least one row and one column, and every row
has the same length. -/
def WellFormed (i : ChocoBananaInstance) : Prop :=
  0 < rows i ∧ 0 < cols i ∧ ∀ row ∈ i, row.length = cols i

/-- Some painting satisfies the three rules: connected black areas are rectangles, connected
white areas are not, and every number is the size of its connected area. -/
def ChocoBananaFeasible (i : ChocoBananaInstance) : Prop :=
  ∃ black : Fin (rows i) × Fin (cols i) → Bool,
    (∀ p, black p = true → IsRectangle (area black p)) ∧
    (∀ p, black p = false → ¬ IsRectangle (area black p)) ∧
    ∀ p, clue i p ≠ 0 → (area black p).ncard = clue i p

open Classical in
/-- CHOCO BANANA as a decision problem over bitstrings. -/
noncomputable def chocoBananaDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ChocoBananaInstance) x with
  | some i => decide (WellFormed i ∧ ChocoBananaFeasible i)
  | none => false

/-- **CHOCO BANANA belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted chocoBanana_mem_NP :
    chocoBananaDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CHOCO BANANA.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Iwamoto and Tokunaga (2024), Theorem 1. -/
public theorem_wanted satDec_polyManyOneRed_chocoBanana :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chocoBananaDec

end MetaMathlibExt.Complexity.NPComplete.ChocoBanana
