/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Lattice.Nat

/-! # Conflict-free row splits and minimum uncovering branchings -/

@[expose] public section

namespace WantedExt.Biology.ConflictFreeRowSplitsWanted

open Cslib.Computability.RealExpRAM

/-- Finite binary matrices, retaining the indices of repeated rows and columns. -/
abbrev BinaryMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) Bool

/-- A column support is a set of original row indices. -/
def columnSupport {m n : ℕ} (M : BinaryMatrix m n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => M i j = true

/-- Distinct supports are the vertices of the containment digraph. -/
def vertices {m n : ℕ} (M : BinaryMatrix m n) : Finset (Finset (Fin m)) :=
  Finset.univ.image (columnSupport M)

/-- No pair of columns exhibits all three patterns `11`, `10`, and `01`. -/
def ConflictFree {m n : ℕ} (M : BinaryMatrix m n) : Prop :=
  ¬ ∃ (a b : Fin n) (x y z : Fin m),
    M x a = true ∧ M x b = true ∧ M y a = true ∧ M y b = false ∧
      M z a = false ∧ M z b = true

/-- Replacement rows are indexed separately, even when their binary vectors coincide. -/
structure RowSplit (m n : ℕ) where
  rowCount : ℕ
  matrix : BinaryMatrix rowCount n
  owner : Fin rowCount → Fin m

/-- The fibres of `owner` partition replacement rows; their bitwise OR is the original row.
An empty fibre has all-zero OR, as in the source's `B`-split construction. -/
def IsRowSplit {m n : ℕ} (M : BinaryMatrix m n) (S : RowSplit m n) : Prop :=
  ∀ i j, M i j = true ↔ ∃ r, S.owner r = i ∧ S.matrix r j = true

/-- Number of different binary vectors among the replacement rows. -/
def distinctRowCount {m n : ℕ} (S : RowSplit m n) : ℕ :=
  (Finset.univ.image S.matrix).card

/-- Arcs are directed from a strictly smaller support to a larger one, with at most one
selected outgoing arc per vertex. -/
def IsBranching {m n : ℕ} (M : BinaryMatrix m n)
    (B : Finset (Finset (Fin m) × Finset (Fin m))) : Prop :=
  (∀ e ∈ B, e.1 ∈ vertices M ∧ e.2 ∈ vertices M ∧ e.1 ⊂ e.2) ∧
    ∀ u v w, (u, v) ∈ B → (u, w) ∈ B → v = w

/-- Pairs `(r,v)` with `r ∈ v` and no selected incoming neighbour containing `r`. -/
noncomputable def uncoveredPairs {m n : ℕ} (M : BinaryMatrix m n)
    (B : Finset (Finset (Fin m) × Finset (Fin m))) : Finset (Fin m × Finset (Fin m)) := by
  classical
  exact (Finset.univ.product (vertices M)).filter fun p =>
    p.1 ∈ p.2 ∧ ∀ u, (u, p.2) ∈ B → p.1 ∉ u

/-- Vertices with at least one uncovered element. -/
noncomputable def irreducibleVertices {m n : ℕ} (M : BinaryMatrix m n)
    (B : Finset (Finset (Fin m) × Finset (Fin m))) : Finset (Finset (Fin m)) :=
  (uncoveredPairs M B).image Prod.snd

/-- Minimum total number of rows in a conflict-free row split. -/
noncomputable def gamma {m n : ℕ} (M : BinaryMatrix m n) : ℕ :=
  sInf {q | ∃ S : RowSplit m n, IsRowSplit M S ∧ ConflictFree S.matrix ∧ S.rowCount = q}

/-- Minimum number of distinct rows in a conflict-free row split. -/
noncomputable def eta {m n : ℕ} (M : BinaryMatrix m n) : ℕ :=
  sInf {q | ∃ S : RowSplit m n, IsRowSplit M S ∧ ConflictFree S.matrix ∧
    distinctRowCount S = q}

/-- Minimum uncovered-pair count over branchings. -/
noncomputable def beta {m n : ℕ} (M : BinaryMatrix m n) : ℕ :=
  sInf {q | ∃ B, IsBranching M B ∧ (uncoveredPairs M B).card = q}

/-- Minimum irreducible-vertex count over branchings. -/
noncomputable def zeta {m n : ℕ} (M : BinaryMatrix m n) : ℕ :=
  sInf {q | ∃ B, IsBranching M B ∧ (irreducibleVertices M B).card = q}

/-- The existing arithmetic RAM restricted to its ordinary arithmetic instructions. -/
def ArithmeticProgram (code : List Instruction) : Prop :=
  ∀ a b, Instruction.exp a b ∉ code

/-- A bounded run must actually halt and satisfy the required output relation. -/
def RunsWithin (code : List Instruction) (input : ℕ → ℝ) (bound : ℝ)
    (post : (ℕ → ℝ) → Prop) : Prop :=
  ∃ (t : ℕ) (output : ℕ → ℝ), run code t 0 input = some output ∧
    (t : ℝ) ≤ bound ∧ post output

/-- Row-major binary entries starting at `base`. -/
def EncodesMatrix {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (M : BinaryMatrix m n) : Prop :=
  ∀ i j, mem (base + i.val * n + j.val) = ((M i j).toNat : ℝ)

/-- Input dimensions occupy cells `64,65`, followed by the original matrix.
Cells below `64` are available as work registers. -/
def EncodesOriginal {m n : ℕ} (mem : ℕ → ℝ) (M : BinaryMatrix m n) : Prop :=
  mem 64 = m ∧ mem 65 = n ∧ EncodesMatrix 66 mem M

/-- A split is encoded by its row count, row-major matrix, and original-row owner indices. -/
def EncodesSplit {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (S : RowSplit m n) : Prop :=
  mem base = S.rowCount ∧ EncodesMatrix (base + 1) mem S.matrix ∧
    ∀ r, mem (base + 1 + S.rowCount * n + r.val) = (S.owner r).val

/-- A branching is encoded by `k`, one representative column per support, and `k` parent
pointers. Pointer `0` means no outgoing arc; pointer `j+1` selects the support numbered `j`. -/
def EncodesBranching {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (M : BinaryMatrix m n)
    (B : Finset (Finset (Fin m) × Finset (Fin m))) : Prop :=
  ∃ (k : ℕ) (cols : Fin k → Fin n),
    (vertices M).card = k ∧ Function.Injective (fun i => columnSupport M (cols i)) ∧
    Finset.univ.image (fun i => columnSupport M (cols i)) = vertices M ∧
    mem base = k ∧ (∀ i, mem (base + 1 + i.val) = (cols i).val) ∧
    (∀ i : Fin k, ∃ p : ℕ, p ≤ k ∧ mem (base + 1 + k + i.val) = p) ∧
    ∀ i j, (columnSupport M (cols i), columnSupport M (cols j)) ∈ B ↔
      mem (base + 1 + k + i.val) = (j.val + 1 : ℕ)

/-- Source convention for `ω`: an exponent with a uniform `O(d^ω)` algorithm for
multiplying two binary `d × d` matrices. Outputs are their ordinary arithmetic product;
all costs use the same unit-cost arithmetic RAM without exponential instructions. -/
def BinaryMatrixMultiplicationExponent (ω : ℝ) : Prop :=
  ∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
    ∀ (d : ℕ) (A B : BinaryMatrix d d) (input : ℕ → ℝ),
      input 64 = d → EncodesMatrix 65 input A →
      EncodesMatrix (65 + d * d) input B →
      RunsWithin code input (C * (1 + (d : ℝ) ^ ω)) fun output =>
        ∀ i j, output (i.val * d + j.val) =
          ((A.map fun b => (b.toNat : ℝ)) * (B.map fun b => (b.toNat : ℝ))) i j

/-- Conflict-free row splits are equivalent to uncovering and irreducing branchings.
A uniform algorithm transforms every branching into a split with exactly `|U(B)|` rows and
`|I(B)|` distinct rows in `O(kmn)` time. Conversely, a uniform algorithm transforms every
conflict-free split with `m'` rows into a branching with uncovered and irreducible counts
bounded by its total and distinct row counts, in `O(mn + m'k² + k^ω)` time. Consequently
`gamma = beta` and `eta = zeta` for every finite binary matrix.

Time means instruction dispatches in the existing arithmetic RAM, excluding `exp`.
The constants are uniform in all dimensions and inputs. The additive `1` accommodates empty
instances. Branching vertices are encoded by representative columns, with arbitrary ordering;
this identifies repeated columns and keeps empty supports. Split rows retain multiplicity;
an all-zero original row may have an empty replacement family, consistent with the source's
`B`-split. No positivity or distinctness restriction is placed on original rows or columns.
The hypothesis on `ω` is the source's matrix multiplication condition.

Source: A. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu,
"Perfect phylogenies via branchings in acyclic digraphs and a generalization of Dilworth's
theorem", arXiv:1701.05492 (2017), Sections 1–2, Theorem 2.1 and Definition 2.2,
https://doi.org/10.48550/arXiv.1701.05492; ACM Transactions on Algorithms 14 (2018),
https://doi.org/10.1145/3182178. -/
public theorem_wanted conflictFreeRowSplits_eq_minimumUncoveringBranchings
    (ω : ℝ) (hω : BinaryMatrixMultiplicationExponent ω) :
    (∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
      ∀ (m n k : ℕ) (M : BinaryMatrix m n)
        (hk : (vertices M).card = k) (B : Finset (Finset (Fin m) × Finset (Fin m)))
        (hB : IsBranching M B) (input : ℕ → ℝ),
        EncodesOriginal input M → EncodesBranching (66 + m * n) input M B →
        RunsWithin code input (C * (1 + (k * m * n : ℕ))) fun output =>
          ∃ S : RowSplit m n, EncodesSplit 0 output S ∧ IsRowSplit M S ∧
            ConflictFree S.matrix ∧ S.rowCount = (uncoveredPairs M B).card ∧
            distinctRowCount S = (irreducibleVertices M B).card) ∧
    (∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
      ∀ (m n k : ℕ) (M : BinaryMatrix m n)
        (hk : (vertices M).card = k) (S : RowSplit m n)
        (hS : IsRowSplit M S) (hcf : ConflictFree S.matrix) (input : ℕ → ℝ),
        EncodesOriginal input M → EncodesSplit (66 + m * n) input S →
        RunsWithin code input (C * (1 + (m * n + S.rowCount * k ^ 2 : ℕ) +
          (k : ℝ) ^ ω)) fun output =>
          ∃ B : Finset (Finset (Fin m) × Finset (Fin m)),
            EncodesBranching 0 output M B ∧ IsBranching M B ∧
            (uncoveredPairs M B).card ≤ S.rowCount ∧
            (irreducibleVertices M B).card ≤ distinctRowCount S) ∧
    (∀ (m n : ℕ) (M : BinaryMatrix m n), gamma M = beta M ∧ eta M = zeta M)

end WantedExt.Biology.ConflictFreeRowSplitsWanted
