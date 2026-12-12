/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import MathlibExt.Combinatorics.ConflictFreeRowSplit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-!
# Running times of the conflict-free row split and uncovering branching correspondence

`Matrix.conflictFreeRowSplit_branching_correspondence` proves Theorem 2.1 of Hujdurović, Husić,
Milanič, Rizzi and Tomescu (2018) without its running times. The wanted statement here adds them,
for the unit-cost real RAM of `Cslib.Computability.RealExpRAM` without its `exp` instruction,
with matrices, row splits and branchings encoded in its memory.
-/

@[expose] public section

namespace WantedExt.Biology.ConflictFreeRowSplitsWanted

open Cslib.Computability.RealExpRAM

/-- **Arithmetic program.** A program of the unit-cost real RAM `RealExpRAM` (memory cells
indexed by `ℕ` holding reals; instructions: load a natural-number literal, indirect read and
write through a cell holding a natural number, `+`, `-`, `×`, real division, a comparison branch
`≤`, `exp` and `halt`) that contains no `exp` instruction. -/
def ArithmeticProgram (code : List Instruction) : Prop :=
  ∀ a b, Instruction.exp a b ∉ code

/-- **Bounded run.** Started at instruction `0` with memory `input`, the program `code` halts
after at most `bound` executed instructions, the final `halt` included, and its final memory
satisfies `post`. -/
def RunsWithin (code : List Instruction) (input : ℕ → ℝ) (bound : ℝ)
    (post : (ℕ → ℝ) → Prop) : Prop :=
  ∃ (t : ℕ) (output : ℕ → ℝ), run code t 0 input = some output ∧
    (t : ℝ) ≤ bound ∧ post output

/-- **Matrix encoding.** The binary matrix `M` with `m` rows and `n` columns is stored row by
row from cell `base`: entry `(i, j)` is at cell `base + i n + j`, as `1` for `true` and `0` for
`false`. -/
def EncodesMatrix {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (M : Matrix (Fin m) (Fin n) Bool) : Prop :=
  ∀ i j, mem (base + i.val * n + j.val) = ((M i j).toNat : ℝ)

/-- **Input encoding.** Cells `64` and `65` hold `m` and `n`, and the matrix `M` is stored row by
row from cell `66`; cells below `64` are free as work registers. -/
def EncodesOriginal {m n : ℕ} (mem : ℕ → ℝ) (M : Matrix (Fin m) (Fin n) Bool) : Prop :=
  mem 64 = m ∧ mem 65 = n ∧ EncodesMatrix 66 mem M

/-- **Row split encoding.** A matrix `M'` with `m'` rows and `n` columns and a map `p` from its
rows to the `m` rows of the original matrix are stored from cell `base`: cell `base` holds `m'`,
the matrix `M'` follows row by row from cell `base + 1`, and cell `base + 1 + m' n + r` holds
`p r`. -/
def EncodesSplit {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool)
    (p : Fin m' → Fin m) : Prop :=
  mem base = m' ∧ EncodesMatrix (base + 1) mem M' ∧
    ∀ r, mem (base + 1 + m' * n + r.val) = (p r).val

/-- **Branching encoding.** A digraph `B` on the column supports of `M` is stored from cell
`base` by the number `k` of distinct column supports (cell `base`), one representative column
`cols i` for each support (cells `base + 1 + i`), listing every support once, and `k` parent
pointers (cells `base + 1 + k + i`): pointer `0` means that support `i` has no outgoing arc, and
pointer `j + 1` means that `B` has the arc from support `i` to support `j` and no other arc from
support `i`. -/
def EncodesBranching {m n : ℕ} (base : ℕ) (mem : ℕ → ℝ) (M : Matrix (Fin m) (Fin n) Bool)
    (B : Digraph M.colSupports) : Prop :=
  ∃ (k : ℕ) (cols : Fin k → Fin n),
    M.colSupports.card = k ∧ Function.Injective (fun i => M.colSupport (cols i)) ∧
    Finset.univ.image (fun i => M.colSupport (cols i)) = M.colSupports ∧
    mem base = k ∧ (∀ i, mem (base + 1 + i.val) = (cols i).val) ∧
    (∀ i : Fin k, ∃ q : ℕ, q ≤ k ∧ mem (base + 1 + k + i.val) = q) ∧
    ∀ i j, B.Adj ⟨M.colSupport (cols i), M.colSupport_mem_colSupports (cols i)⟩
        ⟨M.colSupport (cols j), M.colSupport_mem_colSupports (cols j)⟩ ↔
      mem (base + 1 + k + i.val) = (j.val + 1 : ℕ)

/-- **Binary matrix multiplication exponent.** `ω` is such an exponent when one arithmetic
program multiplies any two binary `d × d` matrices, given `d` at cell `64` and the two matrices
row by row from cells `65` and `65 + d²`, in at most `C (1 + d^ω)` executed instructions for a
constant `C > 0`, leaving their integer product row by row from cell `0`. This is the matrix
multiplication condition of Hujdurović, Husić, Milanič, Rizzi and Tomescu (2018), whose
statement fixes no machine model. -/
def BinaryMatrixMultiplicationExponent (ω : ℝ) : Prop :=
  ∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) Bool) (input : ℕ → ℝ),
      input 64 = d → EncodesMatrix 65 input A →
      EncodesMatrix (65 + d * d) input B →
      RunsWithin code input (C * (1 + (d : ℝ) ^ ω)) fun output =>
        ∀ i j, output (i.val * d + j.val) =
          ((A.map fun b => (b.toNat : ℝ)) * (B.map fun b => (b.toNat : ℝ))) i j

/-- **Running times of the conflict-free row split and uncovering branching correspondence.**
Let `ω` be a binary matrix multiplication exponent. For binary `m × n` matrices `M` with `k`
distinct column supports, one arithmetic program turns every branching `B` of the containment
digraph of `M` into a conflict-free row split of `M` with exactly `|U(B)|` rows and `|I(B)|`
distinct rows in `O(kmn)` executed instructions; and one arithmetic program turns every
conflict-free row split of `M` with `m'` rows into a branching `B` whose numbers of uncovered
pairs and of irreducible vertices are at most its numbers of rows and of distinct rows, in
`O(mn + m'k² + k^ω)` executed instructions. The constants are uniform in all dimensions and
inputs, and the additive `1` accommodates empty instances. Branching vertices are encoded by
representative columns, in any order. Consequently `γ(M) = β(M)` and `η(M) = ζ(M)`. This last
clause, and both constructions without their running times, are proved as
`Matrix.conflictFreeRowSplit_branching_correspondence`.

Source: Hujdurović, Husić, Milanič, Rizzi and Tomescu, "Perfect phylogenies via branchings in
acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on Algorithms 14
(2018), https://doi.org/10.1145/3182178; arXiv:1701.05492, Sections 1–2, Theorem 2.1 and
Definition 2.2. -/
public theorem_wanted conflictFreeRowSplits_eq_minimumUncoveringBranchings
    (ω : ℝ) (hω : BinaryMatrixMultiplicationExponent ω) :
    (∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
      ∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool)
        (hk : M.colSupports.card = k) (B : Digraph M.colSupports)
        (hB : M.containmentDigraph.IsBranching B) (input : ℕ → ℝ),
        EncodesOriginal input M → EncodesBranching (66 + m * n) input M B →
        RunsWithin code input (C * (1 + (k * m * n : ℕ))) fun output =>
          ∃ (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool) (p : Fin m' → Fin m),
            EncodesSplit 0 output m' M' p ∧ M'.IsRowSplit M p ∧ M'.IsConflictFree ∧
            m' = (M.uncoveredPairs B).card ∧
            M'.numDistinctRows = (M.irreducibleVertices B).card) ∧
    (∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
      ∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool)
        (hk : M.colSupports.card = k) (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool)
        (p : Fin m' → Fin m) (hS : M'.IsRowSplit M p) (hcf : M'.IsConflictFree)
        (input : ℕ → ℝ),
        EncodesOriginal input M → EncodesSplit (66 + m * n) input m' M' p →
        RunsWithin code input (C * (1 + (m * n + m' * k ^ 2 : ℕ) +
          (k : ℝ) ^ ω)) fun output =>
          ∃ B : Digraph M.colSupports,
            EncodesBranching 0 output M B ∧ M.containmentDigraph.IsBranching B ∧
            (M.uncoveredPairs B).card ≤ m' ∧
            (M.irreducibleVertices B).card ≤ M'.numDistinctRows) ∧
    (∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) Bool),
      M.minConflictFreeSplitRows = M.minUncoveredPairs ∧
        M.minConflictFreeSplitDistinctRows = M.minIrreducibleVertices)

end WantedExt.Biology.ConflictFreeRowSplitsWanted
