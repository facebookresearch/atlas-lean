/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat

/-!
# Coverage-parameterized minimum error correction

The statement records the exact coverage recurrence and a uniform RAM complexity bound.
-/

@[expose] public section

namespace WantedExt.Biology.CoverageMECWanted

/-- A fragment matrix with `m` rows (fragments) and `n` sites: the entry of row `r` at site `j` is
`some b` for an observed allele `b` and `none` for a gap. -/
abbrev FragmentMatrix (m n : ℕ) := Fin m → Fin n → Option Bool

/-- The rows covering site `j`: the rows `r` with observed entries at some sites `a ≤ j ≤ b`. A row
thus covers every site from its first to its last observed site, internal gaps included. -/
def coveringRows {m n : ℕ} (M : FragmentMatrix m n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun r => ∃ a b : Fin n,
    a ≤ j ∧ j ≤ b ∧ (M r a).isSome ∧ (M r b).isSome

def coverage {m n : ℕ} (M : FragmentMatrix m n) : ℕ :=
  Finset.univ.sup fun j => (coveringRows M j).card

def entryError (x : Option Bool) (h : Bool) : ℕ :=
  match x with
  | none => 0
  | some b => if b = h then 0 else 1

def assemblyCost {m n : ℕ} (M : FragmentMatrix m n) (g : Fin m → Bool)
    (h₀ h₁ : Fin n → Bool) : ℕ :=
  ∑ j, ∑ r, entryError (M r j) (if g r then h₁ j else h₀ j)

def prefixCost {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n) (g : Fin m → Bool)
    (h₀ h₁ : Fin n → Bool) : ℕ :=
  ∑ j with j ≤ i, ∑ r, entryError (M r j) (if g r then h₁ j else h₀ j)

def restriction {m : ℕ} (g : Fin m → Bool) (R : Finset (Fin m)) : Finset (Fin m) :=
  R.filter fun r => g r

def minority {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n) (G : Finset (Fin m)) : ℕ :=
  min (G.filter fun r => M r i = some false).card
    (G.filter fun r => M r i = some true).card

def columnCost {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n)
    (P : Finset (Fin m)) : ℕ :=
  minority M i P + minority M i (coveringRows M i \ P)

/-- For a site `i` and a set `P` of rows, the least cost on the sites `j ≤ i` over all row
groupings `g` and haplotypes `h₀, h₁` such that the rows covering `i` with `g r = true` are
exactly `P`; the cost counts the observed entries that differ from the haplotype of their
row's group (`h₁` for `g r = true`, `h₀` otherwise). It is `0` when no grouping qualifies. -/
noncomputable def mecPrefix {m n : ℕ} (M : FragmentMatrix m n) (i : Fin n)
    (P : Finset (Fin m)) : ℕ :=
  sInf {c | ∃ g h₀ h₁, restriction g (coveringRows M i) = P ∧
    prefixCost M i g h₀ h₁ = c}

/-- For sites `i, j` and a set `Q` of rows, the least `mecPrefix M i P` over the sets `P` of rows
covering `i` whose intersection with the rows covering `j` is `Q`; it is `0` when there is
no such `P`. -/
noncomputable def marginal {m n : ℕ} (M : FragmentMatrix m n) (i j : Fin n)
    (Q : Finset (Fin m)) : ℕ :=
  sInf {c | ∃ P : Finset (Fin m), P ⊆ coveringRows M i ∧
    P ∩ coveringRows M j = Q ∧ mecPrefix M i P = c}

/-- The lists `rows j` index the coverage of `M`: for every site `j`, `rows j` is strictly
increasing in row order and contains exactly the rows covering `j`. -/
def IndexedCoverage {m n : ℕ} (M : FragmentMatrix m n)
    (rows : Fin n → List (Fin m)) : Prop :=
  ∀ j, (rows j).Pairwise (· < ·) ∧
    ∀ r, r ∈ rows j ↔ r ∈ coveringRows M j

/-- The read-only input fields of the RAM: the number of rows, the number of sites, the number of
rows covering a site (`depth`), and the row and its allele at a given slot of a site's coverage
list (`row`, `allele`). -/
inductive InputField
  | rowCount | siteCount | depth | row | allele

def inputValue {m n : ℕ} (M : FragmentMatrix m n) (rows : Fin n → List (Fin m))
    (field : InputField) (j k : ℕ) : ℕ :=
  match field with
  | .rowCount => m
  | .siteCount => n
  | .depth => if hj : j < n then (rows ⟨j, hj⟩).length else 0
  | .row => if hj : j < n then
      ((rows ⟨j, hj⟩)[k]?).map Fin.val |>.getD 0
    else 0
  | .allele => if hj : j < n then
      match (rows ⟨j, hj⟩)[k]? with
      | none => 0
      | some r => match M r ⟨j, hj⟩ with
        | none => 0
        | some false => 1
        | some true => 2
    else 0

/-- The RAM's arithmetic operations on natural numbers: addition, truncated subtraction,
multiplication, division, remainder, and the comparison `a ≤ b` with value `1` or `0`. -/
inductive Arithmetic
  | add | sub | mul | div | mod | lessEqual

def Arithmetic.eval (op : Arithmetic) (a b : ℕ) : ℕ :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .lessEqual => if a ≤ b then 1 else 0

/-- A RAM instruction: write a literal to a register; apply an arithmetic operation to two
registers; load from, or store to, the memory address held in a register; read an input field
at the site and slot held in two registers; jump to one of two targets according to whether a
register is zero; or halt. -/
inductive Instruction
  | literal (dst value : ℕ)
  | arithmetic (dst : ℕ) (op : Arithmetic) (a b : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)
  | input (dst : ℕ) (field : InputField) (j k : ℕ)
  | branch (condition zeroTarget nonzeroTarget : ℕ)
  | halt

structure Configuration where
  pc : ℕ
  registers : ℕ → ℕ
  memory : ℕ → ℕ
  halted : Bool

/-- The word width `t + ⌊log₂ (m + 1)⌋ + ⌊log₂ (n + 1)⌋ + C` for `m` rows, `n` sites, coverage `t`
and a constant `C`. -/
def wordBits (m n t C : ℕ) : ℕ := t + Nat.log2 (m + 1) + Nat.log2 (n + 1) + C

def initial : Configuration := ⟨0, fun _ => 0, fun _ => 0, false⟩

def writeWord (mem : ℕ → ℕ) (address value : ℕ) : ℕ → ℕ :=
  fun a => if a = address then value else mem a

/-- One RAM step: a halted configuration is unchanged, and a missing instruction or `halt` halts.
Otherwise the instruction at the program counter is executed, every value written to a register
or to memory is reduced modulo `wordRange`, and the program counter advances by one, or is set
to the chosen target by a jump. -/
def step (wordRange : ℕ) (program : List Instruction) (readInput : InputField → ℕ → ℕ → ℕ)
    (s : Configuration) : Configuration :=
  if s.halted then s else
  match program[s.pc]? with
  | none => { s with halted := true }
  | some .halt => { s with halted := true }
  | some (.literal dst value) =>
      { s with pc := s.pc + 1, registers := writeWord s.registers dst (value % wordRange) }
  | some (.arithmetic dst op a b) =>
      { s with
        pc := s.pc + 1
        registers := writeWord s.registers dst
          (op.eval (s.registers a) (s.registers b) % wordRange) }
  | some (.load dst address) =>
      { s with
        pc := s.pc + 1
        registers := writeWord s.registers dst (s.memory (s.registers address) % wordRange) }
  | some (.store address src) =>
      { s with
        pc := s.pc + 1
        memory := writeWord s.memory (s.registers address) (s.registers src % wordRange) }
  | some (.input dst field j k) =>
      { s with
        pc := s.pc + 1
        registers := writeWord s.registers dst
          (readInput field (s.registers j) (s.registers k) % wordRange) }
  | some (.branch condition zeroTarget nonzeroTarget) =>
      { s with pc := if s.registers condition = 0 then zeroTarget else nonzeroTarget }

def run (wordRange : ℕ) (program : List Instruction) (readInput : InputField → ℕ → ℕ → ℕ)
    (steps : ℕ) : Configuration :=
  (step wordRange program readInput)^[steps] initial

/-- The output group of row `r`: `true` exactly when the memory word at address `1 + r` is
nonzero. -/
def outputGroup (m : ℕ) (s : Configuration) : Fin m → Bool :=
  fun r => s.memory (1 + r.val) != 0

def outputHaplotype (m n : ℕ) (group : Bool) (s : Configuration) : Fin n → Bool :=
  fun j => s.memory (1 + m + (if group then n else 0) + j.val) != 0

/-- **Exact MEC assembly parameterized by spanning coverage.** The base table is the
column minority cost, and consecutive tables are related by the minimum over restrictions
on their intersection. A uniform RAM program returns the exact terminal minimum and a
realizing partition and two independently chosen haplotypes. Its recovered path realizes
an optimal prefix at every site, so it provides backtracking witnesses.

The cost model is a word RAM with random-access tables and input; registers and memory
values are reduced modulo `2 ^ wordBits m n t C` at every write. Thus the word width is
`O(t + log(m + 1) + log(n + 1))`, with the same uniform constant `C`. Sorted
coverage lists and the observations at their indexed slots are supplied (`IndexedCoverage`);
constructing these lists by scanning a dense matrix is a separate preprocessing cost.
There are at most `2^t` labeled partitions at a site; common rows can be merged in increasing
order. The bound `C * (n + 1) * 2^t * (t + 1)` includes degenerate inputs and recovery, with
empty rows represented by the default output group. For positive `n` and `t`, the sharper
bound `4 * C * n * 2^t * t` explicitly gives fixed-parameter tractability in coverage and
linear dependence on the number of sites. No complementary-haplotype or nonempty-row
hypothesis is imposed. Empty groups and majority ties are allowed.

Source: F. Deng, W. Cui and L. Wang, "A highly accurate heuristic algorithm for the haplotype
assembly problem", BMC Genomics 14(Suppl 2) (2013), S2, Methods, equations 1–4 and Theorem 1,
https://doi.org/10.1186/1471-2164-14-s2-s2. -/
theorem_wanted coverage_mec :
    (∀ (m n : ℕ) (M : FragmentMatrix m n) (i : Fin n), i.val = 0 →
      ∀ P ⊆ coveringRows M i, mecPrefix M i P = columnCost M i P) ∧
    (∀ (m n : ℕ) (M : FragmentMatrix m n) (i j : Fin n), j.val = i.val + 1 →
      ∀ P ⊆ coveringRows M j,
        mecPrefix M j P = columnCost M j P +
          marginal M i j (P ∩ coveringRows M i)) ∧
    ∃ (program : List Instruction) (C : ℕ), 0 < C ∧
      ∀ (m n : ℕ) (M : FragmentMatrix m n) (rows : Fin n → List (Fin m)),
        IndexedCoverage M rows →
        ∃ steps : ℕ,
          let s := run (2 ^ wordBits m n (coverage M) C) program (inputValue M rows) steps
          let g := outputGroup m s
          let h₀ := outputHaplotype m n false s
          let h₁ := outputHaplotype m n true s
          s.halted = true ∧
          steps ≤ C * (n + 1) * 2 ^ coverage M * (coverage M + 1) ∧
          (0 < n → 0 < coverage M → steps ≤ 4 * C * n * 2 ^ coverage M * coverage M) ∧
          s.memory 0 = assemblyCost M g h₀ h₁ ∧
          (∀ (g' : Fin m → Bool) (h₀' h₁' : Fin n → Bool),
            s.memory 0 ≤ assemblyCost M g' h₀' h₁') ∧
          (∀ i : Fin n, prefixCost M i g h₀ h₁ =
            mecPrefix M i (restriction g (coveringRows M i))) ∧
          (∀ i : Fin n, i.val + 1 = n →
            s.memory 0 = sInf {c | ∃ P : Finset (Fin m),
              P ⊆ coveringRows M i ∧ mecPrefix M i P = c})

end WantedExt.Biology.CoverageMECWanted
