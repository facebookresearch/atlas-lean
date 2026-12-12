/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.SuffixArrayVarphi
public import CSLibExt.ComputerScience.BWTRuns
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SuffixArray

open Cslib.Bioinformatics.Indexing.BWT

/-- With `SA = suffixArray (withSentinel t)`, the samples `{SA[j] - 1 : j ∈ rows, 0 < SA[j]}`:
the positions immediately before the positive suffix-array entries in the given rows. A row
outside the suffix array reads as `0` and contributes no sample. -/
def runStartSamples {α : Type*} [LinearOrder α] (t : List α) (rows : Finset ℕ) : Finset ℕ :=
  (rows.filter fun j => 0 < (suffixArray (withSentinel t)).getD j 0).image
    fun j => (suffixArray (withSentinel t)).getD j 0 - 1

/-- Word-operation tags for a static, read-only RAM index: `add`, `sub`, `mul`, `div`, `mod`,
`shiftLeft`, `shiftRight`, `and`, `or` and `xor`. Their semantics is `SampleWordOp.eval`. -/
inductive SampleWordOp
  | add | sub | mul | div | mod | shiftLeft | shiftRight | and | or | xor

/-- Natural-number semantics of the word operations for word size `w`: every result is reduced
modulo `2 ^ w`. Subtraction saturates at zero; division and remainder by zero give zero; a shift
by `b ≥ w` gives zero; `and`, `or` and `xor` are bitwise. -/
def SampleWordOp.eval (w : ℕ) (op : SampleWordOp) (a b : ℕ) : ℕ :=
  (match op with
    | .add => a + b
    | .sub => a - b
    | .mul => a * b
    | .div => if b = 0 then 0 else a / b
    | .mod => if b = 0 then 0 else a % b
    | .shiftLeft => if b < w then Nat.shiftLeft a b else 0
    | .shiftRight => if b < w then Nat.shiftRight a b else 0
    | .and => Nat.land a b
    | .or => Nat.lor a b
    | .xor => Nat.xor a b) % 2 ^ w

/-- The five instruction forms of a fixed program over finitely many registers and an array of
stored words, with their meanings under `runSampleProgram`: `literal dst v` sets register `dst`
to `v % 2 ^ w`; `binary dst op lhs rhs` sets `dst` to `op.eval w` applied to registers `lhs` and
`rhs`; `load dst address` sets `dst` to the stored word at the index held in register `address`;
`branchLE lhs rhs target` jumps to instruction `target` if register `lhs` is at most register
`rhs`, and otherwise continues; `halt successor value` returns the contents of registers
`successor` and `value`. -/
inductive SampleInstruction
  | literal (dst value : ℕ)
  | binary (dst : ℕ) (op : SampleWordOp) (lhs rhs : ℕ)
  | load (dst address : ℕ)
  | branchLE (lhs rhs target : ℕ)
  | halt (successor value : ℕ)

/-- A program fits word size `w` when `16 ≤ 2 ^ w`, its length is below `2 ^ w`, every register
index and literal value in it is below `2 ^ w`, and every branch target is below the program
length.

Remark, not part of the definition: an instruction occupies at most five words, including its
opcode and operation tag. -/
def sampleProgramFits (w : ℕ) (program : List SampleInstruction) : Prop :=
  16 ≤ 2 ^ w ∧ program.length < 2 ^ w ∧
    ∀ instruction ∈ program, match instruction with
    | .literal dst value => dst < 2 ^ w ∧ value < 2 ^ w
    | .binary dst _ lhs rhs => dst < 2 ^ w ∧ lhs < 2 ^ w ∧ rhs < 2 ^ w
    | .load dst address => dst < 2 ^ w ∧ address < 2 ^ w
    | .branchLE lhs rhs target => lhs < 2 ^ w ∧ rhs < 2 ^ w ∧ target < program.length
    | .halt successor value => successor < 2 ^ w ∧ value < 2 ^ w

/-- Execute `program` from instruction `pc` with registers `regs`. Each executed instruction,
including an indirect array read, costs one RAM step: one unit of fuel. Fuel `0`, a program
counter outside the program, or a memory index outside `memory` gives `none`. A `literal` value
is stored modulo `2 ^ w` and a `load`ed word unreduced; `branchLE lhs rhs target` continues at
`target` if register `lhs` is at most register `rhs`, and at the next instruction otherwise. A
`halt` returns the current contents of its two named registers, in order; that this pair is the
correct answer is the wanted theorem's claim, not the interpreter's. Lists model random-access
arrays; this counts abstract RAM steps, rather than the running time of Lean's list evaluator. -/
def runSampleProgram (w : ℕ) (memory : List ℕ) (program : List SampleInstruction) :
    ℕ → ℕ → (ℕ → ℕ) → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, pc, regs =>
    match program[pc]? with
    | none => none
    | some (.halt successor value) => some (regs successor, regs value)
    | some (.literal dst value) =>
      runSampleProgram w memory program fuel (pc + 1)
        (Function.update regs dst (value % 2 ^ w))
    | some (.binary dst op lhs rhs) =>
      runSampleProgram w memory program fuel (pc + 1)
        (Function.update regs dst (op.eval w (regs lhs) (regs rhs)))
    | some (.load dst address) =>
      match memory[regs address]? with
      | none => none
      | some value =>
        runSampleProgram w memory program fuel (pc + 1) (Function.update regs dst value)
    | some (.branchLE lhs rhs target) =>
      runSampleProgram w memory program fuel
        (if regs lhs ≤ regs rhs then target else pc + 1) regs

/-- The query bound `max 1 (logb 2 (logb w (n / r)))`, the conventional constant-time floor on
`log log_w (n/r)`, with the quotient and both logarithms taken in the reals (`Real.logb`, with
Mathlib's conventions). -/
noncomputable def sampleQueryBound (n r w : ℕ) : ℝ :=
  max 1 (Real.logb 2 (Real.logb (w : ℝ) ((n : ℝ) / (r : ℝ))))

/-- **The cyclic predecessor is determined by at most `r` run-start samples.**
For `s = withSentinel t`, positions and rows are zero-based, `n = t.length + 1`,
and the unique smallest sentinel is at `t.length`. The set `J` of linear BWT run starts includes
row zero. A row `j ∈ J` contributes `SA[j] - 1` exactly when `SA[j] > 0`. Every ordinary
position `i` has a least sample successor `q`, and it satisfies `q - i ≤ varphi s q` and
`varphi s i = varphi s q - (q - i)`.
The sentinel's value is the last suffix-array entry.

There is a uniform static word-RAM program and an encoding depending only on `n`, the word
size, the sample pairs, and the sentinel's value. For an ordinary position `i`, the program
returns its least sample successor and `varphi s i`; at the sentinel it returns
`(t.length, varphi s t.length)`. It takes `O(max(1, log log_w(n/r)))` instructions and uses
`O(r)` words. Its fixed code and
registers are included in the space bound. A fixed minimum word size `w₀` accommodates the
fixed program, and `4*n ≤ 2^w` supplies the usual logarithmic addressing space with constant
slack. Code fields, register addresses, memory addresses, and stored values all fit in words.
Preprocessing time is unrestricted.

Deleting row zero can leave ordinary positions without a sample successor. Nevertheless, the
earlier intervals are still reconstructible; the missing values form the final consecutive
image block, whose maximum recovers the last ordinary value. The two example texts encode
`a` by zero and `b` by one: their other samples agree, but their sentinel values differ.
The first sample is therefore required by this successor rule, without being indispensable
to every representation.

The asymptotic bound is from Gagie, Navarro and Prezza, arXiv:1809.02792v2, §3, Lemma 3. The
run-start-only successor formulation, deletion of the first row, worked examples and particular
RAM model are derived here.

Source: Travis Gagie, Gonzalo Navarro, Nicola Prezza, *Fully Functional Suffix Trees and
Optimal Text Searching in BWT-Runs Bounded Space*, Journal of the ACM 67(1) (2020),
SODA (2018), arXiv:1809.02792, Lemma 3. -/
theorem_wanted varphi_determined_by_run_start_samples :
    ∃ C w₀ : ℕ, 0 < C ∧ 4 ≤ w₀ ∧ ∃ program : List SampleInstruction,
      ∃ encode : ℕ → ℕ → List (ℕ × ℕ) → ℕ → List ℕ,
      (∀ {α : Type*} [LinearOrder α] (t : List α),
        let n := t.length + 1
        let s := withSentinel t
        let J := (Finset.range n).filter fun j => isRunStart t j = true
        let Q := runStartSamples t J
        let Q' := runStartSamples t (J.erase 0)
        let b := Q'.sup (fun q => q + 1)
        (suffixArray s).getD 0 0 = t.length ∧
        suffixArray s = sortedRotations t ∧
        0 ∈ J ∧ J.card = runCount t ∧ Q.card ≤ runCount t ∧
        (∀ q ∈ Q, q < t.length) ∧
        (0 < t.length → t.length - 1 ∈ Q) ∧
        (∀ i : ℕ, i < t.length →
          ∃ q : ℕ, IsLeast {q | q ∈ Q ∧ i ≤ q} q ∧
            q - i ≤ varphi s q ∧ varphi s i = varphi s q - (q - i)) ∧
        varphi s t.length = (suffixArray s).getD (n - 1) 0 ∧
        Set.BijOn (varphi s) (Set.Iio n) (Set.Iio n) ∧
        (0 < t.length →
          b ≤ t.length - 1 ∧
          (∀ i : ℕ, i < b →
            ∃ q : ℕ, IsLeast {q | q ∈ Q' ∧ i ≤ q} q ∧
              varphi s i = varphi s q - (q - i)) ∧
          let missing := Set.Iio n \
            insert (varphi s t.length) (Set.image (varphi s) (Set.Iio b))
          let last := varphi s (t.length - 1)
          t.length - 1 - b ≤ last ∧
          missing = Set.image (varphi s) (Set.Ico b t.length) ∧
          missing = Set.Icc (last - (t.length - 1 - b)) last ∧
          IsGreatest missing last) ∧
        (∀ w : ℕ, w₀ ≤ w → 4 * n ≤ 2 ^ w →
          let memory := encode n w ((Q.sort (· ≤ ·)).map fun q => (q, varphi s q))
            (varphi s t.length)
          sampleProgramFits w program ∧ memory.length ≤ 2 ^ w ∧
          memory.length + 8 * program.length + 2 ≤ C * runCount t ∧
          (∀ v ∈ memory, v < 2 ^ w) ∧
          ∀ i : ℕ, i < n → ∃ q : ℕ,
            (if i = t.length then q = t.length else IsLeast {q | q ∈ Q ∧ i ≤ q} q) ∧
            runSampleProgram w memory program
              ⌈(C : ℝ) * sampleQueryBound n (runCount t) w⌉₊ 0
              (fun r => if r = 0 then i else if r = 1 then w else 0) =
                some (q, varphi s i))) ∧
      (let a : List ℕ := [1, 0, 0, 1]
       let b : List ℕ := [1, 0, 1, 1]
       let other := fun t : List ℕ => runStartSamples t
         (((Finset.range (t.length + 1)).filter fun j => isRunStart t j = true).erase 0)
       other a = {1} ∧ other b = {1} ∧
       varphi (withSentinel a) 1 = 4 ∧ varphi (withSentinel b) 1 = 4 ∧
       varphi (withSentinel a) 2 = 1 ∧ varphi (withSentinel b) 2 = 0 ∧
       (¬ ∃ q ∈ other a, 2 ≤ q) ∧ (¬ ∃ q ∈ other b, 2 ≤ q) ∧
       varphi (withSentinel a) 4 = 0 ∧ varphi (withSentinel b) 4 = 2)

end Cslib.Algorithms.Lean.SuffixArray
