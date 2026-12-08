/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.SuffixArrayVarphiWanted
public import WantedExt.ComputerScience.BWTRunsWanted
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SuffixArray

open Cslib.Bioinformatics.Indexing.BWT

/-- Samples immediately before the positive suffix-array entries in the specified rows. -/
def runStartSamples {α : Type*} [LinearOrder α] (t : List α) (rows : Finset ℕ) : Finset ℕ :=
  (rows.filter fun j => 0 < (suffixArray (withSentinel t)).getD j 0).image
    fun j => (suffixArray (withSentinel t)).getD j 0 - 1

/-- Word operations for a static, read-only RAM index; subtraction saturates at zero. -/
inductive SampleWordOp
  | add | sub | mul | div | mod | shiftLeft | shiftRight | and | or | xor

/-- Natural-number semantics of the word operations, with shifts outside the word giving zero. -/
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

/-- A fixed program names finitely many registers and reads an array of stored words.
Each instruction, including an indirect array read, costs one RAM step. -/
inductive SampleInstruction
  | literal (dst value : ℕ)
  | binary (dst : ℕ) (op : SampleWordOp) (lhs rhs : ℕ)
  | load (dst address : ℕ)
  | branchLE (lhs rhs target : ℕ)
  | halt (successor value : ℕ)

/-- Code and register addresses fit in words, and branch targets are valid instructions.
An instruction occupies at most five words, including its opcode and operation tag. -/
def sampleProgramFits (w : ℕ) (program : List SampleInstruction) : Prop :=
  16 ≤ 2 ^ w ∧ program.length < 2 ^ w ∧
    ∀ instruction ∈ program, match instruction with
    | .literal dst value => dst < 2 ^ w ∧ value < 2 ^ w
    | .binary dst _ lhs rhs => dst < 2 ^ w ∧ lhs < 2 ^ w ∧ rhs < 2 ^ w
    | .load dst address => dst < 2 ^ w ∧ address < 2 ^ w
    | .branchLE lhs rhs target => lhs < 2 ^ w ∧ rhs < 2 ^ w ∧ target < program.length
    | .halt successor value => successor < 2 ^ w ∧ value < 2 ^ w

/-- Execute at most `fuel` instructions. Invalid program or data addresses fail.
The result contains the successor and the reconstructed value. Lists model random-access arrays;
this counts abstract RAM steps, rather than the running time of Lean's list evaluator. -/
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

/-- The conventional constant-time floor on the bound `log log_w (n/r)`. -/
noncomputable def sampleQueryBound (n r w : ℕ) : ℝ :=
  max 1 (Real.logb 2 (Real.logb (w : ℝ) ((n : ℝ) / (r : ℝ))))

/-- **The cyclic predecessor is determined by at most `r` run-start samples.**
For `s = withSentinel t`, positions and rows are zero-based, `n = t.length + 1`,
and the unique smallest sentinel is at `t.length`. All linear BWT run starts, including row
zero, are sampled immediately before their positive suffix-array entries. Every ordinary
position has a least sample successor and satisfies the displayed subtraction identity.
The sentinel's value is the last suffix-array entry.

There is a uniform static word-RAM program and an encoding depending only on `n`, the word
size, the sample pairs, and the sentinel's value. The program returns both the successor and
`varphi` in `O(max(1, log log_w(n/r)))` instructions using `O(r)` words. Its fixed code and
registers are included in the space bound. A fixed minimum word size `w₀` accommodates the
fixed program, and `4*n ≤ 2^w` supplies the usual logarithmic addressing space with constant
slack. Code fields, register addresses, memory addresses, and stored values all fit in words.
Preprocessing time is unrestricted.

Deleting row zero can leave ordinary positions without a sample successor. Nevertheless, the
earlier intervals are still reconstructible; the missing values form the final consecutive
image block, whose maximum recovers the last ordinary value. The two example texts encode
`a` by zero and `b` by one: their other samples agree, but their sentinel values differ.
The first sample is therefore required by this successor rule, without being indispensable
to every representation. Sampling both ends of runs and using predecessor search is the
alternative scheme in the source.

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
