/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

namespace BSSHaltingWanted

abbrev RealVector := List ℝ
abbrev Address := ℕ ⊕ ℕ

inductive Arithmetic where
  | add | sub | mul | div

inductive Instruction where
  | halt
  | bit (value : Bool) (dst : Address) (next : ℕ)
  | constant (k : ℕ) (dst : Address) (next : ℕ)
  | copy (dst src : Address) (next : ℕ)
  | arithmetic (op : Arithmetic) (dst left right : Address) (next : ℕ)
  | branch (strict : Bool) (left right : Address) (yes no : ℕ)
  | indexSet (dst : ℕ) (value : ℤ) (next : ℕ)
  | indexCopy (dst src next : ℕ)
  | indexAdd (dst src : ℕ) (offset : ℤ) (next : ℕ)
  | indexBranch (strict : Bool) (left right yes no : ℕ)
  | oracle (length yes no : ℕ)

abbrev Program := List Instruction

structure Machine where
  program : Program
  constants : RealVector

structure State where
  pc : ℕ
  real : ℕ → ℝ
  index : ℕ → ℤ

/-- **Initial state of a BSS machine on an input vector.** On input `x` the program counter is `0`,
real register `i` holds `x[i]` for `i < x.length` and `0` beyond, index register `0` holds
`x.length`, and every other index register holds `0`. -/
def initial (x : RealVector) : State :=
  ⟨0, fun i ↦ x[i]?.getD 0, fun i ↦ if i = 0 then (x.length : ℤ) else 0⟩

def registerVector (s : State) (n : ℕ) : RealVector :=
  List.ofFn (fun i : Fin n ↦ s.real i.val)

/-- **Resolving a BSS register address.** The left address constructor is direct; the right reads an
integer index register. Negative indirect addresses are invalid. -/
def resolve (s : State) : Address → Option ℕ
  | .inl n => some n
  | .inr i => if 0 ≤ s.index i then some (s.index i).toNat else none

def read (s : State) (a : Address) : Option ℝ :=
  (resolve s a).map s.real

def write (s : State) (a : Address) (x : ℝ) (next : ℕ) : Option State := do
  let n ← resolve s a
  return { s with pc := next, real := Function.update s.real n x }

noncomputable def calculate (op : Arithmetic) (x y : ℝ) : Option ℝ := by
  classical
  exact match op with
  | .add => some (x + y)
  | .sub => some (x - y)
  | .mul => some (x * y)
  | .div => if y = 0 then none else some (x / y)

/-- **One step of a BSS machine with an oracle.** One exact BSS step. A failed instruction has no
successor; only `halt` counts as successful termination. Oracle queries use a prefix whose length is
read from the specified index register. -/
noncomputable def step (M : Machine) (O : Set RealVector) (s : State) : Option State := by
  classical
  exact do
    let instruction ← M.program[s.pc]?
    match instruction with
    | .halt => none
    | .bit b dst next => write s dst (if b then 1 else 0) next
    | .constant k dst next => do
      let c ← M.constants[k]?
      write s dst c next
    | .copy dst src next => do
      let x ← read s src
      write s dst x next
    | .arithmetic op dst left right next => do
      let x ← read s left
      let y ← read s right
      let z ← calculate op x y
      write s dst z next
    | .branch strict left right yes no => do
      let x ← read s left
      let y ← read s right
      return { s with pc := if (if strict then x < y else x = y) then yes else no }
    | .indexSet dst value next =>
      some { s with pc := next, index := Function.update s.index dst value }
    | .indexCopy dst src next =>
      some { s with pc := next, index := Function.update s.index dst (s.index src) }
    | .indexAdd dst src offset next =>
      some { s with pc := next, index := Function.update s.index dst (s.index src + offset) }
    | .indexBranch strict left right yes no =>
      some { s with pc :=
        if (if strict then s.index left < s.index right else s.index left = s.index right)
        then yes else no }
    | .oracle length yes no =>
      if 0 ≤ s.index length then
        some { s with pc := if registerVector s (s.index length).toNat ∈ O then yes else no }
      else none

/-- **A BSS machine evaluates an input to an output.** `Evaluates M O x y` holds when finitely many
steps of `M` with oracle `O` lead from `initial x` to a state whose instruction is `halt`, whose
index register `1` is nonnegative, and whose first `s.index 1` real registers form `y`. -/
def Evaluates (M : Machine) (O : Set RealVector) (x y : RealVector) : Prop :=
  ∃ s : State,
    Relation.ReflTransGen (fun a b ↦ step M O a = some b) (initial x) s ∧
    M.program[s.pc]? = some Instruction.halt ∧
    0 ≤ s.index 1 ∧ y = registerVector s (s.index 1).toNat

def Halts (M : Machine) (O : Set RealVector) (x : RealVector) : Prop :=
  ∃ y : RealVector, Evaluates M O x y

/-- **A BSS program without oracle instructions.** An ordinary machine has no oracle instruction,
including in unreachable code. -/
def OracleFree (p : Program) : Prop :=
  ∀ i ∈ p, match i with
    | .oracle _ _ _ => False
    | _ => True

/-- **A BSS program without real constants.** Constant-free means no real program parameters. The
structural literals zero and one and integer index instructions remain available. -/
def ConstantFree (p : Program) : Prop :=
  ∀ i ∈ p, match i with
    | .constant _ _ _ => False
    | _ => True

def DecidableSet (S : Set RealVector) : Prop :=
  ∃ M : Machine, OracleFree M.program ∧ ∀ x : RealVector,
    (x ∈ S ∧ Evaluates M ∅ x [1]) ∨ (x ∉ S ∧ Evaluates M ∅ x [0])

def SemidecidableWith (O S : Set RealVector) : Prop :=
  ∃ M : Machine, ∀ x : RealVector, Halts M O x ↔ x ∈ S

def SemidecidableSet (S : Set RealVector) : Prop :=
  ∃ M : Machine, OracleFree M.program ∧ ∀ x : RealVector, Halts M ∅ x ↔ x ∈ S

def Computes (f : RealVector → RealVector) : Prop :=
  ∃ M : Machine, OracleFree M.program ∧ ∀ x : RealVector, Evaluates M ∅ x (f x)

/-- **BSS many-one reducibility.** `S` reduces to `T` when `S = f ⁻¹' T` for a total function `f` on
finite real vectors computed by an oracle-free BSS machine, which may use real constants. -/
def ManyOneReducible (S T : Set RealVector) : Prop :=
  ∃ f : RealVector → RealVector, Computes f ∧ S = f ⁻¹' T

def addressCode : Address → ℕ
  | .inl n => 2 * n
  | .inr n => 2 * n + 1

def arithmeticCode : Arithmetic → ℕ
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3

/-- **The discrete code of a BSS instruction.** Tagged finite words encode instructions without
introducing any real parameters. -/
def instructionCode : Instruction → List ℕ
  | .halt => [0]
  | .bit b dst next => [1, if b then 1 else 0, addressCode dst, next]
  | .constant k dst next => [2, k, addressCode dst, next]
  | .copy dst src next => [3, addressCode dst, addressCode src, next]
  | .arithmetic op dst left right next =>
    [4, arithmeticCode op, addressCode dst, addressCode left, addressCode right, next]
  | .branch strict left right yes no =>
    [5, if strict then 1 else 0, addressCode left, addressCode right, yes, no]
  | .indexSet dst value next => [6, dst, Encodable.encode value, next]
  | .indexCopy dst src next => [7, dst, src, next]
  | .indexAdd dst src offset next => [8, dst, src, Encodable.encode offset, next]
  | .indexBranch strict left right yes no =>
    [9, if strict then 1 else 0, left, right, yes, no]
  | .oracle length yes no => [10, length, yes, no]

def programCode (p : Program) : ℕ :=
  Encodable.encode (p.map instructionCode)

/-- **The real-vector encoding of a program and an input.** `codedInput p x` is the vector whose
first coordinate is the natural number `programCode p` and whose remaining coordinates are `x`. -/
def codedInput (p : Program) (x : RealVector) : RealVector :=
  (programCode p : ℝ) :: x

/-- **The halting problem of constant-free BSS machines relative to an oracle.** `OracleHalting O`
is the set of vectors `codedInput p x` such that `p` is constant-free and the machine with program
`p` and no constants halts on `x` with oracle `O`; real parameters may be supplied in `x`. -/
def OracleHalting (O : Set RealVector) : Set RealVector :=
  { z | ∃ (p : Program) (x : RealVector), ConstantFree p ∧
      z = codedInput p x ∧ Halts ⟨p, []⟩ O x }

def H : Set RealVector :=
  { z | ∃ (p : Program) (x : RealVector), ConstantFree p ∧ OracleFree p ∧
      z = codedInput p x ∧ Halts ⟨p, []⟩ ∅ x }

def HWithH : Set RealVector := OracleHalting H

def HWithHWithH : Set RealVector := OracleHalting HWithH

/-- **Cucker's characterization of real oracle semidecidability**: a set of finite real vectors
is BSS-semidecidable with oracle `H` exactly when it is BSS many-one reducible to `HWithH`.
`H`, `HWithH`, and `HWithHWithH` use constant-free programs and the same machine/input encoding.
Machines witnessing semidecidability and reductions may have finitely many real parameters;
reductions are total and have no oracle. We use structural zero/one literals, zero-based registers,
and unsuccessful execution for division by zero, invalid addresses, or invalid output lengths.
Source: T. Gärtner and M. Ziegler, *Real analytic machines and degrees*, Logical Methods in Computer
Science 7(3), paper 11 (2011), doi:10.2168/LMCS-7(3:11)2011, arXiv:1006.0398v3,
§§1.4–1.5 (Definition 1.2 and Fact 1.3) and Example 1.5(a). -/
theorem_wanted semidecidableWith_H_iff_manyOneReducible (S : Set RealVector) :
  SemidecidableWith H S ↔ ManyOneReducible S HWithH

end BSSHaltingWanted
