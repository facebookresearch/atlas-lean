/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# Constant-depth arithmetic circuits with division and selection

The two models share topologically ordered wiring. Symbolic circuits evaluate in the field
of multivariate rational functions and may divide by a nonzero rational function even when
it vanishes at some inputs. Piecewise circuits evaluate on an input assignment, may select
the first nonzero value of an ordered list, and require every division to be defined on every
assignment. The two `AC⁰` predicates use polynomial wire size and a uniform depth bound.
No division-elimination or class-equivalence theorem is asserted here.

Source: Robert Andrews and Avi Wigderson, *Constant-Depth Arithmetic Circuits for Linear Algebra
Problems*, Definitions 2.1–2.4, <https://arxiv.org/abs/2404.10839v2>, pp. 10–12.
-/

namespace Cslib.Complexity.Algebraic

/-- A gate with operands taken from inputs, constants or the given number of prior gates.
Addition, multiplication and selection take a nonempty ordered list of operands. Division
is binary, with the numerator first. -/
inductive UnboundedArithmeticGate (F A : Type*) (n : ℕ)
  | add : ArithmeticOperand F A n → List (ArithmeticOperand F A n) → UnboundedArithmeticGate F A n
  | mul : ArithmeticOperand F A n → List (ArithmeticOperand F A n) → UnboundedArithmeticGate F A n
  | div : ArithmeticOperand F A n → ArithmeticOperand F A n → UnboundedArithmeticGate F A n
  | select : ArithmeticOperand F A n → List (ArithmeticOperand F A n) →
      UnboundedArithmeticGate F A n

namespace UnboundedArithmeticGate

variable {F A K : Type*} {n : ℕ}

/-- The incoming wires of a gate, retaining order and repeated operands. -/
def operands : UnboundedArithmeticGate F A n → List (ArithmeticOperand F A n)
  | .add x xs | .mul x xs | .select x xs => x :: xs
  | .div x y => [x, y]

/-- The first nonzero value, or zero if there is none. -/
def firstNonzero [Zero K] [DecidableEq K] (xs : List K) : K :=
  (xs.find? fun x => decide (x ≠ 0)).getD 0

/-- Evaluate an operand in a target field, allowing prior gates to be undefined. -/
def operandValue (constant : F → K) (input : A → K) (computed : Fin n → Option K) :
    ArithmeticOperand F A n → Option K
  | .constant f => some (constant f)
  | .input a => some (input a)
  | .node i => computed i

/-- Gate evaluation fails on an undefined operand or a zero denominator. The parameter
`selectValues` specifies whether selection is allowed and how to evaluate it. Every incoming
operand must be defined, even one after the first nonzero value. -/
def evaluate [Field K] [DecidableEq K] (selectValues : List K → Option K)
    (constant : F → K) (input : A → K) (computed : Fin n → Option K) :
    UnboundedArithmeticGate F A n → Option K
  | .add x xs => ((x :: xs).mapM (operandValue constant input computed)).map List.sum
  | .mul x xs => ((x :: xs).mapM (operandValue constant input computed)).map List.prod
  | .div x y => do
      let u ← operandValue constant input computed x
      let v ← operandValue constant input computed y
      if v = 0 then none else some (u / v)
  | .select x xs => (x :: xs).mapM (operandValue constant input computed) >>= selectValues

end UnboundedArithmeticGate

/-- A finite acyclic arithmetic circuit with labeled outputs. Input and constant operands
represent source gates; every internal gate can refer only to predecessors, and each output
names a source or an internal gate. The output labels themselves are not gates or wires. -/
structure UnboundedArithmeticCircuit (F A B : Type*) where
  gateCount : ℕ
  gate (i : Fin gateCount) : UnboundedArithmeticGate F A i.val
  output : B → ArithmeticOperand F A gateCount

namespace UnboundedArithmeticCircuit

variable {F A B K : Type*} (c : UnboundedArithmeticCircuit F A B)

/-- The wire count is the sum of the internal gates' operand counts. -/
def wireCount : ℕ :=
  (List.ofFn fun i : Fin c.gateCount => (c.gate i).operands.length).sum

/-- A source operand has depth zero; a gate reference has its predecessor's depth. -/
def operandDepth {n : ℕ} (prior : Fin n → ℕ) : ArithmeticOperand F A n → ℕ
  | .constant _ | .input _ => 0
  | .node i => prior i

/-- Compute the first `n` values from a gate rule that sees only its predecessors. -/
def prefixValues {V : Type*} (step : (i : Fin c.gateCount) → (Fin i.val → V) → V) :
    (n : ℕ) → n ≤ c.gateCount → Fin n → V
  | 0, _ => Fin.elim0
  | n + 1, hn =>
    let earlier := prefixValues step n (Nat.le_of_succ_le hn)
    Fin.snoc earlier (step ⟨n, hn⟩ earlier)

/-- The longest input-to-gate path, counting wires and taking source depth to be zero. -/
def gateDepth (i : Fin c.gateCount) : ℕ :=
  c.prefixValues (fun j prior =>
    1 + (c.gate j).operands.foldl (fun d op => max d (operandDepth prior op)) 0)
    (i.val + 1) i.isLt ⟨i.val, Nat.lt_succ_self _⟩

/-- All paths through the circuit have length at most `d`. In a finite DAG, a longest
input-to-gate path can be extended to a sink. Source-only outputs have depth zero. -/
def HasDepthAtMost (d : ℕ) : Prop := ∀ i, c.gateDepth i ≤ d

variable [Field K] [DecidableEq K]

/-- Evaluate a gate in a target field with a specified selection operation. -/
def evaluateGate (selectValues : List K → Option K) (constant : F → K) (input : A → K)
    (i : Fin c.gateCount) : Option K :=
  c.prefixValues (fun j prior => (c.gate j).evaluate selectValues constant input prior)
    (i.val + 1) i.isLt ⟨i.val, Nat.lt_succ_self _⟩

/-- Evaluate the operand named by an output label. -/
def evaluateOutput (selectValues : List K → Option K) (constant : F → K) (input : A → K)
    (b : B) : Option K :=
  UnboundedArithmeticGate.operandValue constant input
    (c.evaluateGate selectValues constant input) (c.output b)

end UnboundedArithmeticCircuit

/-- Multivariate rational functions as the fraction field of the polynomial ring. -/
abbrev ArithmeticRationalFunction (F A : Type*) [Field F] := FractionRing (MvPolynomial A F)

namespace UnboundedArithmeticCircuit

variable {F A B : Type*} [Field F] (c : UnboundedArithmeticCircuit F A B)

/-- An ordinary arithmetic circuit symbolically computes `f` if all gates are defined in
the rational-function field, with selection disallowed, and every output equals its target. -/
noncomputable def ComputesRational (f : B → ArithmeticRationalFunction F A) : Prop := by
  classical
  let embed : MvPolynomial A F →+* ArithmeticRationalFunction F A := algebraMap _ _
  let constant (x : F) := embed (MvPolynomial.C x)
  let input (a : A) := embed (MvPolynomial.X a)
  exact (∀ i, (c.evaluateGate (fun _ => none) constant input i).isSome) ∧
    ∀ b, c.evaluateOutput (fun _ => none) constant input b = some (f b)

/-- A piecewise arithmetic circuit computes `f` if for every input assignment every gate
is defined in the field and the designated outputs give `f` at that assignment. -/
noncomputable def ComputesPiecewise (f : (A → F) → B → F) : Prop := by
  classical
  exact ∀ input, (∀ i, (c.evaluateGate
    (some ∘ UnboundedArithmeticGate.firstNonzero) id input i).isSome) ∧
    ∀ b, c.evaluateOutput (some ∘ UnboundedArithmeticGate.firstNonzero) id input b =
      some (f input b)

end UnboundedArithmeticCircuit

variable {F : Type*} [Field F] {inputs outputs : ℕ → ℕ}

/-- Arithmetic `AC⁰` for a family of rational functions with specified input and output
arities: a family of symbolic circuits of polynomial wire size and uniformly bounded depth. -/
def IsRationalArithmeticAC0
    (f : (n : ℕ) → Fin (outputs n) → ArithmeticRationalFunction F (Fin (inputs n))) : Prop :=
  ∃ (k C d : ℕ), ∀ n, ∃ c : UnboundedArithmeticCircuit F (Fin (inputs n)) (Fin (outputs n)),
    c.wireCount ≤ C * (n + 1) ^ k ∧ c.HasDepthAtMost d ∧ c.ComputesRational (f n)

/-- Piecewise arithmetic `AC⁰` for a family of functions on field inputs, with the same
wire and depth bounds and all gates defined on every input at each size. -/
def IsPiecewiseArithmeticAC0
    (f : (n : ℕ) → (Fin (inputs n) → F) → Fin (outputs n) → F) : Prop :=
  ∃ (k C d : ℕ), ∀ n, ∃ c : UnboundedArithmeticCircuit F (Fin (inputs n)) (Fin (outputs n)),
    c.wireCount ≤ C * (n + 1) ^ k ∧ c.HasDepthAtMost d ∧ c.ComputesPiecewise (f n)

end Cslib.Complexity.Algebraic

end
