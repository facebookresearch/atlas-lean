/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CircuitComposition
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Straight-line ring programs in `TimeM` and their arithmetic circuits

A straight-line program is a finite sequence of steps. Each step adds, subtracts or multiplies
two operands, each a constant, an input or the result of an earlier step, and the program ends
by naming an operand for each output. Its `TimeM` run charges one tick per step. Compiling it
gives an arithmetic circuit with one gate per step, so the circuit has as many gates as the run
has ticks, and the circuit computes the run's outputs.

## Cost model

Charged primitives: each ring addition, subtraction and multiplication, one tick each.
Free: constants, input reads, reads of earlier results, and naming outputs. Size measure: the
number of steps. A program does not branch; a family of programs indexed by a size branches only
on that size when it is built, so the tick count of each member is independent of the data.

## References

* M. Bläser, *Fast Matrix Multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), Section 2.1 and Definition 2.4.
-/

set_option autoImplicit false

universe u v w

namespace Cslib.Complexity.Algebraic

open Cslib.Algorithms.Lean

@[expose] public section

/-- **Straight-line program.** A straight-line program over $R$ with inputs indexed by $A$ and
outputs indexed by $B$, after $n$ earlier steps, either names an output operand for each
$b \in B$, or performs one arithmetic gate on operands that are constants, inputs or the results
of the $n$ earlier steps, and continues as a straight-line program after $n + 1$ steps. -/
inductive StraightLineProgram (R : Type u) (A : Type v) (B : Type w) : ℕ → Type (max u v w)
  | ret {n : ℕ} (output : B → ArithmeticOperand R A n) : StraightLineProgram R A B n
  | step {n : ℕ} (gate : ArithmeticGate R A n) (rest : StraightLineProgram R A B (n + 1)) :
      StraightLineProgram R A B n

namespace StraightLineProgram

variable {R : Type u} {A : Type v} {B : Type w}

/-- **Length of a straight-line program.** The number of steps of a straight-line program. -/
def length : {n : ℕ} → StraightLineProgram R A B n → ℕ
  | _, .ret _ => 0
  | _, .step _ rest => rest.length + 1

/-- **Multiplication steps.** The number of steps of a straight-line program that multiply. -/
def mulCount : {n : ℕ} → StraightLineProgram R A B n → ℕ
  | _, .ret _ => 0
  | _, .step (.add _ _) rest => rest.mulCount
  | _, .step (.sub _ _) rest => rest.mulCount
  | _, .step (.mul _ _) rest => rest.mulCount + 1

/-- **Addition and subtraction steps.** The number of steps of a straight-line program that add
or subtract. -/
def addSubCount : {n : ℕ} → StraightLineProgram R A B n → ℕ
  | _, .ret _ => 0
  | _, .step (.add _ _) rest => rest.addSubCount + 1
  | _, .step (.sub _ _) rest => rest.addSubCount + 1
  | _, .step (.mul _ _) rest => rest.addSubCount

/-- **Run of a straight-line program.** Let $R$ have addition, subtraction and multiplication.
Given a value for each input and the values of the $n$ earlier steps, a program that names output
operands returns their values at no cost; a program that starts with a gate charges one tick,
appends the gate's value to the earlier values and runs the rest. -/
def run [Add R] [Sub R] [Mul R] : {n : ℕ} → StraightLineProgram R A B n →
    (A → R) → (Fin n → R) → TimeM ℕ (B → R)
  | _, .ret output, x, env => pure fun b => (output b).evaluate x env
  | _, .step g rest, x, env => do
      TimeM.tick 1
      rest.run x (Fin.snoc env (g.evaluate x env))

/-- **Operand with earlier results as inputs.** An operand after $n$ steps becomes an operand
over the inputs $A \oplus \{0, \dots, n - 1\}$, in any number of nodes: a constant stays, an input
$a$ becomes the input $a$ on the left, and a reference to step $i$ becomes the input $i$ on the
right. -/
def operandAsInput {n m : ℕ} : ArithmeticOperand R A n → ArithmeticOperand R (A ⊕ Fin n) m
  | .constant c => .constant c
  | .input a => .input (.inl a)
  | .node i => .input (.inr i)

/-- **Gate with earlier results as inputs.** A gate after $n$ steps becomes a gate over the inputs
$A \oplus \{0, \dots, n - 1\}$ with the same operation, each operand converted by reading
references to earlier steps as inputs. -/
def gateAsInput {n m : ℕ} : ArithmeticGate R A n → ArithmeticGate R (A ⊕ Fin n) m
  | .add a b => .add (operandAsInput a) (operandAsInput b)
  | .sub a b => .sub (operandAsInput a) (operandAsInput b)
  | .mul a b => .mul (operandAsInput a) (operandAsInput b)

/-- **One-step circuit.** For a gate $g$ after $n$ steps, the circuit with inputs
$A \oplus \{0, \dots, n - 1\}$, outputs $A \oplus \{0, \dots, n\}$ and exactly one gate, $g$ with
earlier results read as inputs. Its output $a$ on the left is the input $a$, its output $i < n$
on the right is the input $i$, and its output $n$ on the right is the gate. -/
def stepCircuit {n : ℕ} (g : ArithmeticGate R A n) :
    ArithmeticCircuit R (A ⊕ Fin n) (A ⊕ Fin (n + 1)) where
  size := 1
  gate _ := gateAsInput g
  output := Sum.elim (fun a => .input (.inl a))
    (Fin.lastCases (motive := fun _ => ArithmeticOperand R (A ⊕ Fin n) 1) (.node 0)
      fun i => .input (.inr i))

/-- **Circuit of a program after $n$ steps.** The circuit with inputs
$A \oplus \{0, \dots, n - 1\}$ that reads the results of the $n$ earlier steps as inputs: for a
program that names outputs it has no gates and those outputs; for a program that starts with a
gate it is the circuit of the rest with the one-step circuit of that gate substituted for its
inputs. -/
def contextCircuit : {n : ℕ} → StraightLineProgram R A B n → ArithmeticCircuit R (A ⊕ Fin n) B
  | _, .ret output => ⟨0, fun i => i.elim0, fun b => operandAsInput (output b)⟩
  | _, .step g rest => rest.contextCircuit.subst (stepCircuit g)

/-- **Input circuit.** The circuit with inputs $A$, outputs $A \oplus \emptyset$ and no gates,
whose output $a$ is the input $a$. -/
def inputCircuit : ArithmeticCircuit R A (A ⊕ Fin 0) :=
  ⟨0, fun i => i.elim0, Sum.elim (fun a => .input a) fun i => i.elim0⟩

/-- **Compiled circuit of a straight-line program.** The arithmetic circuit of a straight-line
program with no earlier steps: the circuit of the program after zero steps, with the input
circuit substituted for its inputs. -/
def toCircuit (p : StraightLineProgram R A B 0) : ArithmeticCircuit R A B :=
  p.contextCircuit.subst inputCircuit

/-- **Steps split by operation.** Every step of a straight-line program multiplies, or adds or
subtracts: its length is its number of multiplication steps plus its number of addition and
subtraction steps. -/
theorem length_eq_mulCount_add_addSubCount {n : ℕ} (p : StraightLineProgram R A B n) :
    p.length = p.mulCount + p.addSubCount := by
  induction p with
  | ret _ => rfl
  | step g _ ih => cases g <;> simp [length, mulCount, addSubCount, ih] <;> omega

/-- **Ticks of a run.** Let $R$ have addition, subtraction and multiplication. For every
straight-line program over $R$, every input assignment and all values of the earlier steps, the
run charges exactly as many ticks as the program has steps. -/
theorem time_run [Add R] [Sub R] [Mul R] {n : ℕ} (p : StraightLineProgram R A B n)
    (x : A → R) (env : Fin n → R) : (p.run x env).time = p.length := by
  induction p with
  | ret _ => rfl
  | step _ _ ih => simp [run, length, ih]; omega

private theorem operandAsInput_evaluate {n m : ℕ} (x : A → R) (env : Fin n → R)
    (o : ArithmeticOperand R A n) (computed : Fin m → R) :
    (operandAsInput o).evaluate (Sum.elim x env) computed = o.evaluate x env := by
  cases o <;> rfl

private theorem gateAsInput_evaluate [Add R] [Sub R] [Mul R] {n m : ℕ} (x : A → R)
    (env : Fin n → R) (g : ArithmeticGate R A n) (computed : Fin m → R) :
    (gateAsInput g).evaluate (Sum.elim x env) computed = g.evaluate x env := by
  cases g <;> simp [gateAsInput, ArithmeticGate.evaluate, operandAsInput_evaluate]

private theorem stepCircuit_evaluate [Add R] [Sub R] [Mul R] {n : ℕ} (x : A → R)
    (env : Fin n → R) (g : ArithmeticGate R A n) (a : A ⊕ Fin (n + 1)) :
    (stepCircuit g).evaluate (Sum.elim x env) a =
      Sum.elim x (Fin.snoc env (g.evaluate x env)) a := by
  cases a with
  | inl _ => rfl
  | inr i =>
      refine Fin.lastCases ?_ ?_ i
      · simp only [ArithmeticCircuit.evaluate, stepCircuit, Sum.elim,
          Fin.lastCases_last, ArithmeticOperand.evaluate, Fin.snoc_last]
        rw [ArithmeticCircuit.evaluateNode.eq_1]
        exact gateAsInput_evaluate x env g _
      · intro i
        simp only [ArithmeticCircuit.evaluate, stepCircuit, Sum.elim,
          Fin.lastCases_castSucc, ArithmeticOperand.evaluate, Fin.snoc_castSucc]

/-- **Size of the circuit after $n$ steps.** The circuit of a straight-line program after $n$
steps has exactly as many gates as the program has steps. -/
theorem size_contextCircuit {n : ℕ} (p : StraightLineProgram R A B n) :
    p.contextCircuit.size = p.length := by
  induction p with
  | ret _ => rfl
  | step g _ ih =>
      have h1 : (stepCircuit g).size = 1 := rfl
      simp [contextCircuit, length, ArithmeticCircuit.size_subst, h1, ih]; omega

/-- **Circuit after $n$ steps computes the run.** Let $R$ have addition, subtraction and
multiplication. For every straight-line program over $R$ after $n$ steps, every input assignment
$x$, all values $e$ of the earlier steps and every output $b$, the circuit of the program
evaluated on $x$ and $e$ has the value at $b$ that the run on $x$ and $e$ returns at $b$. -/
theorem evaluate_contextCircuit [Add R] [Sub R] [Mul R] {n : ℕ}
    (p : StraightLineProgram R A B n) (x : A → R) (env : Fin n → R) (b : B) :
    p.contextCircuit.evaluate (Sum.elim x env) b = (p.run x env).ret b := by
  induction p with
  | ret _ =>
      simp [contextCircuit, ArithmeticCircuit.evaluate, run, operandAsInput_evaluate]
  | step g _ ih =>
      have hfun : (fun a => (stepCircuit g).evaluate (Sum.elim x env) a) =
          Sum.elim x (Fin.snoc env (g.evaluate x env)) :=
        funext (stepCircuit_evaluate x env g)
      simp only [contextCircuit, ArithmeticCircuit.evaluate_subst, hfun, ih]
      simp [run]

/-- **Size of the compiled circuit.** The compiled circuit of a straight-line program has exactly
as many gates as the program has steps. -/
theorem size_toCircuit (p : StraightLineProgram R A B 0) : p.toCircuit.size = p.length := by
  simp [toCircuit, ArithmeticCircuit.size_subst, inputCircuit, size_contextCircuit]

/-- **The compiled circuit computes the run.** Let $R$ have addition, subtraction and
multiplication. For every straight-line program over $R$, every input assignment $x$ and every
output $b$, the compiled circuit evaluated on $x$ has the value at $b$ that the run on $x$ from no
earlier steps returns at $b$. -/
theorem evaluate_toCircuit [Add R] [Sub R] [Mul R] (p : StraightLineProgram R A B 0)
    (x : A → R) (b : B) : p.toCircuit.evaluate x b = (p.run x Fin.elim0).ret b := by
  simp only [toCircuit, ArithmeticCircuit.evaluate_subst]
  have hfun : (fun a => inputCircuit.evaluate x a) = Sum.elim x Fin.elim0 := by
    funext a
    cases a with
    | inl _ => rfl
    | inr i => exact i.elim0
  rw [hfun]
  exact evaluate_contextCircuit p x Fin.elim0 b

/-- **Gates equal ticks.** Let $R$ have addition, subtraction and multiplication. For every
straight-line program over $R$ and every input assignment, the compiled circuit has exactly as
many gates as the run of the program from no earlier steps charges ticks. -/
theorem size_toCircuit_eq_time_run [Add R] [Sub R] [Mul R] (p : StraightLineProgram R A B 0)
    (x : A → R) : p.toCircuit.size = (p.run x Fin.elim0).time := by
  rw [size_toCircuit, time_run]

end StraightLineProgram

end

end Cslib.Complexity.Algebraic
