/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Simulation

/-!
# Inlining a finite library of NAND procedures

**Scopes as types.** An arity list, newest entry first, determines the vocabulary of a
straight-line body. Each new procedure has its own numbered input and gate wires and selects
one wire to return. Its body is checked in the *old* vocabulary, so calls cannot form cycles.
The main circuit can return a tuple. For several results from a subroutine one may declare a
single-result procedure for each component; this convention need not preserve sharing between
components.

**Two ways to run a call.** The source evaluator passes bits to the earlier body. The compiler
instead passes wires to a fresh copy of its NAND expansion. CSLib's program substitution maps
input references to the actual argument wires and places the copied gates after the caller's
existing gates. Thus copying a body cannot capture a caller's local wire, and using a formal
argument several times does not recompute the wire supplying it.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
§4.1.1, Theorem 4.1 and Remark 4.2, printed pp. 161–162,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (procedure elimination and the order of
declarations; wire indexing and the exact expansion cost are formalization choices).
-/

@[expose] public section

namespace Cslib.Circuits.NandProc

/-- **Finite call vocabulary.** A list of natural-number arities, in reverse declaration order,
indexes single-bit-result operations for acyclic straight-line circuits. With no declarations
the sole symbol is binary NAND, interpreted as $\neg(a\land b)$. Extending by arity $r$ adds a
fresh symbol with $r$ arguments; each older symbol keeps its original arity.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
§4.1.1 and Theorem 4.1, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(syntax of procedure calls; finite arity lists replace names here). -/
def signature (rs : List ℕ) : Signature :=
  rs.foldr (fun r σ => ⟨Option σ.Op, fun op => op.elim r σ.Arity⟩) ⟨Unit, fun _ => 2⟩

/-- **Ordered procedure declarations.** For a finite list of natural arities, a library stores
one Boolean straight-line body per entry. A body of arity $r$ uses $r$ formal input wires and
returns one bit. It can use binary NAND ($\neg(a\land b)$) or call earlier bodies, but cannot
call itself or a later declaration. Within a body, gates may read only inputs and earlier gates.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 4.1 and Remark 4.2, printed pp. 161–162,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(acyclic declarations; CSLib circuits are used for their single-result bodies). -/
inductive Library : List ℕ → Type where
  /-- **Initial scope.** The empty library has no single-output procedures. Its combinational
  bodies can use only binary NAND, $\neg(a\land b)$, on previously available wires.

  Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
  Theorem 4.1, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
  (procedure-free fragment). -/
  | empty : Library []
  /-- **Local body declaration.** Given a finite earlier library and a straight-line Boolean
  circuit on $r$ formal inputs with one designated output, register that circuit at a fresh
  index. Its operations are binary NAND ($\neg(a\land b)$) and calls into the earlier library.

  Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
  §4.1.1 and Remark 4.2, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
  (earlier-procedure scope). -/
  | declare {rs : List ℕ} {r : ℕ} (prior : Library rs) (body : Circuit (signature rs) r 1) :
      Library (r :: rs)

variable {rs : List ℕ} {n m : ℕ}

/-- **Evaluation by calls.** For a finite acyclic library of single-output procedures, interpret
each operation on a tuple of bits of its declared arity. Binary NAND returns $\neg(a\land b)$;
a call evaluates its stored straight-line body on the actual bits, using only earlier meanings,
and reads its one return wire. No compiled circuit enters this definition.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
§4.1.1 and Theorem 4.1, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(meaning of a procedure call). -/
def Library.meaning : {rs : List ℕ} → Library rs → Interpretation (signature rs) Bool
  | _, .empty => fun _ (x : Fin 2 → Bool) => !(x 0 && x 1)
  | _, .declare prior body => fun
    | none => fun x => body.eval prior.meaning x 0
    | some op => prior.meaning op

-- Lift native program substitution to an arbitrary tuple of designated output wires.
private def substitute {σ : Signature} (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit (signature []) (σ.Arity op) 1) : Circuit (signature []) n m :=
  ⟨c.program.simulateProgram impl, c.program.simulateRenaming impl ∘ c.outputs⟩

private theorem eval_substitute {σ : Signature} {I : Interpretation σ Bool} (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit (signature []) (σ.Arity op) 1)
    (h : ∀ op, (impl op).Computes Library.empty.meaning (single (I op))) :
    (substitute c impl).eval Library.empty.meaning = c.eval I :=
  funext fun x => congrArg (· ∘ c.outputs) (c.program.trace_simulate impl h x)

-- Build the operation implementations from syntax, starting with the primitive, not an oracle.
private def implementation : {rs : List ℕ} → Library rs →
    (op : (signature rs).Op) → Circuit (signature []) ((signature rs).Arity op) 1
  | _, .empty => fun _ => ⟨.gate .empty ⟨(), Wire.input⟩, fun _ => .gate 0⟩
  | _, .declare prior body => fun
    | none => substitute body (implementation prior)
    | some op => implementation prior op

private theorem implementation_correct (lib : Library rs) : ∀ op,
    (implementation lib op).Computes Library.empty.meaning (single (lib.meaning op)) := by
  induction lib with
  | empty => intro op x; rfl
  | declare prior body ih =>
    intro op
    cases op with
    | some old => exact ih old
    | none =>
      intro x
      funext j
      change (substitute body (implementation prior)).eval Library.empty.meaning x j =
        body.eval prior.meaning x 0
      rw [eval_substitute _ _ ih, Fin.eq_zero j]

/-- **Elimination compiler.** Given a finite, earlier-call-only library of finite-arity,
single-result Boolean procedures and a straight-line main circuit with $n$ input wires and
$m$ designated outputs, inline each call. The target is a straight-line circuit with the same
interface and only binary NAND gates ($\neg(a\land b)$). Actual arguments are wires, not
expressions to duplicate when used twice in a body.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 4.1, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(elimination by fresh copies of procedure bodies; multiple main outputs are retained here). -/
@[no_expose] def Library.compile (lib : Library rs) (main : Circuit (signature rs) n m) :
    Circuit (signature []) n m := substitute main (implementation lib)

/-- **Procedure elimination preserves every result bit.** For any finite sequence of acyclic
Boolean declarations with finite arities and one output per procedure, let the main circuit
have $n$ inputs and $m$ outputs. At every input tuple, evaluation after compilation with binary
NAND ($\neg(a\land b)$) alone equals evaluation of the main circuit by procedure calls, in the
same output order.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 4.1 and Remark 4.2, printed pp. 161–162,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(nonrecursive procedure elimination; stated as correctness of an explicit compiler). -/
theorem Library.eval_compile (lib : Library rs) (main : Circuit (signature rs) n m) :
    (lib.compile main).eval Library.empty.meaning = main.eval lib.meaning :=
  eval_substitute main _ (implementation_correct lib)

/-- **Expanded cost per operation.** In a finite library of acyclic single-result Boolean
procedures with natural-number arities, charge one gate for binary NAND ($\neg(a\land b)$).
Charge each call the sum of the earlier operation costs over its straight-line body, counting
occurrences rather than distinct callees. An input returned by an empty body needs no gate.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 4.1, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(inlining motivation only; this cost model is additional). -/
def Library.gateCost : {rs : List ℕ} → Library rs → (signature rs).Op → ℕ
  | _, .empty => fun _ => 1
  | _, .declare prior body => fun
    | none => body.program.cost prior.gateCost
    | some op => prior.gateCost op

private theorem implementation_size (lib : Library rs) : ∀ op,
    (implementation lib op).size = lib.gateCost op := by
  induction lib with
  | empty => intro op; rfl
  | declare prior body ih =>
    intro op
    cases op with
    | some old => exact ih old
    | none => exact congrArg body.program.cost (funext ih)

/-- **Exact compiled gate count.** With a finite library of single-bit-result, finite-arity
procedures calling only earlier bodies, compile a straight-line Boolean main circuit on $n$
inputs and $m$ outputs. Its NAND count is the sum over main lines of their recursively expanded
costs. Binary NAND ($\neg(a\land b)$) costs one, forwarding a wire costs zero, and each call
site pays for its body but not again for its already computed arguments.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Theorem 4.1, printed pp. 161–162, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(the construction being counted; the exact gate count is not a claim of the theorem). -/
theorem Library.size_compile (lib : Library rs) (main : Circuit (signature rs) n m) :
    (lib.compile main).size = main.program.cost lib.gateCost :=
  congrArg main.program.cost (funext (implementation_size lib))

end Cslib.Circuits.NandProc
