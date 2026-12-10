/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# A NAND circuit interpreting binary gate addresses

A program counter supplies each destination implicitly. Two independently addressed reads and
one NAND produce the next value. The table of past results crosses each stage as wires, not as
copies of the gates that computed them.
-/

namespace Cslib.Circuits.BoundedNand

local notation "Basis" => Signature.mk Unit (fun _ => 2)
local notation "NAND" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))
local notation "width(" n "," s ")" => (Nat.log 2 (n + s) + 1)
variable {N n g b : ℕ}

private def gate₂ (u v : Wire N g) : Line Basis N g := ⟨(), ![u, v]⟩
private def nand₂ : Circuit Basis 2 1 :=
  ⟨.gate .empty (gate₂ (.input 0) (.input 1)), fun _ => .gate 0⟩
private def mux : Circuit Basis 3 1 :=
  let p : Program Basis 3 1 := .gate .empty (gate₂ (.input 0) (.input 0))
  let q := p.gate (gate₂ (.gate 0) (.input 1))
  let r := q.gate (gate₂ (.input 0) (.input 2))
  ⟨r.gate (gate₂ (.gate 1) (.gate 2)), fun _ => .gate 3⟩

private theorem mux_eval (x : Fin 3 → Bool) :
    mux.eval NAND x 0 = if x 0 then x 2 else x 1 := by
  change (!(!(!(x 0 && x 0) && x 1) && !(x 0 && x 2))) = _
  cases x 0 <;> simp

private def tree : (b : ℕ) → (Fin b → Fin N) → (ℕ → Fin N) → Circuit Basis N 1
  | 0, _, atLeaf => .wiring _ (fun _ => atLeaf 0)
  | w + 1, ctl, atLeaf =>
    let lo := tree w (ctl ∘ Fin.succ) (fun a => atLeaf (2 * a))
    let hi := tree w (ctl ∘ Fin.succ) (fun a => atLeaf (2 * a + 1))
    mux.comp ((Circuit.wiring Basis (fun _ : Fin 1 => ctl 0)).append (lo.append hi))

private def number : (b : ℕ) → (Fin b → Bool) → ℕ
  | 0, _ => 0
  | w + 1, bits => 2 * number w (bits ∘ Fin.succ) + (bits 0).toNat

private theorem number_bits (w a : ℕ) (h : a < 2 ^ w) :
    number w (fun i => a.testBit i) = a := by
  induction w generalizing a with
  | zero => simp_all [number]
  | succ w ih =>
    rw [pow_succ] at h
    simp only [number, Function.comp_def, Fin.val_succ, Nat.testBit_succ]
    rw [ih (a / 2) (by omega)]
    by_cases h₁ : a % 2 = 1 <;> simp [h₁] <;> omega

private theorem tree_eval (w) (ctl : Fin w → Fin N) (v : ℕ → Fin N) (x : Fin N → Bool) :
    (tree w ctl v).eval NAND x 0 = x (v (number w (x ∘ ctl))) := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    rw [tree, Circuit.eval_comp, mux_eval]
    simp only [Circuit.eval_append, Circuit.eval_wiring]
    change (if x (ctl 0) then (tree w _ _).eval NAND x 0 else (tree w _ _).eval NAND x 0) = _
    rw [ih, ih]
    simp only [number, Function.comp_apply]
    cases x (ctl 0) <;> rfl

private theorem tree_budget (w) (ctl : Fin w → Fin N) (v : ℕ → Fin N) :
    (tree w ctl v).size + 4 ≤ 4 * 2 ^ w := by
  induction w generalizing v with
  | zero => exact le_refl 4
  | succ w ih =>
    simp only [tree, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Nat.zero_add]
    have hl := ih (ctl ∘ Fin.succ) (fun a => v (2 * a))
    have hr := ih (ctl ∘ Fin.succ) (fun a => v (2 * a + 1))
    change _ + 4 + 4 ≤ _
    rw [pow_succ]; omega

private def addr : Wire n g → ℕ
  | .input i => i
  | .gate j => n + j

private theorem addr_lt (w : Wire n g) : addr w < n + g := by cases w <;> simp [addr]; omega
private def port (l : Line Basis n g) (e : Fin 2) := l.wires e
private theorem addr_cast (w : Wire n g) : addr w.castSucc = addr w := by cases w <;> rfl

-- The state lists the original evaluator pins followed by the simulated gate values.
private def source [NeZero n] (src : Fin n → Fin N) (j a : ℕ) : Fin (N + j) :=
  if hi : a < n then (src ⟨a, hi⟩).castAdd j
  else if hg : a < n + j then Fin.natAdd N ⟨a - n, by omega⟩
  else (src 0).castAdd j

private theorem source_addr [NeZero n] (src : Fin n → Fin N) (x : Fin N → Bool)
    (p : Program Basis n g) (w : Wire n g) :
    Fin.append x (p.eval NAND (x ∘ src)) (source src g (addr w)) = p.trace NAND (x ∘ src) w := by
  cases w with
  | input i => simp [source, addr, Program.trace]
  | gate j => simp [source, addr, Program.trace, show ¬ n + j.val < n by omega]

private def select [NeZero n] (src : Fin n → Fin N) (j : ℕ) (ctl : Fin b → Fin N) :=
  tree b (fun i => (ctl i).castAdd j) (source src j)

private theorem select_eval [NeZero n] (src : Fin n → Fin N) (x : Fin N → Bool)
    (p : Program Basis n g) (w : Wire n g) (ctl : Fin b → Fin N) (ha : addr w < 2 ^ b)
    (hc : ∀ i, x (ctl i) = (addr w).testBit i) :
    (select src g ctl).eval NAND (Fin.append x (p.eval NAND (x ∘ src))) 0 =
      p.trace NAND (x ∘ src) w := by
  rw [select, tree_eval]
  simp only [Function.comp_def, Fin.append_left, hc, number_bits _ _ ha]
  exact source_addr src x p w

private def stages [NeZero n] (src : Fin n → Fin N) (ctl : ℕ → Fin 2 → Fin b → Fin N) :
    (j : ℕ) → Circuit Basis N (N + j)
  | 0 => .id _ N
  | j + 1 =>
    let pair := (select src j (ctl j 0)).append (select src j (ctl j 1))
    ((Circuit.id Basis (N + j)).append (nand₂.comp pair)).comp (stages src ctl j)

private theorem stages_eval [NeZero n] (src : Fin n → Fin N) (ctl : ℕ → Fin 2 → Fin b → Fin N)
    (x : Fin N → Bool) (p : Program Basis n g) (hb : n + g ≤ 2 ^ b)
    (hc : ∀ (j : Fin g) e i, x (ctl j e i) = (addr (port (p.lines j) e)).testBit i) :
    (stages src ctl g).eval NAND x = Fin.append x (p.eval NAND (x ∘ src)) := by
  induction p with
  | empty => simp [stages, Program.eval]
  | @gate j p l ih =>
    have old (k : Fin j) e i := hc k.castSucc e i
    have new e i := hc (Fin.last j) e i
    simp only [Program.lines_gate_castSucc, Program.lines_gate_last] at old new
    simp only [port, Line.mapWires_wires, Wire.Renaming.castSucc_apply, addr_cast,
      Fin.val_castSucc, Fin.val_last] at old new
    let y := Fin.append x (p.eval NAND (x ∘ src))
    have rd (e : Fin 2) := select_eval src x p (l.wires e) (ctl j e)
      ((addr_lt _).trans_le (by omega)) (new e)
    have hn : (nand₂.comp ((select src j (ctl j 0)).append (select src j (ctl j 1)))).eval NAND y =
        fun _ => l.eval NAND (x ∘ src) (p.eval NAND (x ∘ src)) := by
      funext o
      rw [Circuit.eval_comp, Circuit.eval_append]
      change (!((select src j (ctl j 0)).eval NAND y 0 &&
        (select src j (ctl j 1)).eval NAND y 0)) = _
      rw [show y = _ from rfl, rd, rd]
      rfl
    rw [stages, Circuit.eval_comp, ih (by omega) old, Circuit.eval_append]
    change Fin.append y _ = _
    rw [hn]
    have ep : (p.gate l).eval NAND (x ∘ src) = Fin.snoc (p.eval NAND (x ∘ src))
        (l.eval NAND (x ∘ src) (p.eval NAND (x ∘ src))) := by
      funext i; refine Fin.lastCases ?_ (fun t => ?_) i <;> simp
    rw [ep, Fin.append_snoc, Fin.snoc_eq_append]
    congr 1; funext i; rw [Subsingleton.elim i 0]; rfl

private theorem stages_budget [NeZero n] (src : Fin n → Fin N) (ctl : ℕ → Fin 2 → Fin b → Fin N)
    (j : ℕ) : (stages src ctl j).size ≤ j * (8 * 2 ^ b + 1) := by
  induction j with
  | zero => simp [stages]
  | succ j ih =>
    simp only [stages, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Nat.zero_add]
    have h (e : Fin 2) := tree_budget b (fun i => (ctl j e i).castAdd j) (source src j)
    change _ + ((select src j (ctl j 0)).size + (select src j (ctl j 1)).size + 1) ≤ _
    unfold select; rw [Nat.succ_mul]; have := h 0; have := h 1; omega

private def outputs : (m : ℕ) → (Fin m → Circuit Basis N 1) → Circuit Basis N m
  | 0, _ => .wiring _ Fin.elim0
  | m + 1, f => (outputs m (f ∘ Fin.castSucc)).append (f (Fin.last m))

private theorem outputs_eval (m) (f : Fin m → Circuit Basis N 1) (x : Fin N → Bool) :
    (outputs m f).eval NAND x = fun i => (f i).eval NAND x 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [outputs, Circuit.eval_append, ih]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.append_right _ _ (0 : Fin 1)
    · exact Fin.append_left _ _ j

private theorem outputs_budget (m B) (f : Fin m → Circuit Basis N 1) (h : ∀ i, (f i).size ≤ B) :
    (outputs m f).size ≤ m * B := by
  induction m with
  | zero => simp [outputs]
  | succ m ih =>
    rw [outputs, Circuit.size_append, Nat.succ_mul]
    exact Nat.add_le_add (ih _ fun i => h i.castSucc) (h _)

private def rows {s m} (p : Program Basis n s) (out : Fin m → Wire n s) : Fin (s + s + m) → ℕ :=
  Fin.append (Fin.append (fun j => addr (port (p.lines j) 0)) (fun j => addr (port (p.lines j) 1)))
    (addr ∘ out)

/-- **A binary description of NAND wiring.** For a circuit on $n$ Boolean inputs with $s$
ordered two-argument NAND gates and $m$ designated output wires, number the inputs from zero
and the gates from $n$. Record the first operand of every gate in order, then all second
operands, then the output wires in order. Each of the $2s+m$ addresses occupies
$1+\lfloor\log_2(n+s)\rfloor$ bits, least significant first (one bit if $n+s=0$).
Input names and destination names are not stored; repeated operands and outputs are allowed.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Theorems 5.9–5.10, pp. 195–196, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
This fixed-shape encoding differs from the book's assignment triples. -/
public def describe {n m} (c : Circuit Basis n m) :
    Fin ((c.size + c.size + m) * width(n,c.size)) → Bool := fun t =>
  let p : Fin (c.size + c.size + m) × Fin width(n,c.size) := finProdFinEquiv.symm t
  (rows c.program c.outputs p.1).testBit p.2

private def pin (n : ℕ) {r b : ℕ} (row : Fin r) (bit : Fin b) : Fin (n + r * b) :=
  Fin.natAdd n (finProdFinEquiv (row, bit))

private def control (n s m : ℕ) [NeZero n] (j : ℕ) (e : Fin 2) (i : Fin width(n,s)) :
    Fin (n + (s + s + m) * width(n,s)) :=
  if h : j < s then pin n ((if e = 0 then Fin.castAdd s ⟨j,h⟩ else Fin.natAdd s ⟨j,h⟩).castAdd m) i
  else Fin.castAdd _ 0

private def outControl (n s m : ℕ) (j : Fin m) (i : Fin width(n,s)) :=
  pin n (Fin.natAdd (s + s) j) i

/-- **A fixed NAND interpreter with data-controlled wiring.** Fix $n>0$ input bits, $s$ binary
NAND gates, and $m$ output wires for the simulated circuit. The interpreter itself uses only
binary NAND. Its pins take the $n$ data bits followed by $2s+m$ unsigned addresses, each of
width $1+\lfloor\log_2(n+s)\rfloor$, low bit first: left operands, right operands, outputs.
On Boolean bits, NAND returns zero only on the pair $(1,1)$. Gate $j$ reads the $n$ inputs or
any of the first $j$ gate results, then appends its result. Outputs may select a gate or an
input. An unavailable address selects the value on input pin number zero; it does not force
the output word to zero. Such descriptions represent the same wiring as their repaired versions.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Theorems 5.9–5.10, pp. 195–196, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
Here the shape is fixed externally; the encoding and malformed-data convention are different. -/
public def interpreter (n s m : ℕ) [NeZero n] : Circuit Basis (n + (s + s + m) * width(n,s)) m :=
  let src := Fin.castAdd ((s + s + m) * width(n,s)) (n := n)
  (outputs m (fun j => select src s (outControl n s m j))).comp (stages src (control n s m) s)

/-- **One interpreter handles every wiring of its shape.** Let a circuit on $n>0$ Boolean
inputs have $s$ binary NAND gates in program order and $m$ designated wires. For every input
assignment, supply those bits and then the circuit's binary description to the interpreter
for $(n,s,m)$. Its $m$ results agree in order with evaluation of the given circuit. Each field
has $1+\lfloor\log_2(n+s)\rfloor$ bits. The fields encode first operands, second operands and
outputs as unsigned low-bit-first indices; inputs precede gates. Inputs need not be used and
outputs need not be distinct gates.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Theorem 5.9, p. 195, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
The agreement is for this implicit-destination encoding, not the book's literal bit format. -/
public theorem interpreter_describe {n m} [NeZero n] (c : Circuit Basis n m) (x : Fin n → Bool) :
    (interpreter n c.size m).eval NAND (Fin.append x (describe c)) = c.eval NAND x := by
  rcases c with ⟨p, out⟩
  rename_i s
  let src := Fin.castAdd ((s + s + m) * width(n,s)) (n := n)
  let X := Fin.append x (describe (Circuit.mk p out))
  have get (r : Fin (s+s+m)) (i : Fin width(n,s)) :
      X (pin n r i) = (rows p out r).testBit i := by
    simp only [X, pin, Fin.append_right, describe, Equiv.symm_apply_apply]
  have readOp (j : Fin s) (e : Fin 2) (i : Fin width(n,s)) :
      X (control n s m j e i) = (addr (port (p.lines j) e)).testBit i := by
    have he : e = 0 ∨ e = 1 := by omega
    rcases he with rfl | rfl <;> simp [control, j.isLt, get, rows, -Fin.natAdd_eq_addNat]
  have fit := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+s)).le
  change (interpreter n s m).eval NAND X = _
  rw [interpreter, Circuit.eval_comp, stages_eval src _ X p fit readOp, outputs_eval]
  funext j
  have outRead (i : Fin width(n,s)) : X (outControl n s m j i) = (addr (out j)).testBit i := by
    simp only [outControl, get, rows, Fin.append_right, Function.comp_apply]
  apply (select_eval src X p (out j) _ ((addr_lt _).trans_le fit) outRead).trans
  have original : X ∘ src = x := Fin.append_comp_castAdd x _
  rw [original]; rfl

/-- **Gate budget for interpreting binary addresses.** For $n>0$ Boolean inputs, $s$ binary
NAND instructions and $m$ designated wires, the interpreter uses at most
$8(2s+m)(n+s)+s$ two-input NAND gates. Size counts operations, not pins or output designations.
There is no restriction here on the number of unused inputs or repeated output selections.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Theorem 5.10, p. 196, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
This bound is for binary source addresses with destinations implicit in program order. -/
public theorem interpreter_size (n s m : ℕ) [NeZero n] :
    (interpreter n s m).size ≤ 8 * (s + s + m) * (n + s) + s := by
  let src := Fin.castAdd ((s+s+m) * width(n,s)) (n := n)
  have hp : 2 ^ width(n,s) ≤ 2 * (n+s) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by have := NeZero.ne n; omega))
  have hout := outputs_budget m (4 * 2 ^ width(n,s))
    (fun j => select src s (outControl n s m j)) (fun j => Nat.le_of_add_right_le
      (tree_budget _ (fun i => (outControl n s m j i).castAdd s) (source src s)))
  calc
    _ ≤ s * (8 * 2 ^ width(n,s) + 1) + m * (4 * 2 ^ width(n,s)) :=
      Nat.add_le_add (stages_budget src (control n s m) s) hout
    _ = (s+s+m) * (4 * 2 ^ width(n,s)) + s := by ring
    _ ≤ (s+s+m) * (4 * (2 * (n+s))) + s := by gcongr
    _ = _ := by ring

/-- **Quadratic simulation when arities are bounded by program length.** Consider circuits over
Boolean values whose only operation is two-input NAND. Suppose the simulated program has $s$
gates, $n>0$ input pins with $n≤2s$, and $m≤s$ outputs. For binary addresses of width
$1+\lfloor\log_2(n+s)\rfloor$, with destinations fixed by gate order, the corresponding
interpreter contains at most $72s^2+s$ gates. The count excludes input and output wires.

Source: Boaz Barak, *Introduction to Theoretical Computer Science* (6 December 2023),
Theorem 5.10, p. 196, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>.
This specialization does not assert the same bound for the book's assignment-triple format. -/
public theorem interpreter_size_quadratic {n s m : ℕ} [NeZero n] (hn : n ≤ 2 * s) (hm : m ≤ s) :
    (interpreter n s m).size ≤ 72 * s ^ 2 + s := by
  apply (interpreter_size n s m).trans
  have h := Nat.mul_le_mul (show s+s+m ≤ 3*s by omega) (show n+s ≤ 3*s by omega)
  calc
    _ = 8 * ((s+s+m) * (n+s)) + s := by ring
    _ ≤ 8 * ((3*s) * (3*s)) + s := by gcongr
    _ = _ := by ring

end Cslib.Circuits.BoundedNand
