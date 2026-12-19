/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Propositional.Defs
public import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# From decision circuits for prefix extension to one guessed witness circuit

For a fixed matrix, a candidate prefix can be extended with zero precisely when a decision
circuit for that restricted query says yes. Copy the decision circuit and negate its output
to choose the next witness bit. All previous choices remain wires in one straight-line circuit.
Only the final matrix evaluation is trusted: a guessed circuit need not implement this algorithm.
-/

@[expose] public section
namespace Cslib.Circuit.WitnessCode
open Cslib.Logic.PL

/-- **Operand of a straight-line NAND gate.**
A pin denotes a constant, an external input, or an absolute zero-based gate number. A reference
to a gate not yet computed reads false. Consequently even arbitrary certificate bits have a
total circuit semantics, and well-formed circuits retain their ordinary behavior.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The operand syntax is
defined here. -/
inductive Pin (A : Type) where
  | fixed (b : Bool)
  | input (a : A)
  | gate (j : ℕ)
  deriving DecidableEq
private abbrev Gates (A : Type) := List (Pin A × Pin A)
private def value {A} (x : A → Bool) (v : List Bool) : Pin A → Bool
  | .fixed b => b | .input a => x a | .gate i => v[i]?.getD false
private def exec {A} (x : A → Bool) : Gates A → List Bool → List Bool
  | [],v => v
  | (a,b)::rest,v => exec x rest (v ++ [!(value x v a && value x v b)])
private theorem exec_len {A} (x : A → Bool) (gs : Gates A) (v : List Bool) :
    (exec x gs v).length = v.length+gs.length := by
  induction gs generalizing v with | nil => simp [exec] | cons p gs ih => simp [exec,ih]; omega
private theorem exec_app {A} (x : A → Bool) (gs hs : Gates A) (v : List Bool) :
    exec x (gs++hs) v = exec x hs (exec x gs v) := by
  induction gs generalizing v with | nil => rfl | cons p gs ih => simp [exec,ih]
private def safe {A} (n : ℕ) : Pin A → Prop | .gate i => i < n | _ => True
private theorem value_append {A} (x : A → Bool) (v rest : List Bool) (a : Pin A)
    (h : safe v.length a) :
    value x (v++rest) a = value x v a := by
  cases a with
  | gate i => simp only [value,List.getElem?_append_left (show i < v.length from h)]
  | _ => rfl
private def rename {A B} (f : A → Pin B) (base : ℕ) : Pin A → Pin B
  | .fixed b => .fixed b | .input a => f a | .gate j => .gate (base+j)
private def relocate {A B} (f : A → Pin B) (base : ℕ) (g : Gates A) : Gates B :=
  g.map fun (a,b) => (rename f base a,rename f base b)
private theorem wire_eq {A B} (x : B → Bool) (f : A → Pin B) (v w : List Bool)
    (ok : ∀ a, safe v.length (f a)) (a : Pin A) :
    value x (v++w) (rename f v.length a) = value (fun i => value x v (f i)) w a := by
  cases a with
  | fixed => rfl
  | input i => exact value_append x v w _ (ok i)
  | gate j => simp [value,rename,List.getElem?_append_right]
private theorem copied {A B} (x : B → Bool) (f : A → Pin B) (v : List Bool) (g : Gates A)
    (ok : ∀ a, safe v.length (f a)) (w : List Bool) :
    exec x (relocate f v.length g) (v++w) = v ++ exec (fun i => value x v (f i)) g w := by
  induction g generalizing w with
  | nil => rfl
  | cons p g ih => rcases p with ⟨a,b⟩; simp only [relocate,List.map_cons,exec]
                   rw [wire_eq _ _ _ _ ok,wire_eq _ _ _ _ ok,List.append_assoc]; exact ih _

/-- **One-output prefix-extension decision circuit.**
A finite list of NAND pairs and a designated output pin. For the prefix tests below the external
alphabet has one port per universal input bit and one per witness position. A missing prefix
position is supplied as false; the stage number determines which positions are already fixed.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The one-output NAND
representation is chosen here. -/
structure Decision (A : Type) where
  gates : List (Pin A × Pin A)
  output : Pin A

/-- **Evaluate a decision circuit with specified input bits.**
Compute the gates in chronological order and read the output pin. The circuit need not have a
gate when the output is an input or constant. Each NAND reads only the current prefix of values.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The gate evaluation
semantics are defined here. -/
@[no_expose] def decideBit {A} (D : Decision A) (x : A → Bool) :=
  value x (exec x D.gates []) D.output
private def bits (w : List Bool) {n} (i : Fin n) := w[i.val]?.getD false
private def interp {n m} (x : Fin n → Bool) (v : List Bool) : Proposition (Fin n ⊕ Fin m) → Bool
  | .atom t => Sum.elim x (bits v) t
  | .falsum => false
  | .and p q => interp x v p && interp x v q
  | .or p q => interp x v p || interp x v q
  | .imp p q => !(interp x v p) || interp x v q

/-- **Prefix extension for a fixed propositional matrix.**
With universal row $x$, a prefix $p$ extends when some suffix completes it to exactly $m$
witness bits making the matrix true. The left atom tag reads the universal row and the right
tag reads the existential row. No uniformity assumption on length-indexed circuits is implicit.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The concrete prefix-
extension predicate used for the construction is defined here. -/
@[no_expose] def Extends {n m} (p : Proposition (Fin n ⊕ Fin m)) (x : Fin n → Bool)
    (w : List Bool) :=
  ∃ z : List Bool, (w++z).length = m ∧ interp x (w++z) p = true
private theorem split_ext {n m} (p : Proposition (Fin n ⊕ Fin m)) (x : Fin n → Bool) (s : List Bool)
    (h : s.length < m) : Extends p x s ↔ Extends p x (s++[false]) ∨ Extends p x (s++[true]) := by
  constructor
  · rintro ⟨z,sz,ok⟩; cases z with
    | nil => simp at sz; omega
    | cons b z => cases b <;> simp only [Extends,List.append_assoc,List.cons_append,List.nil_append]
                  exacts [Or.inl ⟨z,sz,ok⟩,Or.inr ⟨z,sz,ok⟩]
  · rintro (⟨z,sz,ok⟩ | ⟨z,sz,ok⟩) <;>
      simp only [List.append_assoc,List.cons_append,List.nil_append] at *
    exacts [⟨false::z,sz,ok⟩,⟨true::z,sz,ok⟩]

/-- **Circuit hypothesis for the zero-extension queries.**
For every stage $i<m$, valuation $x$ and prefix of length $i$, the supplied decision circuit
says true precisely when adding zero leaves a satisfying completion. Its other witness ports
receive zero. This assumes circuits deciding the restricted queries, not a circuit computing
an entire satisfying row. The family may depend on the fixed matrix.

Source: explicit decision premise for the search step of Arora–Barak, 8 January 2007 joint
draft, §6.2, Theorem 6.13 proof, eqs. (2)–(3), pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>. We do not derive this premise from NP
containment or assume the conclusion of the general collapse theorem. -/
@[no_expose] def DecidesZero {n m} (p : Proposition (Fin n ⊕ Fin m))
    (D : ℕ → Decision (Fin n ⊕ Fin m)) := ∀ i < m, ∀ x s, s.length = i →
      (decideBit (D i) (Sum.elim x (bits s)) = true ↔ Extends p x (s++[false]))

private abbrev Builder (n : ℕ) := Gates (Fin n) × List (Pin (Fin n))
private def bindPins {n m} (outs : List (Pin (Fin n))) : Fin n ⊕ Fin m → Pin (Fin n) :=
  Sum.elim Pin.input fun j => outs[j.val]?.getD (.fixed false)
private def stage {n m} (D : Decision (Fin n ⊕ Fin m)) (s : Builder n) : Builder n :=
  let sub := bindPins s.2
  let p := rename sub s.1.length D.output
  (s.1 ++ (relocate sub s.1.length D.gates ++ [(p,p)]),s.2 ++ [.gate (s.1.length+D.gates.length)])
private def build {n m} (D : ℕ → Decision (Fin n ⊕ Fin m)) : ℕ → Builder n
  | 0 => ([],[]) | i+1 => stage (D i) (build D i)
private def view {n} (s : Builder n) (x : Fin n → Bool) := s.2.map (value x (exec x s.1 []))
private def valid {n} (s : Builder n) := ∀ p ∈ s.2, safe s.1.length p
private theorem stage_size {n m} (D : Decision (Fin n ⊕ Fin m)) (s : Builder n) :
    (stage D s).1.length = s.1.length+D.gates.length+1 ∧ (stage D s).2.length = s.2.length+1 := by
  simp [stage,relocate]; omega
private theorem stage_valid {n m} (D : Decision (Fin n ⊕ Fin m)) (s : Builder n) (h : valid s) :
    valid (stage D s) := by
  intro p hp; simp only [stage,List.mem_append,List.mem_singleton] at hp
  rw [(stage_size D s).1]; rcases hp with hp | rfl
  · have prev := h p hp; cases p <;> simp_all [safe]; omega
  · change _ < _; omega
private theorem stage_view {n m} (D : Decision (Fin n ⊕ Fin m)) (s : Builder n) (x : Fin n → Bool)
    (h : valid s) :
    view (stage D s) x = view s x ++ [!(decideBit D (Sum.elim x (bits (view s x))))] := by
  let v := exec x s.1 []
  have len : v.length = s.1.length := by simp [v,exec_len]
  let sub : Fin n ⊕ Fin m → Pin (Fin n) := bindPins s.2
  have ok (a) : safe v.length (sub a) := by
    rcases a with a | i
    · trivial
    · rw [len]; change safe _ (s.2[i.val]?.getD _); cases eq : s.2[i.val]? with
      | none => trivial
      | some p => exact h p (List.mem_of_getElem? eq)
  have fed : (fun a => value x v (sub a)) = Sum.elim x (bits (view s x)) := by
    funext a; rcases a with a | i
    · rfl
    · simp only [sub,bindPins,Sum.elim_inr,view,bits,List.getElem?_map]; cases s.2[i.val]? <;> rfl
  let u := exec (Sum.elim x (bits (view s x))) D.gates []
  have lenU : u.length = D.gates.length := by simp [u,exec_len]
  have cp := copied x sub v D.gates ok []
  simp only [List.append_nil,fed] at cp
  have pinEq := wire_eq x sub v u ok D.output
  rw [fed] at pinEq
  let b := !(decideBit D (Sum.elim x (bits (view s x))))
  have pin : (!(value x (v++u) (rename sub v.length D.output) &&
      value x (v++u) (rename sub v.length D.output))) = b := by
    rw [pinEq]; simp [b,decideBit,u]
  have traceEq : exec x (stage D s).1 [] = v ++ (u ++ [b]) := by
    change exec x (s.1 ++ (relocate sub s.1.length D.gates ++ _)) [] = _
    rw [exec_app,exec_app]; change exec x [_] (exec x (relocate sub s.1.length D.gates) v) = _
    rw [←len,cp]; change (v++u) ++ [!(value x (v++u) (rename sub v.length D.output) &&
      value x (v++u) (rename sub v.length D.output))] = _; rw [pin,List.append_assoc]
  unfold view; rw [traceEq]; change (s.2 ++ [Pin.gate (s.1.length+D.gates.length)]).map _ = _
  rw [List.map_append]
  apply congrArg₂ List.append
  · apply List.map_congr_left; intro a ha; exact value_append x v _ a (by rw [len]; exact h a ha)
  · apply congrArg (fun b : Bool => [b])
    change ((v++(u++[b]))[s.1.length+D.gates.length]?.getD false) = b
    rw [←len,←lenU]; simp
private theorem build_props {n m} (D : ℕ → Decision (Fin n ⊕ Fin m)) (i : ℕ) :
    valid (build D i) ∧ (build D i).2.length = i := by
  induction i with
  | zero =>
    constructor
    · intro p hp; cases hp
    · rfl
  | succ i ih => exact ⟨stage_valid _ _ ih.1,((stage_size ..).2).trans (by rw [ih.2])⟩
private theorem greedy {n m} (D : ℕ → Decision (Fin n ⊕ Fin m)) (p : Proposition (Fin n ⊕ Fin m))
    (hyp : DecidesZero p D) (x : Fin n → Bool) (ex : Extends p x []) (i : ℕ) (le : i ≤ m) :
    Extends p x (view (build D i) x) := by
  induction i with
  | zero => exact ex
  | succ i ih =>
    let s := build D i
    have len : (view s x).length = i := by simp [s,view,(build_props D i).2]
    have h := hyp i (by omega) x (view s x) len
    change Extends p x (view (stage (D i) s) x); rw [stage_view _ _ _ (build_props D i).1]
    cases b : decideBit (D i) (Sum.elim x (bits (view s x))) with
    | true => exact h.mp b
    | false => rcases (split_ext p x (view s x) (by omega)).mp (ih (by omega)) with ok | ok
               · rw [←h,b] at ok; contradiction
               · exact ok

/-- **A single witness circuit compiled from decision stages.**
Copy the $m$ prefix circuits in order, linking each prefix port to the already generated choice
bit. Add one NAND gate with identical operands after each copy to negate its decision. The
result is an ordinary acyclic NAND program on the universal input alone with $m$ output pins.

Source: constructive decision-to-witness step of Arora–Barak, joint 8 January 2007 draft,
§6.2, proof of Theorem 6.13, p. 106, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The explicit gate count includes one inverter per bit. -/
@[no_expose] def synthesize {n m} (D : ℕ → Decision (Fin n ⊕ Fin m)) :
    List (Pin (Fin n) × Pin (Fin n)) × List (Pin (Fin n)) := build D m

/-- **Evaluate the designated outputs of a multi-output NAND circuit.**
Compute its shared gate list once on the supplied input and read the named output pins in order.
Unused or not-yet-defined gate values default to false, including out-of-range output pins.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The evaluator for the
designated witness wires is defined here. -/
@[no_expose] def outputs {n} (s : List (Pin (Fin n) × Pin (Fin n)) × List (Pin (Fin n)))
    (x : Fin n → Bool) : List Bool := view s x

/-- **The compiled outputs form a satisfying witness whenever one exists.**
If every zero-extension circuit is correct, the single resulting network works for every
universal input: whenever a satisfying $m$-bit witness exists, its output bits satisfy the
matrix. With at most $g$ NAND gates per decision stage, the construction needs at most
$m(g+1)$ gates and has exactly $m$ designated outputs.

Source: Arora–Barak, joint 8 January 2007 web draft, §6.2, Theorem 6.13 proof, p. 106,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The prefix decision circuits are the
hypothesis; the witness-output circuit and its size bound are conclusions. -/
theorem synthesis_correct {n m} (D : ℕ → Decision (Fin n ⊕ Fin m)) (p : Proposition (Fin n ⊕ Fin m))
    (hyp : DecidesZero p D) (g : ℕ) (sz : ∀ i < m, (D i).gates.length ≤ g) :
    (synthesize D).1.length ≤ m*(g+1) ∧ (synthesize D).2.length = m ∧
    ∀ x, Extends p x [] → Extends p x (outputs (synthesize D) x) := by
  have bound (i : ℕ) (hi : i ≤ m) : (build D i).1.length ≤ i*(g+1) := by
    induction i with
    | zero => simp [build]
    | succ i ih =>
      rw [build,(stage_size ..).1,Nat.succ_mul]
      have := sz i (by omega); have := ih (by omega); omega
  exact ⟨bound m le_rfl,(build_props D m).2,fun x ex => greedy D p hyp x ex m le_rfl⟩

-- Bit format: a unary gate count, then one fixed-width selector row per gate operand and
-- output pin. Noncanonical rows use their last marked column; unmarked rows select false.
private def number {n} (s : ℕ) : Pin (Fin n) → ℕ
  | .fixed b => b.toNat | .input i => 2+i.val | .gate j => if j < s then 2+n+j else 0
private def unpin (n z : ℕ) : Pin (Fin n) :=
  if z < 2 then .fixed (z == 1) else if h : z-2 < n then .input ⟨z-2,h⟩ else .gate (z-2-n)
private theorem pin_bound {n} (s : ℕ) (p : Pin (Fin n)) : number s p < 2+n+s := by
  cases p with
  | fixed b => cases b <;> simp [number]; omega
  | input i => simp [number]; omega
  | gate j => dsimp only [number]; split_ifs <;> omega
private def clip {A} (s : ℕ) : Pin A → Pin A
  | .gate j => if j < s then .gate j else .fixed false
  | p => p
private theorem unpin_id {n} (s : ℕ) (p : Pin (Fin n)) : unpin n (number s p) = clip s p := by
  cases p with
  | fixed b => cases b <;> rfl
  | input i => simp [unpin,number,clip,show ¬2+i.val < 2 by omega,i.isLt]
  | gate j => by_cases h : j < s <;>
      simp [unpin,number,clip,h,show ¬2+n+j < 2 by omega,show 2+n+j-2 = n+j by omega]
private def pick (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0 | j+1 => if f j then j else pick f j
private theorem picked {f : ℕ → Bool} {j P : ℕ} (h : j < P)
    (e : ∀ i < P, f i = (i == j)) : pick f P = j := by
  induction P with
  | zero => omega
  | succ P ih => rw [pick,e P (by omega)]; by_cases eq : P = j
                 · simp [eq]
                 · simp [eq,ih (by omega) (fun i hi => e i (by omega))]
private def rowBits (P : ℕ) (f : ℕ → ℕ) (R : ℕ) : List Bool :=
  List.ofFn fun i : Fin (R*P) => (i.val%P == f (i.val/P))
private def getRow (n s : ℕ) (data : List Bool) (r : ℕ) : Pin (Fin n) :=
  let P := 2+n+s
  unpin n (pick (fun i => data[r*P+i]?.getD false) P)
private theorem row_ok (n s R r : ℕ) (f : ℕ → Pin (Fin n)) (hr : r < R) :
    getRow n s (rowBits (2+n+s) (fun j => number s (f j)) R) r = clip s (f r) := by
  let P := 2+n+s; let j := number s (f r)
  have hp : 0 < P := by dsimp [P]; omega
  have eq (i : ℕ) (hi : i < P) :
      ((rowBits P (fun k => number s (f k)) R)[r*P+i]?.getD false) = (i == j) := by
    have le := Nat.mul_le_mul_right P (show r+1 ≤ R from hr); rw [Nat.succ_mul] at le
    have bound : r*P+i < R*P := by omega
    simp only [rowBits,List.getElem?_ofFn,show r*P+i < R*P from bound,↓reduceDIte,Option.getD_some]
    rw [Nat.add_comm (r*P),Nat.mul_comm r P,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hi,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  exact (congrArg (unpin n) (picked (pin_bound s (f r)) eq)).trans (unpin_id ..)
private def encRow {n} (s : Builder n) (i : ℕ) : Pin (Fin n) :=
  let k := s.1.length
  if i < k then (s.1[i]?.getD (.fixed false,.fixed false)).1
  else if i < 2*k then (s.1[i-k]?.getD (.fixed false,.fixed false)).2
  else s.2[i-2*k]?.getD (.fixed false)
private def body {n} (s : Builder n) :=
  rowBits (2+n+s.1.length) (fun r => number s.1.length (encRow s r))
    (2*s.1.length+s.2.length)
private def unpack (n k m : ℕ) (data : List Bool) : Builder n :=
  (List.ofFn fun i : Fin k => (getRow n k data i.val,getRow n k data (k+i.val)),
   List.ofFn fun i : Fin m => getRow n k data (2*k+i.val))
private def clipped {n} (s : Builder n) : Builder n :=
  (s.1.map (fun (a,b) => (clip s.1.length a,clip s.1.length b)),s.2.map (clip s.1.length))
private theorem unpacked {n} (s : Builder n) :
    unpack n s.1.length s.2.length (body s) = clipped s := by
  obtain ⟨gs,os⟩ := s; apply Prod.ext
  · apply List.ext_getElem
    · simp [unpack,clipped]
    · intro i hi hj; have h : i < gs.length := by simpa [clipped] using hj
      simp only [unpack,List.getElem_ofFn,clipped,List.getElem_map,body]
      rw [row_ok _ _ _ _ _ (by omega),row_ok _ _ _ _ _ (by omega)]
      simp [encRow,h,show ¬gs.length+i < gs.length by omega,show gs.length+i < 2*gs.length by omega]
  · apply List.ext_getElem
    · simp [unpack,clipped]
    · intro i hi hj; have h : i < os.length := by simpa [clipped] using hj
      simp only [unpack,List.getElem_ofFn,clipped,List.getElem_map,body]
      rw [row_ok _ _ _ _ _ (by omega)]
      simp [encRow,h,show ¬2*gs.length+i < gs.length by omega,
        show ¬2*gs.length+i < 2*gs.length by omega]
private theorem clipped_val {n} (k : ℕ) (x : Fin n → Bool) (v : List Bool) (le : v.length ≤ k)
    (a : Pin (Fin n)) : value x v (clip k a) = value x v a := by
  cases a with
  | gate j =>
    by_cases h : j < k
    · simp [clip,h]
    · simp [clip,h,value,List.getElem?_eq_none (show v.length ≤ j by omega)]
  | _ => rfl
private theorem clipped_outputs {n} (s : Builder n) (x : Fin n → Bool) :
    view (clipped s) x = view s x := by
  have aux (k : ℕ) (gs : Gates (Fin n)) (v : List Bool) (le : v.length+gs.length ≤ k) :
      exec x (gs.map fun (a,b) => (clip k a,clip k b)) v = exec x gs v := by
    induction gs generalizing v with
    | nil => rfl
    | cons p gs ih =>
      rcases p with ⟨a,b⟩; simp only [List.map_cons,exec]; simp only [List.length_cons] at le
      rw [clipped_val _ _ _ (by omega),clipped_val _ _ _ (by omega)]; apply ih; simp; omega
  simp only [view,clipped,aux s.1.length s.1 [] (by simp),List.map_map]; apply List.map_congr_left
  intro a _; exact clipped_val s.1.length x (exec x s.1 []) (by simp [exec_len]) a
private def header : List Bool → ℕ × List Bool
  | [] => (0,[]) | false::rest => (0,rest) | true::rest => let p := header rest; (p.1+1,p.2)
private theorem header_ok (k : ℕ) (s : List Bool) :
    header (List.replicate k true ++ false::s) = (k,s) := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ,header,ih]

/-- **Serialize a shared NAND circuit with designated witness outputs.**
Write the gate count in terminated unary, then one selector row for each first operand, second
operand and output in order. A row has one column for each constant, input or gate. The code is
independent of the input valuation. Out-of-range gate pins encode constant zero.

Source: explicit circuit certificate for Arora–Barak, 8 January 2007 joint draft, §6.2,
Theorem 6.13 proof, eq. (3), pp. 106–107, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The draft gives a quadratic bit allowance; the exact size here is for this selector format. -/
@[no_expose] def encode {n} (s : List (Pin (Fin n) × Pin (Fin n)) × List (Pin (Fin n))) :=
  List.replicate s.1.length true ++ false :: body s

/-- **Check a proposed circuit as a universally valid witness generator.**
Parse a unary count $s$ not exceeding the supplied cap, require the remaining word to contain
exactly $(2s+m)(2+n+s)$ selector bits, compute all $m$ output bits on the given $n$-bit input,
and evaluate the fixed matrix. A noncanonical selector denotes its last marked column, or false
when unmarked; this can never yield a false positive on an input with no satisfying witness.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The binary format and
checker are specified here. -/
@[no_expose] def checkCode {n m} (p : Proposition (Fin n ⊕ Fin m)) (cap : ℕ)
    (data : List Bool) (x : Fin n → Bool) : Bool :=
  let z := header data
  if z.1 ≤ cap ∧ z.2.length = (2*z.1+m)*(2+n+z.1) then interp x (view (unpack n z.1 m z.2) x) p
  else false

/-- **Checking a serialized circuit tests its actual output row.**
For any candidate network on $n$ inputs with $s$ gates and $m$ output pins, its description
has exactly $s+1+(2s+m)(2+n+s)$ bits. If the cap includes $s$, the checker passes on $x$
exactly when the circuit's outputs form a satisfying witness. The code can be reused on all
valuations. This statement does not require the circuit to have been built by prefix search.

Source: explicit description and verification step for Arora–Barak, joint 8 January 2007 draft,
§6.2, proof of Theorem 6.13, eq. (3), pp. 106–107, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This format keeps both the input and output widths in the size count. -/
theorem code_correct {n m} (s : List (Pin (Fin n) × Pin (Fin n)) × List (Pin (Fin n)))
    (p : Proposition (Fin n ⊕ Fin m)) (x : Fin n → Bool) (cap : ℕ)
    (ok : s.1.length ≤ cap) (len : s.2.length = m) :
    (encode s).length = s.1.length+1+(2*s.1.length+m)*(2+n+s.1.length) ∧
      (checkCode p cap (encode s) x = true ↔ Extends p x (outputs s x)) := by
  have eq := unpacked s; rw [len] at eq
  have bl : (body s).length = (2*s.1.length+m)*(2+n+s.1.length) := by simp [body,rowBits,len]
  constructor
  · simp [encode,bl]; omega
  · simp only [checkCode,encode,header_ok,ite_eq_left (And.intro ok bl),eq,clipped_outputs]
    change interp x (view s x) p = true ↔ Extends p x (view s x)
    have sz : (view s x).length = m := by simp [view,len]
    constructor
    · intro yes; exact ⟨[],by simpa,by simpa⟩
    · rintro ⟨z,h,v⟩; rw [List.length_append,sz] at h
      have empty : z = [] := List.length_eq_zero_iff.mp (by omega); simpa [empty] using v

/-- **No candidate circuit can fake a witness that does not exist.**
On a fixed universal input, passing the binary checker implies that a satisfying existential
row of exactly the matrix's witness width exists. The guessed description can be arbitrary:
no circuit-size hypothesis, prefix oracle correctness or honest generation is needed for soundness.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The checker soundness
statement here concerns decoded circuit descriptions. -/
theorem checker_sound {n m} (p : Proposition (Fin n ⊕ Fin m)) (cap : ℕ)
    (data : List Bool) (x : Fin n → Bool) (pass : checkCode p cap data x = true) :
    Extends p x [] := by
  unfold checkCode at pass; dsimp only at pass; split_ifs at pass
  exact ⟨view (unpack n (header data).1 m (header data).2) x,by simp [view,unpack],pass⟩

/-- **Bounded quantified interchange by guessing actual circuit bits.**
Assume the zero-extension queries for the fixed propositional matrix have correct decision
circuits of at most $g$ gates per stage. Then every universal input has a satisfying witness
iff there is one bounded circuit description accepted on every universal input. With
$S=m(g+1)$, the description needs at most $S+1+(2S+m)(2+n+S)$ bits. Soundness of any guessed
code requires no decision-circuit hypothesis; completeness constructs a single code for all
inputs, not a new circuit after each input is revealed.

Source: Arora–Barak, joint 8 January 2007 web draft, §6.2, proof of Theorem 6.13, eqs. (2)–(3),
pp. 106–107, <https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the displayed
witness-circuit step under explicit prefix-decision assumptions, not the full class collapse. -/
theorem quantified_interchange {n m} (p : Proposition (Fin n ⊕ Fin m))
    (D : ℕ → Decision (Fin n ⊕ Fin m)) (hyp : DecidesZero p D) (g : ℕ)
    (sz : ∀ i < m, (D i).gates.length ≤ g) :
    let S := m*(g+1)
    (∀ x, Extends p x []) ↔ ∃ data : List Bool, data.length ≤ S+1+(2*S+m)*(2+n+S) ∧
      ∀ x, checkCode p S data x = true := by
  let s := synthesize D
  let S := m*(g+1)
  obtain ⟨size,olen,correct⟩ := synthesis_correct D p hyp g sz
  change s.1.length ≤ S at size; change s.2.length = m at olen
  change (∀ x, Extends p x []) ↔ ∃ data : List Bool, data.length ≤ S+1+(2*S+m)*(2+n+S) ∧
    ∀ x, checkCode p S data x = true
  constructor
  · intro all; refine ⟨encode s,?_,fun x => ?_⟩
    · simp only [encode,body,rowBits,List.length_append,List.length_replicate,List.length_cons,
        List.length_ofFn]
      rw [olen]; have bd := Nat.mul_le_mul (show 2*s.1.length+m ≤ 2*S+m by omega)
        (show 2+n+s.1.length ≤ 2+n+S by omega); omega
    · exact ((code_correct s p x S size olen).2).mpr (correct x (all x))
  · rintro ⟨data,_,all⟩ x; exact checker_sound p S data x (all x)

/-- **Check a fixed-width circuit certificate with ignored trailing padding.**
Read its terminated gate-count header, compute the corresponding matrix and output-selector
length, and check precisely that prefix. Reject a missing terminator. The remainder can be
filled with zeroes so that all guesses have one length fixed before the universal choice.

Source: Arora and Barak, joint 8 January 2007 draft, §6.2, proof of Theorem 6.13, pp. 106–107,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source represents the witness-producing function by a circuit. The fixed-width padding
and its handling by the checker are specified here. -/
@[no_expose] def paddedCheck {n m} (p : Proposition (Fin n ⊕ Fin m)) (cap : ℕ)
    (data : List Bool) (x : Fin n → Bool) : Bool :=
  let s := (header data).1
  data.contains false && checkCode p cap (data.take (s+1+(2*s+m)*(2+n+s))) x
private theorem padded_ok {n m} (p : Proposition (Fin n ⊕ Fin m)) (cap : ℕ) (s : Builder n)
    (ok : s.1.length ≤ cap) (len : s.2.length = m) (padding : List Bool) (x : Fin n → Bool) :
    paddedCheck p cap (encode s ++ padding) x = checkCode p cap (encode s) x := by
  have ⟨size,_⟩ := code_correct s p x cap ok len
  have hdr : (header (encode s ++ padding)).1 = s.1.length := by
    simp [encode,List.append_assoc,header_ok]
  have term : (encode s ++ padding).contains false = true := by simp [encode]
  simp only [paddedCheck,hdr,term,Bool.true_and,←size,List.take_left]

/-- **One circuit word of predetermined length works for every universal input.**
Under the prefix-decision hypothesis with $g$ gates per stage, let $S=m(g+1)$ and set
$L=S+1+(2S+m)(2+n+S)$. Every input has a satisfying witness exactly when a *single* $L$-bit
word passes the circuit checker at every input. Unused bits after the encoded outputs need not
be stored in the synthesized gate list. The case of no witness variables is included.

Source: Arora–Barak, joint 8 January 2007 draft, §6.2, Theorem 6.13 proof, eqs. (2)–(3),
pp. 106–107, <https://theory.cs.princeton.edu/complexity/book.pdf>. The draft gives a coarse
quadratic code length; the exact chosen length here follows from the explicit selector layout. -/
theorem fixed_interchange {n m} (p : Proposition (Fin n ⊕ Fin m)) (D : ℕ → Decision (Fin n ⊕ Fin m))
    (hyp : DecidesZero p D) (g : ℕ) (sz : ∀ i < m, (D i).gates.length ≤ g) :
    let S := m*(g+1)
    (∀ x, Extends p x []) ↔ ∃ word : List Bool, word.length = S+1+(2*S+m)*(2+n+S) ∧
      ∀ x, paddedCheck p S word x = true := by
  let s := synthesize D; let S := m*(g+1); let L := S+1+(2*S+m)*(2+n+S)
  obtain ⟨size,len,correct⟩ := synthesis_correct D p hyp g sz
  change s.1.length ≤ S at size; change s.2.length = m at len
  constructor
  · intro yes; let pad := List.replicate (L-(encode s).length) false
    have eq := (code_correct s p (fun _ => false) S size len).1
    have bd := Nat.mul_le_mul (show 2*s.1.length+m ≤ 2*S+m by omega)
        (show 2+n+s.1.length ≤ 2+n+S by omega)
    have le : (encode s).length ≤ L := by dsimp only [L]; omega
    refine ⟨encode s ++ pad,?_,fun x => ?_⟩
    · change _ = L; simp only [List.length_append,pad,List.length_replicate]; omega
    · rw [padded_ok p _ s size len]
      exact ((code_correct s p x S size len).2).mpr (correct x (yes x))
  · rintro ⟨w,_,all⟩ x; have pass := all x
    simp only [paddedCheck,Bool.and_eq_true] at pass
    exact checker_sound p _ _ x pass.2

end Cslib.Circuit.WitnessCode
