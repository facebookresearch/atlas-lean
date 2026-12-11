/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Wiring an oblivious computation by its previous tape visits

At each tick reuse the same finite block of NAND gates. A control input comes from the previous
block; a tape input comes from a *write port* of the latest earlier block visiting that cell,
not from the value that block read. A cell not previously visited supplies a blank zero bit.
The source semantics below instead updates physical memories and reads them by position.
-/

@[expose] public section
namespace Cslib.Circuit.LastVisit

/-- **External ports of one local transition block.**
With $h$ control bits and $k$ work tapes, a gate can read a constant, a control bit, the current
read-only input bit or the bit under an individual work head. The block has separate output
ports for new control and each tape write. Work cells start at zero.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The finite port
representation is defined here. -/
inductive Port (h k : ℕ) where
  | constant (b : Bool)
  | control (i : Fin h)
  | input
  | tape (i : Fin k)
  deriving DecidableEq

/-- **A fixed NAND network for one scheduled machine transition.**
Of the $g$ two-input gates each operand is an external port or an earlier gate index. A local
reference not earlier than its consumer reads zero; hence the network is total and acyclic even
without a well-formedness promise. Choose a gate for each control and work-write output and an
initial value for each control bit. The same network is used at every time and input length.

Source: explicit Boolean blocks for Arora–Barak, 8 January 2007 joint draft, §6.1, proof of
Theorem 6.7, p. 105, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses
a constant-size circuit for its finite state/symbol update; here that circuit is supplied. -/
structure Block (h k g : ℕ) where
  initial : Fin h → Bool
  operand : Fin g → Bool → Port h k ⊕ Fin g
  stateOut : Fin h → Fin g
  writeOut : Fin k → Fin g

/-- **A wire of the time-expanded Boolean circuit.**
A wire denotes a constant bit, an input bit by address (out of range reads zero), or an output
of a NAND gate identified by its block time and its index within that block. These identifiers
do not depend on the input valuation.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The address
type for the wires is defined here. -/
inductive Wire (g : ℕ) where
  | constant (b : Bool)
  | input (i : ℕ)
  | gate (time : ℕ) (i : Fin g)
  deriving DecidableEq

private def scan (p : ℕ → ℕ) (a : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none,0)
  | t+1 => if p t = a then (some t,1) else let z := scan p a t; (z.1,z.2+1)
private theorem scan_ok (p : ℕ → ℕ) (a t : ℕ) :
    (∀ j, (scan p a t).1 = some j ↔ j < t ∧ p j = a ∧ ∀ l, j < l → l < t → p l ≠ a) ∧
    ((scan p a t).1 = none ↔ ∀ l < t, p l ≠ a) ∧ (scan p a t).2 ≤ t := by
  induction t with
  | zero => simp [scan]
  | succ t ih => by_cases e : p t = a <;> simp only [scan,e,↓reduceIte] <;> grind

variable {h k g : ℕ} (B : Block h k g) (inputPos : ℕ → ℕ) (pos : Fin k → ℕ → ℕ)
private def previousState (t : ℕ) (i : Fin h) : Wire g := match t with
  | 0 => .constant (B.initial i) | j+1 => .gate j (B.stateOut i)
-- The actual operand query needs no log of unsuccessful visits; recurse in tail position.
private def seek (p : ℕ → ℕ) (a : ℕ) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if p t = a then some t else seek p a t
private theorem seek_eq (p : ℕ → ℕ) (a t : ℕ) : seek p a t = (scan p a t).1 := by
  induction t with
  | zero => rfl
  | succ t ih => by_cases h : p t = a <;> simp [seek,scan,h,ih]
private def previousWrite (t : ℕ) (i : Fin k) (a : ℕ) : Wire g :=
  match seek (pos i) a t with | none => .constant false | some j => .gate j (B.writeOut i)
private def selectPort (t : ℕ) : Port h k → Wire g
  | .constant b => .constant b | .control i => previousState B t i | .input => .input (inputPos t)
  | .tape i => previousWrite B pos t i (pos i t)

/-- **Address-directory query for one operand of one NAND gate.**
Given time $t$, a local gate and its operand side, select the indicated external port or local
wire. A tape read looks backwards along that tape's supplied schedule until the last matching
address; first visits return zero. For a control bit at time zero use its initial value. The
schedules are fixed for each input length; the valuation itself is never consulted.

Source: Arora–Barak, 8 January 2007 joint draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the earlier-visit wiring
in the snapshot proof, with a separate input source and an explicit gate per local NAND. -/
@[no_expose] def operandAt (t : ℕ) (i : Fin g) (side : Bool) : Wire g := match B.operand i side with
  | .inl p => selectPort B inputPos pos t p
  | .inr j => if j.val < i.val then .gate t j else .constant false
private abbrev History (g : ℕ) := ℕ → Fin g → Bool
private def external {g} (x : List Bool) (hist : History g) : Wire g → Bool
  | .constant b => b | .input a => x[a]?.getD false | .gate t i => hist t i
private def gates {g} (pins : Fin g → Bool → (Fin g → Bool) → Bool) : ℕ → Fin g → Bool
  | 0 => fun _ => false
  | i+1 => let prev := gates pins i
           if hi : i < g then
             Function.update prev ⟨i,hi⟩ (!(pins ⟨i,hi⟩ false prev && pins ⟨i,hi⟩ true prev))
           else prev
private theorem gates_congr {g} (a b : Fin g → Bool → (Fin g → Bool) → Bool)
    (eq : ∀ i side mem, a i side mem = b i side mem) : gates a g = gates b g := by
  have ha : a = b := by funext i side mem; exact eq ..
  rw [ha]
private def localBlock (feed : Port h k → Bool) : Fin g → Bool := gates (fun i side v =>
  match B.operand i side with
  | .inl p => feed p
  | .inr j => if j.val < i.val then v j else false) g
private abbrev State (h k : ℕ) := (Fin h → Bool) × (Fin k → ℕ → Bool)
private def observe (x : List Bool) (t : ℕ) (s : State h k) : Port h k → Bool
  | .constant b => b | .control i => s.1 i | .input => x[inputPos t]?.getD false
  | .tape i => s.2 i (pos i t)
private def source (x : List Bool) : ℕ → State h k
  | 0 => (B.initial,fun _ _ => false)
  | t+1 => let old := source x t
           let out := localBlock B (observe inputPos pos x t old)
           (fun i => out (B.stateOut i),
            fun i => Function.update (old.2 i) (pos i t) (out (B.writeOut i)))
private def circuitBlock (x : List Bool) (hist : History g) (t : ℕ) : Fin g → Bool :=
  gates (fun i side mem => match operandAt B inputPos pos t i side with
    | .gate j u => if j = t then mem u else hist j u
    | .constant b => b | .input a => x[a]?.getD false) g
private def history (x : List Bool) : ℕ → History g
  | 0 => fun _ _ => false
  | t+1 => let v := history x t; Function.update v t (circuitBlock B inputPos pos x v t)
private def snapshot (x : List Bool) (t : ℕ) (hist : History g) : State h k :=
  (fun i => external x hist (previousState B t i),
   fun i a => external x hist (previousWrite B pos t i a))
private theorem before (t : ℕ) (p : Port h k) {j : ℕ} {i : Fin g}
    (e : selectPort B inputPos pos t p = .gate j i) : j < t := by
  cases p with
  | input | constant => simp [selectPort] at e
  | control i => cases t <;> simp_all [selectPort,previousState]
  | tape k =>
    unfold selectPort previousWrite at e; simp only [seek_eq] at e
    cases h : (scan (pos k) (pos k t) t).1 with
    | none => simp [h] at e
    | some u =>
      have ee : Wire.gate u (B.writeOut k) = Wire.gate j i := by simpa only [h] using e
      obtain ⟨rfl,_⟩ := Wire.gate.inj ee
      exact (((scan_ok _ _ _).1 u).mp h).1

private theorem block_ok (x : List Bool) (t : ℕ) (hist : History g) :
    circuitBlock B inputPos pos x hist t =
      localBlock B (observe inputPos pos x t (snapshot B pos x t hist)) := by
  apply gates_congr; intro i side mem
  cases e : B.operand i side with
  | inl p =>
    have ext : external x hist (selectPort B inputPos pos t p) =
        observe inputPos pos x t (snapshot B pos x t hist) p := by cases p <;> rfl
    simp only [operandAt,e]; rw [←ext]; cases hw : selectPort B inputPos pos t p with
    | constant | input => rfl
    | gate j u => have lt := before B inputPos pos t p hw; simp [external,lt.ne]
  | inr u => by_cases lt : u.val < i.val <;> simp [operandAt,e,lt]
private theorem correct (x : List Bool) (t : ℕ) :
    snapshot B pos x t (history B inputPos pos x t) = source B inputPos pos x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let old := history B inputPos pos x t
    let out := circuitBlock B inputPos pos x old t
    have localEq : out = localBlock B (observe inputPos pos x t (source B inputPos pos x t)) := by
      rw [←ih]; exact block_ok ..
    apply Prod.ext
    · funext i; change Function.update old t out t (B.stateOut i) = _
      rw [Function.update_self]; exact congrFun localEq _
    · funext i a; by_cases ha : pos i t = a
      · subst a; simp only [source,Function.update_self]
        change external x (Function.update old t out) (previousWrite B pos (t+1) i (pos i t)) = _
        simp [previousWrite,seek,external,localEq]
      · have prev := congrFun (congrFun (congrArg Prod.snd ih) i) a
        change external x old (previousWrite B pos t i a) =
          (source B inputPos pos x t).2 i a at prev
        change external x (Function.update old t out) (previousWrite B pos (t+1) i a) = _
        simp only [source,Function.update_of_ne (Ne.symm ha)]
        rw [←prev]; simp only [previousWrite,seek,ha,ite_false,seek_eq]
        cases eq : (scan (pos i) a t).1 with
        | none => rfl
        | some j =>
          have lt := (((scan_ok _ _ _).1 j).mp eq).1; simp [external,Function.update_of_ne lt.ne]

/-- **Output pin of the compiled snapshot circuit.**
Read the gate for one designated control bit at the end of the chosen horizon, or its initial
constant at horizon zero. Circuit evaluation uses the input word and previously computed NAND
values, with no access to physical work cells.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The output-pin
convention is defined here. -/
@[no_expose] def circuitOutput (x : List Bool) (T : ℕ) (i : Fin h) : Bool :=
  external x (history B inputPos pos x T) (previousState B T i)

/-- **Read a physical control bit at the horizon.**
Start the control at its specified value and all work cells at zero. At each tick apply the
local NAND block to the control, input bit and currently scanned work cells, then simultaneously
write the new work bits and change control. The given schedules supply the cell addresses.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The physical
state semantics are given here for comparison with the compiled circuit. -/
@[no_expose] def physicalOutput (x : List Bool) (T : ℕ) (i : Fin h) : Bool :=
  (source B inputPos pos x T).1 i

/-- **Correctness and acyclicity of the time-expanded NAND circuit.**
For every horizon and input, every designated output equals the physical machine's state bit.
Every queried gate predecessor is strictly earlier in lexicographic time/gate order. A circuit
at horizon $T$ contains one copy of its $g$-gate local network per tick: exactly $Tg$ internal
gate slots, excluding input and constant pins. A length-dependent schedule thus gives a single
circuit working for all words of that length.

Source: Arora–Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, pp. 104–105,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Only the schedule access is external;
previous-visit selection and Boolean wiring are constructed here. -/
theorem compile_correct (x : List Bool) (T : ℕ) :
    (∀ i, circuitOutput B inputPos pos x T i = physicalOutput B inputPos pos x T i) ∧
    ∀ t i side u j, operandAt B inputPos pos t i side = .gate u j →
      u < t ∨ u = t ∧ j.val < i.val := by
  refine ⟨fun i => congrFun (congrArg Prod.fst (correct B inputPos pos x T)) i,?_⟩
  intro t i side u j hit; cases e : B.operand i side with
  | inl p => exact Or.inl (before B inputPos pos t p (by simpa [operandAt,e] using hit))
  | inr a => by_cases lt : a.val < i.val <;> simp_all [operandAt]

private def indexWire (n : ℕ) : Wire g → ℕ
  | .constant b => b.toNat
  | .input j => if j < n then 2+j else 0
  | .gate t i => 2+n+t*g+i.val

/-- **A flat operand query on the circuit graph.**
Number the two constants first, then the $n$ input bits, followed in time-major order by
$T$ blocks of $g$ NAND gates. For a consumer identifier and side, return the predecessor's
identifier, or none for non-gates and out-of-range numbers. Reads beyond the input map to the
zero constant. No list of earlier snapshots or of tape-cell contents is constructed by the query.

Source: address format for Arora–Barak, joint 8 January 2007 draft, §6.1, Definition 6.5
and proof of Theorem 6.7, pp. 104–105, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is indexed gate wiring given head-position queries, not a general logspace TM encoding. -/
@[no_expose] def address (n T id : ℕ) (side : Bool) : Option ℕ :=
  if 2+n ≤ id ∧ id < 2+n+T*g then
    let j := id-(2+n)
    if h : j%g < g then some (indexWire n (operandAt B inputPos pos (j/g) ⟨j%g,h⟩ side)) else none
  else none
private theorem flat (n T t : ℕ) (i : Fin g) (side : Bool) (ht : t < T) :
    address B inputPos pos n T (2+n+t*g+i.val) side =
      some (indexWire n (operandAt B inputPos pos t i side)) := by
  have lim := Nat.mul_le_mul_right g (show t+1 ≤ T from ht)
  rw [Nat.succ_mul] at lim
  have hp : 0 < g := by have := i.isLt; omega
  simp only [address,show 2+n ≤ 2+n+t*g+i.val by omega,
    show 2+n+t*g+i.val < 2+n+T*g by have := i.isLt; omega,and_self,ite_true,
    show 2+n+t*g+i.val-(2+n) = i.val+g*t by rw [Nat.mul_comm g t]; omega,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt i.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.isLt,i.isLt,↓reduceDIte,Fin.eta]

/-- **Every edge reported by the flat directory points strictly backwards.**
For each of the $Tg$ internal gate slots, either operand query succeeds and gives an identifier
strictly below that of its consumer. This includes wires to constants and out-of-input reads.
A parent-to-child adjacency bit can thus be obtained with two operand queries and comparisons.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The flat-
address ordering and the backward-edge property are verified here. -/
theorem address_bounds (n T t : ℕ) (i : Fin g) (side : Bool) (ht : t < T) :
    ∃ j < 2+n+t*g+i.val, address B inputPos pos n T (2+n+t*g+i.val) side = some j := by
  rw [flat B inputPos pos n T t i side ht]; refine ⟨_,?_,rfl⟩
  cases e : operandAt B inputPos pos t i side with
  | constant b => cases b <;> simp [indexWire]; omega
  | input a => simp only [indexWire]; split_ifs <;> omega
  | gate u j =>
    rcases (compile_correct B inputPos pos [] 0).2 t i side u j e with h | ⟨rfl,l⟩
    · have bound := Nat.mul_le_mul_right g (show u+1 ≤ t from h)
      rw [Nat.succ_mul] at bound; dsimp [indexWire]; have := j.isLt; omega
    · simp [indexWire,l]

private def loop (p : ℕ → ℕ) (a probes : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none,probes)
  | t+1 => if p t = a then (some t,probes+1) else loop p a (probes+1) t
private theorem loop_scan (p : ℕ → ℕ) (a m t : ℕ) :
    loop p a m t = ((scan p a t).1,m+(scan p a t).2) := by
  induction t generalizing m with
  | zero => simp [loop,scan]
  | succ t ih => by_cases eq : p t = a <;> simp [loop,scan,eq,ih,Nat.add_assoc,Nat.add_comm]

/-- **Tail scan for the most recent write.**
Given a head-position schedule $p$, an address $a$, and a time $t$, scan earlier times downwards.
Return the latest match, if any, and the number of position probes. The loop accumulator starts
at zero. Nothing about the word on the input tape is needed for these probes.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The backward
scan for the most recent visit is implemented here. -/
@[no_expose] def previous (p : ℕ → ℕ) (a t : ℕ) : Option ℕ × ℕ := loop p a 0 t

/-- **Exact previous-write criterion, probe budget and counter width.**
The returned time is the greatest earlier visit to the queried address. The count of probes
is at most $t$, so both the countdown time and the accumulated probe count fit in
$\lceil\log_2(t+1)\rceil$ bits. The head address and its schedule evaluator are separate:
logarithmic space for them is an assumption on the supplied schedule, not a consequence of
input independence alone.

Source: Arora and Barak, joint 8 January 2007 draft, §6.1, proof of Theorem 6.7, p. 105,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source wires a circuit using the previous visits of the scheduled heads. The exact probe
and counter bounds are proved for the scan defined here. -/
theorem previous_spec (p : ℕ → ℕ) (a t : ℕ) :
    (∀ j, (previous p a t).1 = some j ↔ j < t ∧ p j = a ∧ ∀ l, j < l → l < t → p l ≠ a) ∧
    ((previous p a t).1 = none ↔ ∀ l < t, p l ≠ a) ∧
    (previous p a t).2 ≤ t ∧ t < 2 ^ Nat.clog 2 (t + 1) := by
  have spec := scan_ok p a t
  simp only [previous,loop_scan,Nat.zero_add]
  exact ⟨spec.1,spec.2.1,spec.2.2,Nat.le_pow_clog (by decide) _⟩

end Cslib.Circuit.LastVisit
