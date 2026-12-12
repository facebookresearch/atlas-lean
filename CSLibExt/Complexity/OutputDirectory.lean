/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Write-only output versus an implicit bit and range directory

Fix the read-only input. States denote the configurations visible to the program. An emitted
bit is not put in the next state. One simulator erases the output channel and counts down to a
queried address. The reverse simulator starts a range computation, then (only in range) a bit
computation, and repeats at the next address. All addresses here start at zero.
-/
@[expose] public section
namespace Cslib.Complexity.OutputDirectory

/-- **Write-only configurations for a fixed input.**
A directory sends a configuration to a halt, a silent successor, or a successor emitting one
bit. Previously emitted bits are never an argument of this function. The type of configurations
can include the finite control and readable tape contents and head positions.

Source: Arora and Barak, joint 8 January 2007 draft, §4.4, Definition 4.14 and the preceding
paragraph, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source relates a write-once tape to implicit output access. The writer interface here is
for a fixed input. -/
abbrev Stream (C : Type) := C → Option (Option Bool × C)

/-- **Finite halting run and its write-only word.**
From a starting configuration, count one inspection for every continuing transition and one
for the final halt. Concatenate just the emitted bits in chronological order. This inductive
specification does not supply the word to the running machine and does not declare a loop to halt.

Source: Arora and Barak, joint 8 January 2007 draft, §4.4, Definition 4.14 and the preceding
paragraph, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The time and halting conventions for this write-only stream are defined here. -/
inductive Emits {C : Type} (M : Stream C) : C → ℕ → List Bool → Prop where
  | halt {c} (h : M c = none) : Emits M c 1 []
  | silent {c d t w} (h : M c = some (none,d)) (tail : Emits M d t w) : Emits M c (t + 1) w
  | bit {c d t w} (b : Bool) (h : M c = some (some b,d)) (tail : Emits M d t w) :
      Emits M c (t + 1) (b::w)

/-- **A halting yes/no query computation.**
Each inspection either returns one Boolean or continues in another configuration. The counter
counts all inspections including the final answer. No computation returning no answer is given
a default Boolean. It can therefore be used as a total directory only under a halting hypothesis.

Source: Arora and Barak, joint 8 January 2007 draft, §4.4, Definition 4.14 and the preceding
paragraph, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies separate range and value languages. These are the fixed-input semantics
for their computations. -/
inductive Answers {C : Type} (M : C → Bool ⊕ C) : C → ℕ → Bool → Prop where
  | stop {c b} (h : M c = .inl b) : Answers M c 1 b
  | more {c d t b} (h : M c = .inr d) (tail : Answers M d t b) : Answers M c (t + 1) b

/-- **Compile a stream to a query without buffering its output.**
Fix a zero-based address $j$. The extra register is a countdown initially equal to $j$; only
an emission decrements it. At the addressed bit return true for a range query and its actual
value for a bit query. A halt before that position answers false to either question. Silent
steps do not count as output positions.

Source: bit/range access formulation of Arora–Barak, joint 8 January 2007 draft, §4.4,
Definition 4.14, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>. The countdown
program is supplied here for a fixed input, with zero-based rather than one-based addresses. -/
def query {C : Type} (M : Stream C) (range : Bool) (j : ℕ) :
    C × Fin (j + 1) → Bool ⊕ (C × Fin (j + 1)) := fun (c,r) => match M c with
  | none => .inl false
  | some (none,d) => .inr (d,r)
  | some (some b,d) => if r.val = 0 then .inl (range || b) else .inr (d,⟨r.val-1,by omega⟩)
private def target (range : Bool) (w : List Bool) (i : ℕ) := match w[i]? with
  | none => false | some b => range || b
private theorem select {C} {M : Stream C} {c t w} (h : Emits M c t w) (r : Bool) (j : ℕ)
    (i : Fin (j + 1)) :
    ∃ z ≤ t, Answers (query M r j) (c,i) z (target r w i.val) := by
  induction h generalizing i with
  | halt h => exact ⟨1,le_rfl,.stop (by simp [query,h,target])⟩
  | silent h _ ih => obtain ⟨z,le,ok⟩ := ih i
                     exact ⟨z+1,by omega,.more (by simp [query,h]) ok⟩
  | @bit c d t w b h tail ih =>
    by_cases zero : i.val = 0
    · exact ⟨1,by omega,.stop (by simp [query,h,target,zero])⟩
    · let k : Fin (j + 1) := ⟨i.val-1,by omega⟩
      obtain ⟨z,le,ok⟩ := ih k
      have eq : target r (b::w) i.val = target r w k.val := by
        have hv : i.val = k.val+1 := by dsimp [k]; omega
        unfold target; rw [hv,List.getElem?_cons_succ]
      rw [eq]; exact ⟨z+1,by omega,.more (by simp [query,h,zero,k]) ok⟩

/-- **Both implicit queries are correct on every halting output stream.**
If the supplied stream from $c$ halts after $t$ inspections with word $w$, then for every
address $j$ its two compiled runs halt within $t$ inspections. They distinguish an in-range
zero (range true, bit false) from EOF (both false), including the empty word.

Source: Arora–Barak, 8 January 2007 joint draft, §4.4, Definition 4.14, p. 84,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the two languages $L_f,L'_f$
on a fixed input; the proof counts the simulated inspections and not multi-tape bit-time. -/
theorem query_correct {C} (M : Stream C) (c : C) (t : ℕ) (w : List Bool)
    (h : Emits M c t w) (j : ℕ) :
    (∃ a ≤ t, Answers (query M false j) (c,Fin.last j) a (w[j]?.getD false)) ∧
    ∃ a ≤ t, Answers (query M true j) (c,Fin.last j) a (decide (j < w.length)) := by
  have bits := select h false j (Fin.last j); have pos := select h true j (Fin.last j)
  simp only [Fin.val_last] at bits pos; unfold target at bits pos
  cases eq : w[j]? with
  | none =>
    have le := List.getElem?_eq_none_iff.mp eq; simpa [eq,show ¬j < w.length by omega] using
      And.intro bits pos
  | some b =>
    have lt : j < w.length := by by_contra! h; simp [List.getElem?_eq_none h] at eq
    simpa only [eq,Option.getD_some,lt,decide_true,Bool.true_or,Bool.false_or] using
      And.intro bits pos

/-- **Readable state of a sequential output driver.**
Store just an address up to the supplied output cap $P$, one phase bit (range before value),
and the configuration of the current bit program. Both phases reuse the same configuration
bank. The emitted prefix is absent. A finite configuration type is needed only for counting.

Source: Arora and Barak, joint 8 January 2007 draft, §4.4, Definition 4.14 and the preceding
paragraph, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The states of the range-first output driver are defined here. -/
abbrev Driver (P : ℕ) (Q : Type) := Fin (P + 1) × Bool × Q

/-- **Stream successive bits by running separate range and value computations.**
Given an output cap $P$, an initializer and a step directory for query configurations, run
the range query at address zero. If out of range, halt; otherwise start the value query
at the same address. On its answer emit one bit and restart the range phase at the next
address. At the cap the index saturates; the theorem's length and range assumptions ensure
that no emission at this last address is reached. The driver reads no already-emitted output.

Source: Arora and Barak, joint 8 January 2007 draft, §4.4, Definition 4.14 and the preceding
paragraph, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes writing out the string one bit at a time. The driver here requests a
value only after checking its index. -/
def stream {Q : Type} (P : ℕ) (init : Bool → Fin (P + 1) → Q)
    (step : Bool → Fin (P + 1) → Q → Bool ⊕ Q) : Stream (Driver P Q) := fun (i,r,q) =>
  match step r i q with
  | .inr q' => some (none,i,r,q')
  | .inl b => if r then if b then some (none,i,false,init false i) else none
              else let j : Fin (P + 1) := ⟨min (i.val+1) P,by omega⟩
                   some (some b,j,true,init true j)
private theorem follow {Q} {P : ℕ} (start : Bool → Fin (P + 1) → Q)
    (step : Bool → Fin (P + 1) → Q → Bool ⊕ Q) (i : Fin (P + 1)) (r : Bool) {q z b}
    (h : Answers (step r i) q z b) (t : ℕ) (w : List Bool)
    (last : ∀ u, step r i u = .inl b → Emits (stream P start step) (i, r, u) (t + 1) w) :
    Emits (stream P start step) (i,r,q) (t+z) w := by
  induction h with
  | stop h => exact last _ h
  | more h _ ih => exact .silent (by simp [stream,h]) (ih last)
private theorem generate {Q} (P : ℕ) (init : Bool → Fin (P + 1) → Q)
    (step : Bool → Fin (P + 1) → Q → Bool ⊕ Q) (τ : ℕ) (i : Fin (P + 1)) (w : List Bool)
    (cap : i.val + w.length ≤ P)
    (bounds : ∀ j : Fin (P + 1), i.val ≤ j.val → ∃ z ≤ τ,
      Answers (step true j) (init true j) z (decide (j.val-i.val < w.length)))
    (values : ∀ j : Fin (P + 1), i.val ≤ j.val → j.val-i.val < w.length → ∃ z ≤ τ,
      Answers (step false j) (init false j) z (w[j.val-i.val]?.getD false)) :
    ∃ z ≤ (2*w.length+1)*τ, Emits (stream P init step) (i,true,init true i) z w := by
  induction w generalizing i with
  | nil =>
    obtain ⟨z,le,ok⟩ := bounds i le_rfl
    simp only [Nat.sub_self,List.length_nil,Nat.not_lt_zero,decide_false] at ok
    refine ⟨z,by simpa using le,?_⟩
    simpa using follow init step i true ok 0 [] (fun u h => .halt (by simp [stream,h]))
  | cons b w ih =>
    let j : Fin (P + 1) := ⟨i.val+1,by simp only [List.length_cons] at cap; omega⟩
    have idx (k : Fin (P + 1)) (jk : j.val ≤ k.val) : k.val-i.val = (k.val-j.val)+1 := by
      dsimp [j] at *; omega
    obtain ⟨t,le,tail⟩ := ih j (by simp only [List.length_cons] at cap; dsimp [j]; omega)
      (fun k hk => by
        obtain ⟨z,le,ans⟩ := bounds k (by dsimp [j] at hk; omega)
        exact ⟨z,le,by simpa [idx k hk] using ans⟩)
      (fun k hk lt => by
        have inR : k.val-i.val < (b::w).length := by rw [idx k hk]; simpa using lt
        obtain ⟨z,le,ans⟩ := values k (by dsimp [j] at hk; omega) inR
        exact ⟨z,le,by simpa [idx k hk] using ans⟩)
    obtain ⟨v,lv,ans⟩ := values i le_rfl (by simp)
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some] at ans
    obtain ⟨r,lr,yes⟩ := bounds i le_rfl
    simp only [Nat.sub_self,List.length_cons,Nat.zero_lt_succ,decide_true] at yes
    have runV := follow init step i false ans t (b::w) (fun u h =>
      Emits.bit b (by
        simp [stream,h,j,Nat.min_eq_left (show i.val+1 ≤ P by simp at cap; omega)]) tail)
    have runR := follow init step i true yes (t+v) (b::w) (fun u h =>
      Emits.silent (by simp [stream,h]) runV)
    refine ⟨_,?_,runR⟩; simp only [List.length_cons,Nat.mul_succ,Nat.add_mul] at le ⊢; omega

/-- **The write-only driver emits exactly the implicitly described word and then stops.**
Fix a word of length at most $P$ and a uniform bound $\tau$ on each required query run. Assume
range is correct from its initializer at *every* admissible address and value is correct at
each in-range address. No value-query result or halting promise is needed out of range. The
constructed driver from address zero emits exactly that word in at most $(2|w|+1)\tau$
inspections, including the final out-of-range query. The cap is a storage bound, not the length
of the desired output; trailing zeros are emitted, not confused with the end of the word.

Source: Arora and Barak, joint 8 January 2007 draft, §4.4, Definition 4.14 and the preceding
paragraph, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The concrete halting and inspection bounds for this sequential simulation are proved here. -/
theorem stream_correct {Q} (P τ : ℕ) (w : List Bool) (cap : w.length ≤ P)
    (init : Bool → Fin (P + 1) → Q) (step : Bool → Fin (P + 1) → Q → Bool ⊕ Q)
    (ranges : ∀ i, ∃ t ≤ τ, Answers (step true i) (init true i) t (decide (i.val < w.length)))
    (values : ∀ i : Fin (P + 1), i.val < w.length → ∃ t ≤ τ,
      Answers (step false i) (init false i) t (w[i.val]?.getD false)) :
    ∃ t ≤ (2*w.length+1)*τ, Emits (stream P init step) (0,true,init true 0) t w := by
  apply generate P init step τ 0 w (by simpa using cap)
  · intro i _; simpa using ranges i
  · intro i _ h; simpa using values i (by simpa using h)

/-- **Configuration counts for both translations.**
For finite configuration types $C,Q$, any numerical query address $j$, and output cap $P$,
the stream-to-query machine has $|C|(j + 1)$ readable states; the reverse uses
$2(P + 1)|Q|$. Thus a polynomial output/address range and polynomial source configuration counts
remain polynomial. The binary width needed to name the reverse configurations is at most the
sum of the separate widths plus one phase bit. No read-only input or emitted output is counted.

Source: resource accounting for Arora–Barak, joint 8 January 2007 draft, §4.4, Definition
4.14, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is a configuration
model, not a compilation into a specific logspace TM encoding. -/
theorem storage (C Q : Type) [Fintype C] [Fintype Q] (j P : ℕ) :
    Fintype.card (C × Fin (j + 1)) = Fintype.card C*(j + 1) ∧
    Fintype.card (Driver P Q) = 2*(P + 1)*Fintype.card Q ∧
    Fintype.card (Driver P Q) ≤ 2^(1+Nat.clog 2 (P + 1)+Nat.clog 2 (Fintype.card Q)) := by
  have a := Nat.le_pow_clog (by decide : 1 < 2) (P + 1)
  have b := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card Q)
  simp only [Driver,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_add,pow_one,true_and]
  exact ⟨by ring,by nlinarith only [Nat.mul_le_mul a b]⟩

private theorem unique_time {C} {M : Stream C} {c a w} (run : Emits M c a w) {b v}
    (other : Emits M c b v) : a = b := by
  induction run generalizing b v with
  | halt eq => cases other <;> simp_all
  | silent eq _ ih => cases other <;> simp_all; grind
  | bit x eq _ ih => cases other <;> simp_all; grind
private theorem distinct_trace {C} {M : Stream C} {c a w} (run : Emits M c a w) :
    ∃ l : List C, l.length = a ∧ l.Nodup ∧ ∀ s ∈ l, ∃ b ≤ a, ∃ v, Emits M s b v := by
  have extend {s : C} {a : ℕ} {w : List Bool} (h : Emits M s (a+1) w)
      (ih : ∃ l : List C, l.length = a ∧ l.Nodup ∧ ∀ u ∈ l, ∃ b ≤ a, ∃ v, Emits M u b v) :
      ∃ l : List C, l.length = a+1 ∧ l.Nodup ∧ ∀ u ∈ l, ∃ b ≤ a+1, ∃ v, Emits M u b v := by
    obtain ⟨l,sz,nd,all⟩ := ih
    have fresh : s ∉ l := by intro mem; obtain ⟨b,le,v,old⟩ := all _ mem
                             have := unique_time h old; omega
    refine ⟨s::l,by simp [sz],List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
    intro u hu; rcases List.mem_cons.mp hu with rfl | member
    · exact ⟨_,le_rfl,_,h⟩
    · obtain ⟨b,le,v,p⟩ := all _ member; exact ⟨b,by omega,v,p⟩
  induction run with
  | @halt c h =>
    refine ⟨[c],rfl,by simp,fun s mem => ?_⟩
    obtain rfl : s = c := by simpa using mem
    exact ⟨1,le_rfl,[],.halt h⟩
  | silent h tail ih => exact extend (.silent h tail) ih
  | bit b h tail ih => exact extend (.bit b h tail) ih

/-- **A halting writer can be replayed through the two readers without an external time bound.**
Assume the original writer from $c$ actually halts and emits $w$, that its readable state type
is finite, and that $|w|\le P$. Determinism prevents any readable configuration from repeating
before the halt, even if output bits have been appended. Using a common countdown bank of size
$P+1$, rerun the writer for each range/value query; the resulting driver emits $w$ in at most
$(2|w|+1)|C|$ inspections. The emitted prefix is not included in either machine's state.

Source: connection between the two output representations in Arora–Barak, joint 8 January 2007
draft, §4.4, Definition 4.14 and discussion, p. 84, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is a fixed-input configuration simulation, not a canonical logspace-class identity. -/
theorem replay {C : Type} [Fintype C] (M : Stream C) (c : C) (t : ℕ) (w : List Bool)
    (run : Emits M c t w) (P : ℕ) (cap : w.length ≤ P) :
    let init := fun (_ : Bool) (i : Fin (P + 1)) => (c,i)
    let step := fun (range : Bool) (_ : Fin (P + 1)) => query M range P
    t ≤ Fintype.card C ∧ ∃ z ≤ (2*w.length+1)*Fintype.card C,
      Emits (stream P init step) (0,true,init true 0) z w := by
  obtain ⟨l,sz,nd,_⟩ := distinct_trace run
  have le : t ≤ Fintype.card C := by rw [←sz]; exact nd.length_le_card
  refine ⟨le,stream_correct P (Fintype.card C) w cap _ _ ?_ ?_⟩
  · intro i; obtain ⟨z,lt,ok⟩ := select run true P i; refine ⟨z,lt.trans le,?_⟩
    by_cases h : i.val < w.length <;> simpa [target,h] using ok
  · intro i h; obtain ⟨z,lt,ok⟩ := select run false P i
    exact ⟨z,lt.trans le,by simpa [target,h] using ok⟩

end Cslib.Complexity.OutputDirectory
