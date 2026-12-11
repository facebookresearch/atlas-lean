/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eliminating a universal row using a padded counterexample program

The determinization hypothesis is on a whole linear-time class, not an oracle assumed to know
the quantified predicate. The inner program parses three self-delimited fields, guesses only
as many bits as there are slots, and uses a unary timer to bound its stack-machine simulation
even on malformed short inputs. The outer program writes those fields before invoking the
resulting deterministic code. Integer fifth powers express the exponents without rounding.
-/

@[expose] public section
namespace Cslib.Complexity.PaddedSlowdown
private abbrev W := List Bool
private abbrev Store := ℕ → W

/-- **Finite local stack directory for a verifier matrix.**
There are $q$ labels and $k+3$ binary stacks. A step inspects their tops (none for empty), then
halts with a verdict or changes label and issues one instruction per stack: stay, pop, or push
a specified bit. The first three stacks initially hold the input and the two witness rows.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. The finite table of
local transitions is defined here. -/
structure Local (q k : ℕ) where
  start : Fin q
  step : Fin q → (Fin (k+3) → Option Bool) → Bool ⊕ (Fin q × (Fin (k+3) → Option (Option Bool)))
private def editStack : Option (Option Bool) → W → W
  | none,s => s | some none,s => s.tail | some (some b),s => b::s
private def launch {q k} (M : Local q k) (x u v : W) (timer : W) :=
  let tapes := fun i : Fin (k+3) => match i.val with | 0 => x | 1 => u | 2 => v | _ => []
  let rec go : W → Fin q → (Fin (k+3) → W) → Bool × ℕ
    | fuel,pc,s => match M.step pc (fun i => (s i).head?) with
      | .inl b => (b,1)
      | .inr (next,ops) => match fuel with
        | [] => (false,1)
        | _::rest => let z := go rest next (fun i => editStack (ops i) (s i)); (z.1,z.2+1)
  go timer M.start tapes
private theorem launch_le {q k} (M : Local q k) (x u v t : W) :
    (launch M x u v t).2 ≤ t.length+1 := by
  have bound (s : Fin (k+3) → W) (pc : Fin q) (t : W) : (launch.go M t pc s).2 ≤ t.length+1 := by
    induction t generalizing pc s with
    | nil => cases e : M.step pc (fun i => (s i).head?) <;> simp [launch.go,e]
    | cons a t ih => cases e : M.step pc (fun i => (s i).head?) with
      | inl => simp [launch.go,e]
      | inr z =>
        obtain ⟨j,ops⟩ := z; rw [launch.go,e]
        exact Nat.succ_le_succ (ih _ _)
  exact bound ..
private def frame : W → W | [] => [false] | b::s => true::b::frame s
private def split : W → W × W
  | false::r => ([],r)
  | true::b::s => let z := split s; (b::z.1,z.2)
  | _ => ([],[])
private theorem split_frame (s r : W) : split (frame s ++ r) = (s,r) := by
  induction s with | nil => rfl | cons b s ih => simp [frame,split,ih]
private theorem frame_len (s : W) : (frame s).length = 2*s.length+1 := by
  induction s with | nil => rfl | cons b s ih => simp [frame,ih]; omega
private theorem split_le : ∀ s : W, (split s).1.length+(split s).2.length ≤ s.length
  | false::r => by simp [split]
  | true::b::s => by have := split_le s; simp only [split,List.length_cons]; omega
  | [] | [true] => by decide
private def fit : W → W → W
  | [],_ => [] | _::t,w => w.headD false :: fit t w.tail
private theorem fit_len (t w : W) : (fit t w).length = t.length := by
  induction t generalizing w with | nil => rfl | cons b t ih => simp [fit,ih]
private theorem fit_self (t w : W) (h : t.length = w.length) : fit t w = w := by
  induction t generalizing w with
  | nil => cases w <;> simp_all [fit]
  | cons b t ih => cases w <;> simp_all [fit]

-- Emit a unary clock by repeated copying. Each copy visits both the controlling input cell
-- and all written cells. This gives a construction cost rather than free length arithmetic.
private def spray (x v : W) := x.flatMap fun _ => v
private theorem spray_len (x v : W) : (spray x v).length = x.length*v.length := by
  induction x with
  | nil => simp [spray]
  | cons b x ih => change (v ++ spray x v).length = _; simp [ih,Nat.succ_mul,Nat.add_comm]
private def tower (x : W) (c : ℕ) : ℕ → W × ℕ
  | 0 => (List.replicate c false,c+1)
  | k+1 => let z := tower x c k; (spray x z.1,z.2+1+x.length*(z.1.length+1))
private theorem tower_size (x : W) (c k : ℕ) : (tower x c k).1.length = c*x.length^k := by
  induction k with | zero => simp [tower] | succ k ih => simp [tower,spray_len,ih,pow_succ]; ring
private theorem tower_time (x : W) (c k : ℕ) : (tower x c k).2 ≤ (k+1)*(c+3)*(x.length+1)^k := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have n1 : 1 ≤ (x.length+1)^k := Nat.one_le_pow _ _ (by omega)
    have cmp := Nat.pow_le_pow_left (show x.length ≤ x.length+1 by omega) k
    simp only [tower,tower_size,pow_succ]; nlinarith [Nat.mul_le_mul_left (x.length*c) cmp,
      Nat.mul_le_mul_left (x.length+1) n1]

/-- **Costed word programs with an embedded local machine.**
A program uses fixed register names in its syntax. Framing writes one delimited word followed
by another; splitting reads a frame and its suffix. Fitting copies as many witness bits as a
slot word allows, filling absent bits with zero. Power emits $c|x|^k$ slots by repeated copying.
The machine instruction runs a finite local stack directory against a supplied unary timer.
Sequencing shares registers; a call runs a subprogram on a fresh input with empty witness.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. The syntax and
primitive operations of the charged program are defined here. -/
inductive Code where
  | pack (a b out : ℕ)
  | unpack (src a b : ℕ)
  | resize (slots word out : ℕ)
  | power (src coefficient exponent out : ℕ)
  | machine {q k : ℕ} (m : Local q k) (x u v fuel out : ℕ)
  | flip (src out : ℕ)
  | seq (first second : Code)
  | call (sub : Code) (src out : ℕ)
private def fresh (x u : W) : Store := fun i => match i with | 0 => x | 1 => u | _ => []
private def exec : Code → Store → Store × ℕ
  | .pack a b o,s => let v := frame (s a) ++ s b
                     (Function.update s o v, v.length+1)
  | .unpack i a b,s => let z := split (s i)
                       (Function.update (Function.update s a z.1) b z.2,(s i).length+1)
  | .resize a b o,s => (Function.update s o (fit (s a) (s b)),(s a).length+1)
  | .power i c k o,s => let v := tower (s i) c k; (Function.update s o v.1,v.2)
  | .machine M i j k t o,s => let z := launch M (s i) (s j) (s k) (s t)
                              (Function.update s o [z.1],z.2)
  | .flip i o,s => (Function.update s o [!(s i).headD false],1)
  | .seq a b,s => let x := exec a s; let y := exec b x.1; (y.1,x.2+y.2)
  | .call D i o,s => let z := exec D (fresh (s i) [])
                     (Function.update s o [(z.1 0).headD false],(s i).length+1+z.2)

/-- **Execution with an explicit input and witness row.**
Initialize registers zero and one to the input and candidate bits, with other registers empty.
Read the first bit of register zero as the final verdict (false on empty). The counter adds
bit-scan/write allowances for framed words and unary generation, one per local state inspection,
and the input copy and inner counter for a scoped call. Register selection and fixed finite
stack-top operations are local; this is not a count of Lean list operations or arbitrary TM steps.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. The costs assigned
to these word operations are specified here. -/
@[no_expose] def run (p : Code) (x w : List Bool) : Bool × ℕ :=
  let z := exec p (fresh x w); ((z.1 0).headD false,z.2)
private def enc (x u slots time : W) := frame x ++ (frame u ++ (frame slots ++ time))
private def parts (y : W) := let a := split y; let b := split a.2; let c := split b.2
                             (a.1,b.1,c.1,c.2)
private theorem pieces (x u v t : W) : parts (enc x u v t) = (x,u,v,t) := by
  simp [parts,enc,split_frame]
private def inner {q k} (M : Local q k) := Code.seq (.unpack 0 2 3) (.seq (.unpack 3 4 5)
  (.seq (.unpack 5 6 7) (.seq (.resize 6 1 8) (.seq (.machine M 2 4 8 7 0) (.flip 0 0)))))
private theorem inner_eq {q k} (M : Local q k) (y w : W) :
    (run (inner M) y w).1 = !(launch M (parts y).1 (parts y).2.1 (fit (parts y).2.2.1 w)
      (parts y).2.2.2).1 := by simp [inner,run,exec,fresh,parts,Function.update]
private theorem inner_bound {q k} (M : Local q k) (y w : W) :
    (run (inner M) y w).2 ≤ 5*y.length+6 := by
  have a := split_le y; have b := split_le (split y).2; have c := split_le (split (split y).2).2
  have l := launch_le M (parts y).1 (parts y).2.1 (fit (parts y).2.2.1 w) (parts y).2.2.2
  dsimp only [parts] at l
  simp [inner,run,exec,Function.update,fresh]; omega

/-- **The linear counterexample language used to remove one universal block.**
A padded word supplies the input, fixed first guess, number of counterexample slots, and
simulation timer. Accept if some witness no longer than the padded word makes the stack matrix
reject before or at timeout (timeout counts as false). The test is total on arbitrary short and
malformed encodings, where a missing terminator has the parser's default empty suffix.

Source: Arora–Barak, 8 January 2007 joint draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses a padded linear
counterexample test; the timed fields and binary framing model are specified here. -/
@[no_expose] def counterexample {q k} (M : Local q k) (y : List Bool) :=
  ∃ w : List Bool, w.length ≤ y.length ∧ (run (inner M) y w).1 = true
private theorem inner_spec {q k} (M : Local q k) (x u slots timer : W) :
    counterexample M (enc x u slots timer) ↔ ∃ v : W, v.length = slots.length ∧
      (launch M x u v timer).1 = false := by
  simp only [counterexample,inner_eq,pieces,Bool.not_eq_true']; constructor
  · rintro ⟨w,_,h⟩; exact ⟨_,fit_len ..,h⟩
  · rintro ⟨v,sz,h⟩; refine ⟨v,?_,by simpa [fit_self slots v sz.symm] using h⟩
    simp only [enc,List.length_append,frame_len]; omega

/-- **A linear nondeterminism-to-determinism assumption in the charged program model.**
Every program with a certificate up to the input length and linear cost on all such branches has
a deterministic program (empty auxiliary word) deciding its existential language. If $t$ is the
deterministic cost on an $m$-bit input, require $t^5\le C(m+1)^6$ with a fixed constant $C$.
This is the integer-power form of exponent $6/5$, and is a hypothesis, not a speedup proved here.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. Here the
determinization assumption is formulated only for the charged programs defined above. -/
def LinearCollapse := ∀ P : Code, (∃ A : ℕ, ∀ x w : List Bool, w.length ≤ x.length →
    (run P x w).2 ≤ A*(x.length+1)) → ∃ (D : Code) (C : ℕ), ∀ x : List Bool,
    ((run D x []).1 = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧ (run P x w).1 = true) ∧
    (run D x []).2^5 ≤ C*(x.length+1)^6

/-- **Two quantified rows and an eighth-power local verifier budget.**
For an input $x$ of length $n$, first choose $cn^8$ bits, then universally test $dn^8$ bits.
The fixed local stack machine checks the three words with a timer of $hn^8$ transitions.
An unfinished run at the deadline is false. Zero input or zero coefficients use empty fields.

Source: quantified verifier form in Arora–Barak, 8 January 2007 joint draft, §5.4, proof of
Claim 5.14.2, pp. 97–98, <https://theory.cs.princeton.edu/complexity/book.pdf>. The witness and
clock conventions at small sizes and the local machine encoding are made explicit here. -/
@[no_expose] def twoBlock {q k} (M : Local q k) (c d h : ℕ) (x : List Bool) :=
  ∃ u : List Bool, u.length = c * x.length ^ 8 ∧ ∀ v : List Bool, v.length = d * x.length ^ 8 →
    (launch M x u v (tower x h 8).1).1 = true
private def prep (c d h : ℕ) := Code.seq (.power 0 c 8 2) (.seq (.resize 2 1 3)
  (.seq (.power 0 d 8 4) (.seq (.power 0 h 8 5)
    (.seq (.pack 4 5 6) (.seq (.pack 3 6 6) (.pack 0 6 6))))))
private def outer (D : Code) (c d h : ℕ) := Code.seq (prep c d h) (.seq (.call D 6 0) (.flip 0 0))
private def pad (c d h : ℕ) (x w : W) :=
  enc x (fit (tower x c 8).1 w) (tower x d 8).1 (tower x h 8).1
private theorem prepared (c d h : ℕ) (x w : W) :
    (exec (prep c d h) (fresh x w)).1 6 = pad c d h x w := by
  simp [prep,fresh,exec,pad,enc,Function.update]
private theorem outer_eq (D : Code) (c d h : ℕ) (x w : W) :
    run (outer D c d h) x w = (!(run D (pad c d h x w) []).1,
      (exec (prep c d h) (fresh x w)).2 +
        ((pad c d h x w).length+1+(run D (pad c d h x w) []).2+1)) := by
  simp [run,outer,exec,prepared,Function.update]

private def factor (c d h : ℕ) := 100*(c+d+h+5)
private theorem overhead (c d h : ℕ) (x w : W) :
    (exec (prep c d h) (fresh x w)).2 + (pad c d h x w).length+2 ≤ factor c d h*(x.length+1)^8 := by
  let N := (x.length+1)^8
  have nle : x.length+1 ≤ N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x.length+1) (by decide : 1 ≤ 8)
  have cmp : x.length^8 ≤ N := Nat.pow_le_pow_left (by omega) _
  have hc := tower_time x c 8; have hd := tower_time x d 8; have hh := tower_time x h 8
  change _ ≤ 9*(c+3)*N at hc; change _ ≤ 9*(d+3)*N at hd; change _ ≤ 9*(h+3)*N at hh
  change _ ≤ factor c d h * N
  simp only [prep,exec]; simp [pad,enc,Function.update,fresh,frame_len,fit_len,tower_size,factor]
  nlinarith only [hc,hd,hh,nle,Nat.mul_le_mul_left c cmp,Nat.mul_le_mul_left d cmp,
    Nat.mul_le_mul_left h cmp,show 1 ≤ N by omega]
private theorem transfer {m n t extra A C : ℕ} (he : extra ≤ A * (n + 1) ^ 8)
    (hm : m + 1 ≤ A * (n + 1) ^ 8)
    (ht : t ^ 5 ≤ C * (m + 1) ^ 6) : (extra+t)^5 ≤ 32*(A^5+C*A^6)*(n+1)^48 := by
  have pow8 (j : ℕ) : (A*(n+1)^8)^j = A^j*(n+1)^(8*j) := by rw [mul_pow,←pow_mul]
  have peak := Nat.pow_le_pow_left (show extra+t ≤ 2*max extra t by omega) 5
  rw [mul_pow] at peak
  by_cases l : extra ≤ t
  · rw [max_eq_right l] at peak
    have dd := ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm 6)); rw [pow8] at dd
    calc _ ≤ 2^5*t^5 := peak
         _ ≤ 2^5*(C*(A^6*(n+1)^48)) := Nat.mul_le_mul_left _ dd
         _ = 32*(C*A^6)*(n+1)^48 := by rw [←Nat.mul_assoc C,←Nat.mul_assoc]; rfl
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · rw [max_eq_left (by omega)] at peak
    have pre := Nat.pow_le_pow_left he 5; rw [pow8] at pre
    have bigger : (n+1)^40 ≤ (n+1)^48 := Nat.pow_le_pow_right (by omega) (by decide)
    calc _ ≤ 2^5*extra^5 := peak
         _ ≤ 2^5*(A^5*(n+1)^48) := Nat.mul_le_mul_left _ (pre.trans (Nat.mul_le_mul_left _ bigger))
         _ = 32*A^5*(n+1)^48 := by rw [←Nat.mul_assoc]; rfl
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- **Build the linear padded counterexample checker.**
The scoped program parses the padded data, fits one guessed word to the available slots, runs
the supplied matrix for the indicated unary fuel and flips its answer. The clock guarantee
applies even when the fields have unintended lengths or the binary input is malformed.

Source: explicit linear test for Arora–Barak, 8 January 2007 joint draft, §5.4, Claim 5.14.2,
pp. 97–98, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source appeals to padding;
the parsing program and its per-branch bound are provided here. -/
@[no_expose] def counterProgram {q k} (M : Local q k) := inner M

/-- **Frame the fixed pair, universal witness slots and clock.**
Write the delimited original word, delimited first guess, delimited slot word and timer suffix.
Only the lengths of the last two fields affect the simulated matrix. The linear program does
not need to check a large eighth power against a short malformed input before running it.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. The binary framing
used for the padding argument is defined here. -/
@[no_expose] def packet (x u slots timer : List Bool) : List Bool := enc x u slots timer

/-- **Timed value of the local Boolean matrix.**
On input and two witness words, inspect the initial local configuration and follow no more
transitions than there are timer bits. Honor a halt at the deadline; a live timeout returns false.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. The cutoff for an
unfinished verifier run is the convention specified here. -/
@[no_expose] def matrixValue {q k} (M : Local q k) (x u v timer : List Bool) :=
  (launch M x u v timer).1

/-- **Linear-time counterexample verification and exact descriptor length.**
On all inputs $y$ and guessed rows the counterexample checker costs at most $5|y|+6$. On a
formed packet its existential verdict means that a row of exactly the requested width makes
the embedded local computation reject. The three framed fields each cost twice their width
plus a terminator; the final timer is unframed.

Source: Arora and Barak, 8 January 2007 web draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source removes one universal block by padding a counterexample test. The bound on all
packets and the precise encoding length are proved here. -/
theorem packet_cost {q k} (M : Local q k) (y r x u slots timer : List Bool) :
    (run (counterProgram M) y r).2 ≤ 5*y.length+6 ∧
    (packet x u slots timer).length = 2*(x.length+u.length+slots.length)+3+timer.length ∧
    (counterexample M (packet x u slots timer) ↔ ∃ v : List Bool, v.length = slots.length ∧
      matrixValue M x u v timer = false) := by
  refine ⟨inner_bound ..,?_,inner_spec ..⟩
  simp only [packet,enc,List.length_append,frame_len]; omega

/-- **The reduced verifier that invokes a supplied deterministic counterexample solver.**
Generate slots for the two rows and the matrix timer from the original input length. Fit the
one guessed row, frame the padded query, call the solver with no witness, and negate its verdict.
This program is executable whether or not the supplied solver is correct.

Source: last existential-verifier construction in Arora–Barak, 8 January 2007 joint draft,
§5.4, proof of Claim 5.14.2, p. 98, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The linear-time padding program and its charge are made explicit here. -/
@[no_expose] def reduced (D : Code) (c d h : ℕ) := outer D c d h

/-- **Eliminate the universal row at exponent $48/5$.**
Assume linear certificate verification can be determinized at exponent $6/5$ in this program
model. For every fixed matrix and witness/clock coefficients there is one program with just one
existential witness of length $cn^8$ for the same language. Including the guesses, cost $t$ obeys
$t^5\le K(n+1)^{48}$ with a constant independent of the input and guess. The program constructs
the padded query and negates the deterministic *counterexample* verdict, not a single failed
universal branch. The hypothesis is invoked only after proving a linear bound for all packets.

Source: Arora–Barak, joint 8 January 2007 draft, §5.4, Claim 5.14.2, pp. 97–98,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book states a conditional TM-class
inclusion; this proves the quantified-verifier transformation in the explicit charged model. -/
theorem eliminate {q k} (M : Local q k) (c d h : ℕ) (collapse : LinearCollapse) :
    ∃ (P : Code) (K : ℕ), ∀ x : List Bool,
      (twoBlock M c d h x ↔ ∃ w : List Bool, w.length = c*x.length^8 ∧ (run P x w).1 = true) ∧
      ∀ w : List Bool, ((run P x w).2 + c*x.length^8)^5 ≤ K*(x.length+1)^48 := by
  obtain ⟨D,C,det⟩ := collapse (inner M) ⟨6,fun y w _ => by have := inner_bound M y w; omega⟩
  refine ⟨outer D c d h,32*((factor c d h+c)^5+C*(factor c d h+c)^6),fun x => ?_⟩
  have works (w : W) (length : w.length = c*x.length^8) :
      (run (outer D c d h) x w).1 = true ↔ ∀ v : W, v.length = d*x.length^8 →
        (launch M x w v (tower x h 8).1).1 = true := by
    rw [outer_eq]; simp only [Bool.not_eq_true']
    have yes := (det (pad c d h x w)).1
    change _ ↔ counterexample M (pad c d h x w) at yes
    unfold pad at yes; rw [inner_spec,fit_self _ _ (by rw [tower_size,length]),tower_size] at yes
    unfold pad; rw [fit_self _ _ (by rw [tower_size,length]),←Bool.not_eq_true,yes]; push Not; simp
  constructor
  · unfold twoBlock; apply exists_congr; intro w; apply and_congr_right; intro sz
    exact (works w sz).symm
  · intro w
    let y := pad c d h x w
    let E := (exec (prep c d h) (fresh x w)).2 + y.length+2
    have he := overhead c d h x w; change E ≤ _ at he
    have hm : y.length+1 ≤ factor c d h*(x.length+1)^8 := by dsimp [E] at he; omega
    have cost : E+c*x.length^8 ≤ (factor c d h+c)*(x.length+1)^8 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add he (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have size := hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_right (factor c d h) c))
    have bound := transfer cost size (det y).2
    rw [outer_eq]; change (_ + (_+1+(run D y []).2+1) + c*x.length^8)^5 ≤ _
    convert bound using 1; dsimp [E,y]; ring

end Cslib.Complexity.PaddedSlowdown
