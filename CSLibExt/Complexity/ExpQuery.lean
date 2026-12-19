/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.Turing.Universal.Code
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing adaptive EXPCOM queries from a bounded nondeterministic computation

The query contains a transition table, an input, and a unary exponent, not a unary *clock*.
The table is decoded as the universal single-tape code used in the library. The outer simulator
explores both choices at a fork and runs the indicated deterministic computation at every query.
The costs in this file are accounting functions fixed by the definitions (the second components
of `answer` and `simulate`); no theorem here relates them to the steps of a machine.
-/

@[expose] public section
namespace Cslib.Complexity.ExpQuery
open Cslib.Turing.Universal
private abbrev W := List Bool
private abbrev Entry := Option (ℕ × ℕ)
private def number (v : ℕ) (s : W) := List.replicate v true ++ false::s
private def natRead : W → Option (ℕ × W)
  | [] => none | false::s => some (0,s) | true::s => (natRead s).map fun (v,r) => (v+1,r)
private theorem nat_ok (v : ℕ) (s : W) : natRead (number v s) = some (v,s) := by
  induction v with | zero => rfl | succ v ih => change (natRead (number v s)).map _ = _; simp [ih]
private def putList {A} (put : A → W → W) : List A → W → W
  | [],s => false::s | a::l,s => true::put a (putList put l s)
private def getList {A} (get : W → Option (A × W)) : ℕ → W → Option (List A × W)
  | _,false::s => some ([],s)
  | k+1,true::s => do let (a,r) ← get s; let (l,t) ← getList get k r; return (a::l,t)
  | _,_ => none
private theorem list_ok {A} (put : A → W → W) (get : W → Option (A × W))
    (inv : ∀ a s, get (put a s) = some (a, s)) (l : List A) (s : W) (k : ℕ) (h : l.length ≤ k) :
    getList get k (putList put l s) = some (l,s) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih => cases k with
    | zero => simp at h
    | succ k => simp [putList,getList,inv,ih k (by simpa using h)]
private def putEntry : Entry → W → W
  | none,s => false::s | some (q,a),s => true :: number q (number a s)
private def getEntry : W → Option (Entry × W)
  | [] => none | false::s => some (none,s)
  | true::s => do let (q,r) ← natRead s; let (a,t) ← natRead r; return (some (q,a),t)
private theorem entry_ok (e : Entry) (s : W) : getEntry (putEntry e s) = some (e,s) := by
  rcases e with _ | ⟨q,a⟩ <;> simp [putEntry,getEntry,nat_ok]
private def getBit : W → Option (Bool × W) | [] => none | b::s => some (b,s)
private def sizeRow (r : List Entry) := r.foldr (fun e n => n+1+match e with
  | none => 1 | some (q,a) => q+a+3) 1
private def sizeTable (P : Code) := P.table.foldr (fun r n => n+1+sizeRow r) 1
private theorem row_len (r : List Entry) (s : W) :
    (putList putEntry r s).length = sizeRow r+s.length := by
  induction r with
  | nil => simp [putList,sizeRow,Nat.add_comm]
  | cons e r ih => rcases e with _ | ⟨q,a⟩ <;> simp [putList,putEntry,number,sizeRow] at * <;> omega
private theorem table_len (rows : List (List Entry)) (s : W) :
    (putList (putList putEntry) rows s).length = sizeTable ⟨rows⟩+s.length := by
  induction rows with
  | nil => simp [putList,sizeTable,Nat.add_comm]
  | cons r l ih => simp only [putList,List.length_cons,row_len,ih]; simp [sizeTable]; omega
private theorem bit_len (x s : W) : (putList List.cons x s).length = 2*x.length+1+s.length := by
  induction x with | nil => simp [putList,Nat.add_comm] | cons b x ih => simp [putList,ih]; omega
private theorem small_row (r : List Entry) : r.length ≤ sizeRow r := by
  induction r with | nil => simp [sizeRow] | cons e r ih => simp [sizeRow] at *; omega
private theorem rows_le (rows : List (List Entry)) :
    rows.length ≤ sizeTable ⟨rows⟩ ∧ ∀ r ∈ rows, sizeRow r ≤ sizeTable ⟨rows⟩ := by
  induction rows with
  | nil => simp [sizeTable]
  | cons r l ih =>
    obtain ⟨len,all⟩ := ih; simp only [List.length_cons,List.mem_cons,forall_eq_or_imp]
    change l.length+1 ≤ sizeTable ⟨l⟩+1+sizeRow r ∧ sizeRow r ≤ _ ∧ _
    exact ⟨by omega,by dsimp only [sizeTable,List.foldr_cons] at *; omega,fun a h => by
      have := all a h; dsimp only [sizeTable,List.foldr_cons] at *; omega⟩

/-- **Frame an exponential-time computation query.**
The fields are a self-delimiting single-tape transition table, a framed input word, and the
unary exponent. The last field has $e$ bits even though the simulated deadline is $2^e$.
An accepting computation must halt with precisely the single output bit true by that deadline.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. Its
binary framing is defined here. -/
@[no_expose] def packet (P : Code) (x : List Bool) (e : ℕ) : List Bool :=
  putList (putList putEntry) P.table (putList List.cons x (List.replicate e true))
private theorem size_packet (P : Code) (x : W) (e : ℕ) :
    (packet P x e).length = sizeTable P+2*x.length+1+e := by
  cases P; simp [packet,table_len,bit_len]; omega
private def decode (y : W) : Option (Code × W × ℕ) := do
  let (rows,r) ← getList (getList getEntry y.length) y.length y
  let (x,t) ← getList getBit y.length r
  if t.all id then some (⟨rows⟩,x,t.length) else none
private theorem decoded (P : Code) (x : W) (e : ℕ) : decode (packet P x e) = some (P,x,e) := by
  let N := (packet P x e).length
  have sz : N = _ := size_packet P x e
  have rowBound := rows_le P.table
  change P.table.length ≤ sizeTable P ∧ ∀ r ∈ P.table, sizeRow r ≤ sizeTable P at rowBound
  have outer (s : W) (rows : List (List Entry)) (h : rows.length ≤ N)
      (hrows : ∀ r ∈ rows, r.length ≤ N) :
      getList (getList getEntry N) N (putList (putList putEntry) rows s) = some (rows,s) := by
    have aux (k : ℕ) (rs : List (List Entry)) (hl : rs.length ≤ k) (hr : ∀ r ∈ rs, r.length ≤ N) :
        getList (getList getEntry N) k (putList (putList putEntry) rs s) = some (rs,s) := by
      induction rs generalizing k with
      | nil => cases k <;> rfl
      | cons a rs ih => cases k with
        | zero => simp at hl
        | succ k =>
          simp [putList,getList,list_ok putEntry getEntry entry_ok a _ N (hr a (by simp)),
            ih k (by simpa using hl) (fun r h => hr r (by simp [h]))]
    exact aux N rows h hrows
  have tab := outer (putList List.cons x (List.replicate e true)) P.table (by omega)
    (fun r hr => (small_row r).trans ((rowBound.2 r hr).trans (by omega)))
  have inp := list_ok List.cons getBit (fun _ _ => rfl) x (List.replicate e true) N (by omega)
  change (do let (rows,r) ← getList (getList getEntry N) N (packet P x e)
             let (v,t) ← getList getBit N r
             if t.all id then some (Code.mk rows,v,t.length) else none) = _
  unfold packet; rw [tab]; simp [inp]

/-- **Specification of a yes query by its three fields.**
The word must actually encode a machine, input and unary exponent, and that machine must return
true in time. The underlying evaluator numbers the true symbol by two. Timeouts and other tape
outputs are not accepting results. Malformed requests also denote false.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. The
exact output and deadline conventions are specified here. -/
@[no_expose] def Member (y : List Bool) : Prop := ∃ P x e, y = packet P x e ∧
  P.evalSteps x (2^e) = some [2]
private def drive (c : Code) (T : ℕ) (u : Code.Cfg) : Code.Cfg := match T with
  | 0 => u | k+1 => drive c k (c.stepOrStay u)
private theorem drive_eq (P : Code) (T : ℕ) (x : W) : drive P T (Code.init x) = P.cfgAfter x T := by
  have eq (u : Code.Cfg) (j : ℕ) : drive P j u = P.stepOrStay^[j] u := by
    induction j generalizing u with | zero => rfl | succ j ih => rw [drive,ih]; rfl
  exact eq ..
private theorem right_bound (c : Code) (T : ℕ) (u : Code.Cfg) :
    (drive c T u).right.length ≤ u.right.length+T := by
  induction T generalizing u with
  | zero => simp [drive]
  | succ T ih =>
    have step : (c.stepOrStay u).right.length ≤ u.right.length+1 := by
      unfold Code.stepOrStay Code.step; cases e : c.lookup u.q u.head with
      | none => simp
      | some v => obtain ⟨q,a⟩ := v; cases a with
        | zero => simp [Code.Cfg.act]
        | succ a => cases a <;> simp [Code.Cfg.act]; omega
    rw [drive]; exact (ih _).trans (by omega)
private def localRun (P : Code) (x : W) (e : ℕ) :=
  let t := 2^e; let u := drive P t (Code.init x)
  (P.step u == none && u.output == [2],(t+1)*(sizeTable P+4)+x.length+u.right.length+3)
private theorem local_ok (P : Code) (x : W) (e : ℕ) : (localRun P x e).1 = true ↔
    P.evalSteps x (2^e) = some [2] := by
  simp [localRun,drive_eq,Code.evalSteps_eq_some_iff_output]
private def toll (n : ℕ) := 20*(n+1)^3*2^n

/-- **Execute a query without an oracle.**
Parse and re-encode to enforce canonical framing. Charge cubic parsing/validation allowance
in the request length, simulate $2^e$ single-tape transitions with a full-table scan allowance
each, then inspect the final output. The second component is a charge fixed by this definition:
$4(n+1)^3$ for a request of length $n$, plus the charge of the timed run when the request is
canonical. It is an accounting value, not a proved running time.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. The
decoder and timed single-tape subroutine are supplied here. -/
@[no_expose] def answer (y : List Bool) : Bool × ℕ :=
  let setup := 4*(y.length+1)^3
  match decode y with
  | none => (false,setup)
  | some (P,x,e) => if packet P x e = y then
      let (b,c) := localRun P x e; (b,setup+c)
    else (false,setup)

/-- **The query executor decides EXPCOM, with a bound on its charge.**
For *every* request word of length $n$, the Boolean answer is true exactly when the word is a
yes query, and the charge (the second component of `answer`) is at most $20(n+1)^3 2^n$. In
particular, the bound does not require that the queried computation accepts, or that the
request is well formed.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. The
bound concerns the charge defined here, not a running time. -/
theorem answer_spec (y : List Bool) : ((answer y).1 = true ↔ Member y) ∧
    (answer y).2 ≤ 20*(y.length+1)^3*2^y.length := by
  have round (P : Code) (x : W) (e : ℕ) : (answer (packet P x e)).1 = true ↔
      P.evalSteps x (2^e) = some [2] := by simp [answer,decoded,local_ok]
  constructor
  · constructor
    · intro h; unfold answer at h; split at h
      · contradiction
      · rename_i P x e _; split_ifs at h with eq
        exact ⟨P,x,e,eq.symm,(local_ok ..).mp h⟩
    · rintro ⟨P,x,e,rfl,ok⟩; exact (round ..).mpr ok
  · let N := y.length; let E := 2^N
    have pos : 1 ≤ E := Nat.two_pow_pos N
    have room : (N+1) ≤ (N+1)^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N+1) (by decide : 1 ≤ 3)
    have prod : (N+1)^3 ≤ (N+1)^3*E := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((N+1)^3) pos
    have setup : 4*(N+1)^3 ≤ 20*(N+1)^3*E := by nlinarith only [prod,Nat.zero_le ((N+1)^3*E)]
    cases h : decode y with
    | none => simpa only [answer,h] using setup
    | some z =>
      obtain ⟨P,x,e⟩ := z; by_cases eq : packet P x e = y
      · have len := size_packet P x e; rw [eq] at len; change N = _ at len
        have et : 2^e ≤ E := Nat.pow_le_pow_right (by decide) (by omega)
        have r := right_bound P (2^e) (Code.init x)
        have ix : (Code.init x).right.length ≤ x.length := by simp [Code.init,input]
        have upper : (2^e+1)*(sizeTable P+4) ≤ (E+1)*(N+4) := Nat.mul_le_mul (by omega) (by omega)
        have linear := Nat.mul_le_mul_right E room
        simp only [answer,h,eq,ite_true,localRun]
        change 4*(N+1)^3+((2^e+1)*(sizeTable P+4)+x.length+
          (drive P (2^e) (Code.init x)).right.length+3) ≤ _
        have big : (N+1)*E ≤ (N+1)^3*E := linear
        have ne : N ≤ N*E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left N pos
        change _ ≤ 20*(N+1)^3*E
        nlinarith only [prod,room,big,upper,ix,r,et,show x.length ≤ N by omega,ne,pos,
          Nat.zero_le (N*E),Nat.zero_le N]
      · simpa only [answer,h,eq,ite_false] using setup

/-- **Instructions for the nondeterministic oracle caller.**
A local instruction halts, forks into two states, tests the query register, or edits two stacks
and optionally advances a read-only input stream. An edit is stay, pop or push one bit. A
query chooses a state from the oracle answer and clears the register. Later requests can thus
depend on earlier answers. No single instruction creates an arbitrary query string for free.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. The
caller instructions are defined here. -/
inductive Op (q : ℕ) where
  | halt (bit : Bool)
  | fork (left right : Fin q)
  | ask (no yes : Fin q)
  | write (advance : Bool) (work queryReg : Option (Option Bool)) (next : Fin q)

/-- **Finite-control oracle program.**
Inspect only the current input, work and query bits, with none for an empty stream or stack.
Alternatives may subsequently issue different queries. The simulator does not receive the
correct sequence of nondeterministic choices or the oracle answers as auxiliary input.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. Here
the caller is represented by a finite table with two binary stacks. -/
structure Caller (q : ℕ) where
  start : Fin q
  fetch : Fin q → Option Bool → Option Bool → Option Bool → Op q
private abbrev State (q : ℕ) := Fin q × W × W × W
private def editStack : Option (Option Bool) → W → W
  | none,s => s | some none,s => s.tail | some (some b),s => b::s
private def ctl {q} (M : Caller q) (s : State q) :=
  M.fetch s.1 s.2.1.head? s.2.2.1.head? s.2.2.2.head?
private def next {q} (s : State q) (a : Bool) (u v : Option (Option Bool)) (c : Fin q) : State q :=
  (c,if a then s.2.1.tail else s.2.1,editStack u s.2.2.1,editStack v s.2.2.2)
private def resumeAt {q} (s : State q) (c : Fin q) : State q := (c,s.2.1,s.2.2.1,[])
private def mass {q} (s : State q) := s.2.1.length+s.2.2.1.length+s.2.2.2.length
private def ideal {q} (M : Caller q) (k : ℕ) (s : State q) : Prop := match ctl M s with
  | .halt b => b = true
  | op => match k with
    | 0 => False
    | d+1 => match op with
      | .halt b => b = true
      | .fork l r => ideal M d (l,s.2) ∨ ideal M d (r,s.2)
      | .ask l r => (Member s.2.2.2 ∧ ideal M d (resumeAt s r)) ∨
          (¬Member s.2.2.2 ∧ ideal M d (resumeAt s l))
      | .write a u v c => ideal M d (next s a u v c)
private def explore {q} (M : Caller q) (k : ℕ) (s : State q) : Bool × ℕ := match ctl M s with
  | .halt b => (b,1)
  | op => match k with
    | 0 => (false,1)
    | t+1 => match op with
      | .halt b => (b,1)
      | .fork l r => let u := explore M t (l,s.2); let v := explore M t (r,s.2)
                     (u.1 || v.1,u.2+v.2+2*(mass s+1))
      | .ask no yes => let (b,c) := answer s.2.2.2
                       let r := explore M t (resumeAt s (if b then yes else no))
                       (r.1,r.2+c+mass s+1)
      | .write a u v c => let r := explore M t (next s a u v c); (r.1,r.2+1)
private theorem explore_ok {q} (M : Caller q) (k : ℕ) (s : State q) :
    (explore M k s).1 = true ↔ ideal M k s := by
  induction k generalizing s with
  | zero => cases h : ctl M s <;> simp [explore,ideal,h]
  | succ k ih =>
    cases h : ctl M s with
    | halt b => simp [explore,ideal,h]
    | write a u v c => rw [explore,ideal]; simp only [h]; exact ih _
    | fork l r => rw [explore,ideal]; simp only [h,Bool.or_eq_true,ih]
    | ask no yes =>
      have mem := (answer_spec s.2.2.2).1
      rw [explore,ideal]; simp only [h]
      cases b : (answer s.2.2.2).1 <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · have neg : ¬Member s.2.2.2 := by intro hm; have := mem.mpr hm; simp_all
        simp [neg,ih]
      · simp [mem.mp b,ih]
private def nodes : ℕ → ℕ | 0 => 1 | k+1 => 1+2*nodes k
private theorem count_nodes (k : ℕ) : nodes k+1 = 2^(k+1) := by
  induction k with | zero => rfl | succ k ih => rw [nodes,Nat.pow_succ,←ih]; omega
private def perNode (D : ℕ) := toll D + 2*(D+1)+1
private theorem query_le (a D : ℕ) (ha : a ≤ D) : toll a ≤ toll D := by unfold toll; gcongr
private theorem explore_le {q} (M : Caller q) (k : ℕ) (s : State q) (D : ℕ)
    (hd : mass s + 2 * k ≤ D) :
    (explore M k s).2 ≤ nodes k*perNode D := by
  have cost : 1 ≤ perNode D := by unfold perNode; omega
  induction k generalizing s with
  | zero => cases e : ctl M s <;> simpa [explore,e,nodes] using cost
  | succ k ih =>
    have room : mass s ≤ D := by omega
    have node : nodes (k+1)*perNode D = perNode D+2*(nodes k*perNode D) := by rw [nodes]; ring
    rw [node]; cases e : ctl M s with
    | halt => rw [explore,e]; dsimp only; omega
    | fork l r =>
      have a := ih (l,s.2) (by change mass s+2*k ≤ D; omega)
      have b := ih (r,s.2) (by change mass s+2*k ≤ D; omega)
      have price : 2*(mass s+1) ≤ perNode D := by unfold perNode; omega
      rw [explore,e]; dsimp only; omega
    | ask no yes =>
      let u := if (answer s.2.2.2).1 then yes else no
      have a := ih (resumeAt s u) (by dsimp [mass,resumeAt] at hd ⊢; omega)
      have queryCost := (answer_spec s.2.2.2).2.trans
        (query_le _ D (by dsimp [mass] at room; omega))
      change _ ≤ toll D at queryCost
      have price : (answer s.2.2.2).2+mass s+1 ≤ perNode D := by dsimp [perNode]; omega
      rw [explore,e]; change (explore M k (resumeAt s u)).2+_+_+1 ≤ _; omega
    | write a u v c =>
      have inc (e : Option (Option Bool)) (r : W) : (editStack e r).length ≤ r.length+1 := by
        rcases e with _ | (_ | b) <;> simp [editStack]; omega
      have ma : mass (next s a u v c) ≤ mass s+2 := by
        have j := inc u s.2.2.1; have l := inc v s.2.2.2
        cases a <;> simp [mass,next] <;> omega
      have a := ih _ (show mass (next s a u v c)+2*k ≤ D by omega)
      rw [explore,e]; dsimp only; omega

/-- **Ideal bounded existential acceptance with EXPCOM available as an oracle.**
Start with the input stream and two empty stacks. Acceptance means some branch with at most
$T$ caller moves returns true, interpreting each query by the specified set of encoded
computations. A halt at the deadline counts. The free oracle is used only in the specification.

Source: Arora and Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source simulates a nondeterministic caller of the exponential computation oracle. The
reference semantics for the concrete bounded caller are defined here. -/
@[no_expose] def accepts {q} (M : Caller q) (x : List Bool) (T : ℕ) : Prop :=
  ideal M T (M.start,x,[],[])

/-- **Deterministically exhaust the caller branches and execute every adaptive query.**
At a fork simulate both children from the same saved frame. At a query run the bounded
single-tape interpreter on the encoded request and continue on its actual answer. The second
component is a charge fixed by the definition: amounts for preserving the frame, copying the
query and finite control, plus the charges of the executed queries and of both explored branches.
It is an accounting value, not a proved running time.

Source: Arora–Barak, joint 8 January 2007 draft, §3.5, upper-inclusion proof of Claim 3.8(3),
p. 71, <https://theory.cs.princeton.edu/complexity/book.pdf>. The caller uses two binary stacks
and a finite instruction directory. -/
@[no_expose] def simulate {q} (M : Caller q) (x : List Bool) (T : ℕ) : Bool × ℕ :=
  explore M T (M.start,x,[],[])

/-- **Exhaustive simulation of an EXPCOM caller: correctness and a bound on its charge.**
For every caller, input $x$ and move bound $T$, the Boolean computed by `simulate` is true
exactly when `accepts` holds, that is, when some branch of at most $T$ moves accepts with the
queries answered by EXPCOM membership. With $D=|x|+2T$, the charge computed by `simulate` (its
second component) is at most $2^{T+4D+9}$.

Source: Arora–Barak, joint 8 January 2007 draft, §3.5, Claim 3.8(3), p. 71,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source's claim is an exponential
running-time bound for such a simulation; this theorem does not formalize it, since the charge
here is an accounting function that no theorem relates to machine steps. -/
theorem elimination {q} (M : Caller q) (x : List Bool) (T : ℕ) :
    ((simulate M x T).1 = true ↔ accepts M x T) ∧
    (simulate M x T).2 ≤ 2^(T+4*(x.length+2*T)+9) := by
  refine ⟨explore_ok ..,?_⟩
  let D := x.length+2*T
  have bound := explore_le M T (M.start,x,[],[]) D (by simp [mass,D])
  have w : D+1 ≤ 2^(D+1) := Nat.lt_two_pow_self.le
  have w3 := Nat.pow_le_pow_left w 3
  have epos : 1 ≤ 2^D := Nat.two_pow_pos D
  have a : D+1 ≤ (D+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < D+1) (by decide : 1 ≤ 3)
  have b : (D+1)^3 ≤ (D+1)^3*2^D := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((D+1)^3) epos
  have pn : perNode D ≤ 32*((D+1)^3*2^D) := by
    unfold perNode toll; nlinarith only [a,b,Nat.zero_le D]
  have cn : nodes T ≤ 2^(T+1) := by have := count_nodes T; omega
  have full := Nat.mul_le_mul cn (pn.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w3)))
  refine bound.trans (full.trans_eq ?_)
  change 2^(T+1)*(2^5*((2^(D+1))^3*2^D)) = 2^(T+4*D+9)
  rw [←pow_mul,←pow_add,←pow_add,←pow_add]; congr 1; omega

end Cslib.Complexity.ExpQuery
