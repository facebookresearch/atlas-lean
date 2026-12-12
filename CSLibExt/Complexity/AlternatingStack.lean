/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Deterministic stack evaluation of time-bounded alternating machines

A pending sibling is stored as a bit string on a single work stack. Its connective decides
whether the first child's Boolean result already settles the parent. If not, the sibling alone
supplies the answer, so no second continuation frame is needed. Gate polarity can depend on
both the control state and the scanned symbols at each node of the computation.
-/

@[expose] public section
namespace Cslib.Complexity.AlternatingStack

/-- **Binary alternating transition directory.**
The current finite control, input symbol (none at EOF) and work bit either halt with a verdict
or choose a polarity and two instructions. True polarity is existential; false is universal.
Each instruction replaces the work bit and independently moves the input and work heads
(left, stay, or right). Both heads clamp at their finite boundaries.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The local transition table
used here fixes the machine model. -/
structure Machine (q : ℕ) where
  start : Fin q
  fetch : Fin q → Option Bool → Bool →
    Bool ⊕ (Bool × (Bool → Fin q × Bool × Option Bool × Option Bool))

/-- **Configuration of the local alternating machine.**
For $n$ input bits and $w+1$ binary work cells, record the control, two head coordinates and
all work bits. The fixed read-only input and finite transition directory are shared between
branches; neither is duplicated on the evaluation stack.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The bounded configuration
encoding is defined here. -/
abbrev Config (q n w : ℕ) := Fin q × Fin (n+1) × Fin (w+1) × Vector Bool (w+1)
private def headMove {n} (i : Fin (n + 1)) : Option Bool → Fin (n+1)
  | none => i | some true => ⟨min (i.val+1) n,by omega⟩ | some false => ⟨i.val-1,by omega⟩
private def branch {q n w} (M : Machine q) (x : Vector Bool n) (c : Config q n w) :
    Bool ⊕ (Bool × (Bool → Config q n w)) :=
  let (q,i,j,tape) := c
  match M.fetch q x[i.val]? tape[j] with
  | .inl b => .inl b
  | .inr (op,children) => .inr (op,fun b => let (u,v,di,dj) := children b
                                           (u,headMove i di,headMove j dj,tape.set j v))
private def choose (op left right : Bool) := if op then left || right else left && right
private theorem shortcut (op left right : Bool) :
    choose op left right = if left = op then op else right := by
  cases op <;> cases left <;> cases right <;> rfl

/-- **Bounded acceptance of the alternating configuration.**
A halt at the deadline counts, but a live branch with no moves remaining returns false.
With time remaining, take the disjunction or conjunction of the two recursive answers as
specified by the current configuration. There is no external list of quantifiers.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The bounded acceptance
convention is defined here. -/
@[no_expose] def accepts {q n w} (M : Machine q) (x : Vector Bool n) (d : ℕ)
    (c : Config q n w) : Bool :=
  match branch M x c with
  | .inl b => b
  | .inr (op,children) => match d with
    | 0 => false | k+1 => choose op (accepts M x k (children false)) (accepts M x k (children true))
private def put (n : ℕ) (s : List Bool) := List.replicate n true ++ false::s
private def get : List Bool → ℕ × List Bool
  | true::s => let (n,r) := get s; (n+1,r)
  | false::s => (0,s) | [] => (0,[])
private theorem get_put (n : ℕ) (s : List Bool) : get (put n s) = (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih => change (get (true :: put n s)) = _; simp [get,ih]
private def store {q n w} (c : Config q n w) (r : List Bool) :=
  put c.1.val (put c.2.1.val (put c.2.2.1.val (c.2.2.2.toList ++ r)))
private def restore {q} (M : Machine q) (n w : ℕ) (s : List Bool) : Config q n w × List Bool :=
  let (u,s) := get s; let (i,s) := get s; let (j,s) := get s
  ((if h : u < q then ⟨u,h⟩ else M.start,if h : i < n+1 then ⟨i,h⟩ else 0,
    if h : j < w+1 then ⟨j,h⟩ else 0,Vector.ofFn fun k : Fin (w+1) => s[k.val]?.getD false),
    s.drop (w+1))
private theorem restored {q n w} (M : Machine q) (c : Config q n w) (r : List Bool) :
    restore M n w (store c r) = (c,r) := by
  obtain ⟨u,i,j,t⟩ := c
  simp only [restore,store,get_put,u.isLt,i.isLt,j.isLt,↓reduceDIte,Fin.eta]
  have vt : (Vector.ofFn fun k : Fin (w+1) => (t.toList++r)[k.val]?.getD false) = t := by
    apply Vector.ext; intro k hk
    simp [List.getElem?_append_left (by simpa using hk : k < t.toList.length),hk]
  rw [vt]; congr 1; simp
private def push {q n w} (d : ℕ) (op : Bool) (c : Config q n w) (r : List Bool) :=
  put d (op :: store c r)
private def pop {q} (M : Machine q) (n w : ℕ) (s : List Bool) :
    ℕ × Bool × Config q n w × List Bool :=
  let (d,t) := get s; let (c,r) := restore M n w t.tail
  (d,t.head?.getD false,c,r)
private theorem popped {q n w} (M : Machine q) (d : ℕ) (op : Bool) (c : Config q n w)
    (r : List Bool) : pop M n w (push d op c r) = (d,op,c,r) := by simp [pop,push,get_put,restored]

/-- **Deterministic evaluator state with a binary continuation stack.**
The first field is either a returned Boolean or a remaining clock and local configuration to
visit. The second is the actual bit string of pending siblings. With a returned Boolean and
an empty stack the computation has finished and subsequent simulator steps leave it unchanged.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The binary continuation
stack is specified here. -/
abbrev State (q n w : ℕ) := (Bool ⊕ (ℕ × Config q n w)) × List Bool

/-- **One deterministic step of the depth-first simulator.**
On a fork, save the right sibling (remaining clock, connective and serialized configuration)
and descend left. On return, discard the saved branch if the answer settles the connective;
otherwise restore and visit the right sibling. Only the current directory entry is inspected.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The transition on encoded
frames is defined here. -/
@[no_expose] def step {q n w} (M : Machine q) (x : Vector Bool n) : State q n w → State q n w
  | (.inr (d,c),s) => match branch M x c with
    | .inl b => (.inl b,s)
    | .inr (op,ch) => match d with
      | 0 => (.inl false,s) | k+1 => (.inr (k,ch false),push k op (ch true) s)
  | (.inl b,s) => if s.isEmpty then (.inl b,[]) else
    let (d,op,c,t) := pop M n w s
    if b = op then (.inl op,t) else (.inr (d,c),t)
private theorem nonempty {q n w} (c : Config q n w) (d : ℕ) (op : Bool) (s : List Bool) :
    (push d op c s).isEmpty = false := by cases d <;> simp [push,put,List.replicate_succ]
private theorem resume {q n w} (M : Machine q) (x : Vector Bool n) (c : Config q n w)
    (d : ℕ) (op b : Bool) (s : List Bool) :
    step M x (.inl b,push d op c s) = if b = op then (.inl op,s) else (.inr (d,c),s) := by
  simp only [step,nonempty,Bool.false_eq_true,ite_false,popped]
private def ticks {C : Type} (f : C → C) : ℕ → C → C
  | 0,c => c | t+1,c => ticks f t (f c)
private theorem ticks_add {C : Type} (f : C → C) (a b : ℕ) (s : C) :
    ticks f (a+b) s = ticks f b (ticks f a s) := by
  induction a generalizing s with | zero => simp [ticks] | succ a ih => simp [Nat.succ_add,ticks,ih]
private def clock : ℕ → ℕ | 0 => 1 | d+1 => 2+2*clock d
private theorem clock_eq (d : ℕ) : clock d + 2 = 3*2^d := by
  induction d with | zero => rfl | succ d ih => rw [clock,Nat.pow_succ]; omega
private theorem visit {q n w} (M : Machine q) (x : Vector Bool n) (d : ℕ) (c : Config q n w)
    (s : List Bool) :
    ∃ j ≤ clock d, ticks (step M x) j (.inr (d,c),s) = (.inl (accepts M x d c),s) := by
  induction d generalizing c s with
  | zero => refine ⟨1,le_rfl,?_⟩; cases e : branch M x c <;> simp [ticks,step,accepts,e]
  | succ d ih =>
    cases e : branch M x c with
    | inl b => exact ⟨1,by simp only [clock]; omega,by simp [ticks,step,accepts,e]⟩
    | inr p =>
      obtain ⟨op,ch⟩ := p
      let left := accepts M x d (ch false)
      obtain ⟨j,lj,rj⟩ := ih (ch false) (push d op (ch true) s)
      obtain ⟨k,lk,rk⟩ := ih (ch true) s
      have root : step M x (.inr (d+1,c),s) = (.inr (d,ch false),push d op (ch true) s) := by
        simp [step,e]
      have acc : accepts M x (d+1) c = choose op left (accepts M x d (ch true)) := by
        rw [accepts,e]
      by_cases h : left = op
      · refine ⟨1+j+1,by simp only [clock]; omega,?_⟩
        rw [ticks_add,ticks_add]
        simp only [show ∀ s, ticks (step M x) 1 s = step M x s from fun _ => rfl]
        rw [root,rj,resume,acc,shortcut]
        change (if left = op then _ else _) = _; simp [h]
      · refine ⟨1+j+1+k,by simp only [clock]; omega,?_⟩
        rw [ticks_add,ticks_add,ticks_add]
        simp only [show ∀ s, ticks (step M x) 1 s = step M x s from fun _ => rfl]
        rw [root,rj,resume]; have hl : accepts M x d (ch false) ≠ op := h
        rw [acc,shortcut]; simp only [hl,h,ite_false]; exact rk
private abbrev Frame (q n w : ℕ) := ℕ × Bool × Config q n w
private def packed {q n w} : List (Frame q n w) → List Bool
  | [] => [] | (d,op,c)::r => push d op c (packed r)
private def valid {q n w} (T : ℕ) : List (Frame q n w) → Prop
  | [] => True | (d,_,_)::r => d+r.length+1 ≤ T ∧ valid T r
private def safe {q n w} (T : ℕ) (s : State q n w) := ∃ r : List (Frame q n w),
  s.2 = packed r ∧ valid T r ∧ (match s.1 with | .inl _ => 0 | .inr (k,_) => k) + r.length ≤ T
private theorem next_safe {q n w} (M : Machine q) (x : Vector Bool n) (T : ℕ) (s : State q n w)
    (h : safe T s) : safe T (step M x s) := by
  obtain ⟨mode,stack⟩ := s; obtain ⟨r,rfl,vr,room⟩ := h
  cases mode with
  | inr p =>
    obtain ⟨k,c⟩ := p; change k+r.length ≤ T at room
    cases e : branch M x c with
    | inl b => exact ⟨r,by simp [step,e],vr,by simp [step,e]; omega⟩
    | inr p =>
      obtain ⟨op,ch⟩ := p; cases k with
      | zero => exact ⟨r,by simp [step,e],vr,by simpa [step,e] using room⟩
      | succ k => exact ⟨(k,op,ch true)::r,by simp [step,e,packed],⟨by omega,vr⟩,
          by simp [step,e]; omega⟩
  | inl b => cases r with
    | nil => exact ⟨[],rfl,trivial,by simp [step,packed]⟩
    | cons f r => obtain ⟨k,op,c⟩ := f; change k+r.length+1 ≤ T ∧ valid T r at vr
                  rw [show packed ((k,op,c)::r) = push k op c (packed r) from rfl,resume]
                  by_cases eq : b = op <;> simp only [eq,ite_true,ite_false]
                  · exact ⟨r,rfl,vr.2,by dsimp; omega⟩
                  · exact ⟨r,rfl,vr.2,by dsimp; omega⟩
private theorem stored {q n w} (c : Config q n w) (r : List Bool) :
    (store c r).length ≤ q+n+2*w+4+r.length := by
  obtain ⟨u,i,j,t⟩ := c; simp [store,put]; omega
private theorem stack_le {q n w} (T : ℕ) (r : List (Frame q n w)) (h : valid T r) :
    (packed r).length ≤ r.length*(T+q+n+2*w+6) := by
  induction r with
  | nil => simp [packed]
  | cons f r ih => obtain ⟨k,op,c⟩ := f; obtain ⟨room,vr⟩ := h
                   have le := stored c (packed r); have prior := ih vr
                   simp only [packed,push,put,List.length_append,List.length_replicate,
                     List.length_cons]
                   rw [Nat.succ_mul]; omega

/-- **Number of bits of the current encoded simulator state.**
Count the raw continuation stack, the mode tag, and either a result bit or the unary remaining
clock and serialized configuration. Control and head positions use terminated unary fields;
the work tape is stored bit for bit. Count neither the read-only input nor the fixed directory.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The exact bit count is for
the state encoding used here. -/
@[no_expose] def bitCost {q n w} (s : State q n w) := s.2.length + match s.1 with
  | .inl _ => 2 | .inr (k,c) => k+2+(store c []).length
private theorem safe_le {q n w} (T : ℕ) (s : State q n w) (h : safe T s) :
    bitCost s ≤ (T+1)*(T+q+n+2*w+8) := by
  obtain ⟨mode,stack⟩ := s; obtain ⟨r,rfl,v,room⟩ := h
  have le := stack_le T r v
  have hl : r.length ≤ T := by cases mode <;> dsimp at room <;> omega
  have bound := le.trans (Nat.mul_le_mul hl (by omega : T+q+n+2*w+6 ≤ T+q+n+2*w+8))
  cases mode with
  | inl => rw [Nat.succ_mul]; simp only [bitCost]; omega
  | inr p => obtain ⟨k,c⟩ := p; change k+r.length ≤ T at room
             have size := stored c []; simp only [List.length_nil,Nat.add_zero] at size
             rw [Nat.succ_mul]; simp only [bitCost]; omega

/-- **Initial simulator state for a $T$-move alternating run.**
Use $2T+1$ blank binary work cells and begin at their center, with the input head at zero.
No branch of at most $T$ moves can reach beyond this work window. Initialize the stack empty.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The centered work window
and initial state are specified here. -/
def initial {q} (M : Machine q) (n T : ℕ) : State q n (2*T) :=
  (.inr (T,M.start,0,⟨T,by omega⟩,Vector.replicate _ false),[])

/-- **State of the deterministic simulator after a specified number of stack transitions.**
Iterate the local deterministic evaluator from the empty-stack start. A finished state stutters,
so reading the computation after its completion does not change either its verdict or storage.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The clock counts stack
transitions in this implementation. -/
@[no_expose] def afterTicks {q n} (M : Machine q) (x : Vector Bool n) (T j : ℕ) :=
  ticks (step M x) j (initial M n T)

/-- **An alternating polynomial-time run has a deterministic polynomial-workspace evaluator.**
The simulator reaches the empty-stack verdict of the bounded alternating computation in at most
$3\cdot2^T-2$ stack transitions. At *every* tick its state fits in
$(T+1)(5T+q+n+8)$ bits on input length $n$ with $q$ control states. The time bound counts
stack macros (including a configuration copy), not unit tape steps. Polynomial space, not
polynomial deterministic time, is the consequence. The stop clock is an external observation
bound; a simulator can stop at the empty-stack verdict instead of storing it.

Source: Arora–Barak, 8 January 2007 joint draft, §5.3.1, Theorem 5.12 and the AP-to-PSPACE
direction of its proof, p. 96, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
verifies that direction for this local model, not a canonical machine-class equality. -/
theorem simulate {q n} (M : Machine q) (x : Vector Bool n) (T : ℕ) :
    let c : Config q n (2*T) := (M.start,0,⟨T,by omega⟩,Vector.replicate _ false)
    (∃ j, j+2 ≤ 3*2^T ∧ afterTicks M x T j = (.inl (accepts M x T c),[])) ∧
      ∀ j, bitCost (afterTicks M x T j) ≤ (T+1)*(5*T+q+n+8) := by
  dsimp only
  obtain ⟨j,le,done⟩ := visit M x T (w := 2*T) (M.start,0,⟨T,by omega⟩,Vector.replicate _ false) []
  refine ⟨⟨j,by have := clock_eq T; omega,done⟩,?_⟩
  have start : safe T (initial M n T) := ⟨[],rfl,trivial,by simp [initial]⟩
  have all (j : ℕ) (s : State q n (2*T)) (h : safe T s) : safe T (ticks (step M x) j s) := by
    induction j generalizing s with
    | zero => exact h
    | succ j ih => exact ih _ (next_safe M x T s h)
  intro j; have bound := safe_le T _ (all j _ start)
  change bitCost (afterTicks M x T j) ≤ _ at bound
  exact bound.trans_eq (by congr 1; omega)

private inductive TreeWin {C : Type} (f : C → Bool ⊕ (Bool × (Bool → C))) : C → Prop where
  | halt {c} (h : f c = .inl true) : TreeWin f c
  | one {c ch} (h : f c = .inr (true,ch)) (b : Bool) (child : TreeWin f (ch b)) : TreeWin f c
  | both {c ch} (h : f c = .inr (false,ch)) (children : ∀ b, TreeWin f (ch b)) : TreeWin f c
private def within {C : Type} (f : C → Bool ⊕ (Bool × (Bool → C))) (d : ℕ) (c : C) : Prop :=
  match f c with
  | .inl _ => True
  | .inr (_,ch) => match d with | 0 => False | k+1 => ∀ b, within f k (ch b)

/-- **Finite accepting-tree semantics without a clock.**
There is a finite proof tree rooted at the configuration. Its leaves halt with acceptance;
an existential fork needs a proof for one successor, a universal fork needs both. A cycle is
not a proof tree. No arbitrary timeout verdict occurs in this specification.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. Here machine acceptance is
independently defined by a finite tree. -/
@[no_expose] def wins {q n w} (M : Machine q) (x : Vector Bool n) (c : Config q n w) : Prop :=
  TreeWin (branch M x) c

/-- **Time promise on every branch of the local machine.**
A halting node meets every time allowance. A live node needs positive time and both children
must meet the remaining allowance, even if short-circuit evaluation skips one child.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The formal time promise
bounds every branch, including rejecting ones. -/
@[no_expose] def onTime {q n w} (M : Machine q) (x : Vector Bool n) (d : ℕ) (c : Config q n w) :=
  within (branch M x) d c
private theorem tree_cases {C : Type} (f : C → Bool ⊕ (Bool × (Bool → C))) (c : C) :
    TreeWin f c ↔ match f c with
    | .inl b => b = true
    | .inr (true,ch) => ∃ b, TreeWin f (ch b)
    | .inr (false,ch) => ∀ b, TreeWin f (ch b) := by
  constructor
  · intro h; cases h with
    | halt eq => simp [eq]
    | one eq b proof => simpa only [eq] using Exists.intro b proof
    | both eq all => simpa only [eq] using all
  · intro h; cases eq : f c with
    | inl b => rw [eq] at h; exact .halt (by simpa [h] using eq)
    | inr p => obtain ⟨op,ch⟩ := p; cases op <;> rw [eq] at h
               · exact .both eq h
               · obtain ⟨b,proof⟩ := h; exact .one eq b proof
private theorem time_correct {q n w} (M : Machine q) (x : Vector Bool n) (d : ℕ) (c : Config q n w)
    (h : onTime M x d c) : accepts M x d c = true ↔ wins M x c := by
  unfold wins; rw [tree_cases]; induction d generalizing c with
  | zero => cases e : branch M x c with
    | inl b => simp [accepts,e]
    | inr p => obtain ⟨op,ch⟩ := p; simp [onTime,within,e] at h
  | succ d ih =>
    cases e : branch M x c with
    | inl b => simp [accepts,e]
    | inr p =>
      obtain ⟨op,ch⟩ := p
      have child (b : Bool) : onTime M x d (ch b) := by
        unfold onTime at h; rw [within,e] at h; exact h b
      have test (b : Bool) : accepts M x d (ch b) = true ↔ TreeWin (branch M x) (ch b) :=
        (ih _ (child b)).trans (tree_cases ..).symm
      rw [accepts,e]; cases op <;> simp [choose,Bool.forall_bool,Bool.exists_bool,test]

/-- **At the proven deterministic deadline the answer matches unclocked tree acceptance.**
If all source branches halt within the horizon, the designated simulator state at exactly
$3\,2^T-2$ macrosteps has an empty stack and a Boolean verdict. It is true iff the start has
a finite accepting proof tree. Thus the artificial false verdict for a live timeout has no
effect under the time promise. The simulator may instead stop on its first such final state.

Source: Arora and Barak, 8 January 2007 joint draft, §5.3–5.3.1, pp. 95–96, Theorem 5.12,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source evaluates bounded alternating computations recursively. The concrete deadline and
its agreement with accepting-tree semantics are proved here. -/
theorem deadline {q n} (M : Machine q) (x : Vector Bool n) (T : ℕ) :
    let c : Config q n (2*T) := (M.start,0,⟨T,by omega⟩,Vector.replicate _ false)
    onTime M x T c → ∃ b : Bool, afterTicks M x T (3*2^T-2) = (.inl b,[]) ∧
      (b = true ↔ wins M x c) := by
  intro c ht; obtain ⟨j,le,eq⟩ := (simulate M x T).1
  refine ⟨accepts M x T c,?_,time_correct M x T c ht⟩
  have hold (k : ℕ) (b : Bool) : ticks (step (w := 2*T) M x) k (.inl b,[]) = (.inl b,[]) := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [ticks,step,List.isEmpty_nil,ite_true] using ih
  unfold afterTicks at eq ⊢
  rw [show 3*2^T-2 = j + (3*2^T-2-j) by omega,ticks_add,eq,hold]

end Cslib.Complexity.AlternatingStack
