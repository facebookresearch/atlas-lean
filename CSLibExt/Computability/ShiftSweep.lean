/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-! # Simulating independent tape motion by sweeping common columns

A column contains one symbol per track. There is a single pivot, not one marker per simulated
head. From the pivot scan each half outwards to a fence, delaying the output by one column so
both neighbours are in hand. The scratch row is then read back on the return sweep.
-/
@[expose] public section
namespace Cslib.Computability.ShiftSweep

/-- **Column and motion types for independently moving tracks.**
A column of $k$ tracks carries $k$ symbols. A motion field gives each track a left move
(`some false`), a right move (`some true`), or a stationary step (`none`). A fixed finite tape
alphabet therefore gives a fixed finite column alphabet for a fixed number of tracks.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, Figure 1.9, p. 36,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source shifts packed tracks according to the intended head motions. The column and motion
types are specified here. -/
abbrev Column (k : ℕ) (A : Type) := Fin k → A
private abbrev D (k : ℕ) := Column k (Option Bool)

/-- **Shared pivot with two fenced rows of packed columns.**
Each side list starts next to the pivot and runs outwards. Beyond either fence every track
reads blank. An empty side is permitted, as are explicit blank columns inside the window.
Each track's independent logical head is represented at the same physical pivot.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, Figure 1.9, p. 36,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The finite window for the packed-track construction is defined here. -/
abbrev Window (k : ℕ) (A : Type) := List (Column k A) × Column k A × List (Column k A)

/-- **Read the tape relative to a simulated head.**
The current symbol is the pivot field. On side `false` (left) or `true` (right), index zero
is the adjacent cell; an index past the stored row reads the supplied blank symbol. This
decoding retains every interior hole; blank is a genuine tape symbol, not a deleted cell.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, Figure 1.9, p. 36,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The head-relative view used to compare the two representations is defined here. -/
def sides {k A} (blank : A) (w : Window k A) (right : Bool) (j : ℕ) : Column k A :=
  ((if right then w.2.2 else w.1)[j]?).getD (fun _ => blank)
private def choose {k A} (dir : D k) (side : Bool) (near here far : Column k A) : Column k A :=
  fun i => match dir i with | none => here i | some b => if b = side then far i else near i
-- With one column of latency the program consumes each incoming column exactly once. Its
-- scratch head writes one completed column on every continuing step, plus two at the fence.
private def stream {k A} (z : Column k A) (dir : D k) (side : Bool) (p c : Column k A) :
    List (Column k A) → List (Column k A) × ℕ
  | [] => ([choose dir side p c z,choose dir side c z z],2)
  | a::rest => let (tail,t) := stream z dir side c a rest
               (choose dir side p c a::tail,t+1)
private def sweep {k A} (z : Column k A) (dir : D k) (side : Bool) (p : Column k A) :
    List (Column k A) → List (Column k A) × ℕ
  | [] => ([choose dir side p z z],1) | c::cs => stream z dir side p c cs
private def takeC {A} (z : A) (r : List A) (j : ℕ) := r[j]?.getD z
private theorem sweep_cons {k A} (z : Column k A) (d : D k) (s : Bool) (p c : Column k A)
    (r : List (Column k A)) : sweep z d s p (c::r) =
    (choose d s p c (takeC z r 0)::(sweep z d s c r).1,(sweep z d s c r).2+1) := by
  cases r <;> rfl
private theorem swept {k A} (z : Column k A) (d : D k) (s : Bool) (p : Column k A)
    (r : List (Column k A)) : (sweep z d s p r).1.length = r.length+1 ∧
    (sweep z d s p r).2 = r.length+1 := by
  induction r generalizing p with | nil => exact ⟨rfl,rfl⟩ | cons c r ih => simp [sweep_cons,ih]
private theorem at_scan {k A} (z : Column k A) (d : D k) (s : Bool)
    (p : Column k A) (r : List (Column k A)) (j : ℕ) : takeC z (sweep z d s p r).1 j =
    choose d s (takeC z (p::r) j) (takeC z r j) (takeC z r (j+1)) := by
  induction r generalizing p j with
  | nil => cases j with
    | zero => rfl
    | succ j => funext i; cases e : d i <;> simp [takeC,sweep,choose,e]
  | cons c r ih => cases j with
    | zero => rw [sweep_cons]; rfl
    | succ j => rw [sweep_cons]; exact ih c j

-- The scratch head grows its written stack on the outward sweep; traversing it backwards
-- restores near-to-far order and copies the generated columns onto the destination row.
private def outward {k A} (z : Column k A) (d : D k) (s : Bool) (p c : Column k A) :
    List (Column k A) → List (Column k A) → List (Column k A) × ℕ
  | [],acc => (choose d s c z z :: choose d s p c z :: acc,2)
  | a::r,acc => let u := outward z d s c a r (choose d s p c a::acc); (u.1,u.2+1)
private theorem written {k A} (z : Column k A) (d : D k) (s : Bool) (p c : Column k A)
    (r acc : List (Column k A)) : outward z d s p c r acc =
      ((stream z d s p c r).1.reverse++acc,(stream z d s p c r).2) := by
  induction r generalizing p c acc with
  | nil => rfl
  | cons a r ih => simp [outward,stream,ih,List.append_assoc]
private def restore {A} : List A → List A → List A
  | [],acc => acc | a::r,acc => restore r (a::acc)
private theorem restored {A} (r acc : List A) : restore r acc = r.reverse++acc := by
  induction r generalizing acc with | nil => rfl | cons a r ih => simp [restore,ih]
private def copyRow {k A} (z : Column k A) (d : D k) (s : Bool) (p : Column k A) :
    List (Column k A) → List (Column k A) × ℕ
  | [] => ([choose d s p z z],1)
  | c::r => let tmp := outward z d s p c r []; (restore tmp.1 [],tmp.2)
private theorem copied {k A} (z : Column k A) (d : D k) (s : Bool) (p : Column k A)
    (r : List (Column k A)) : copyRow z d s p r = sweep z d s p r := by
  cases r with | nil => rfl | cons c r => simp [copyRow,written,restored,sweep]

/-- **Write at the pivot and shift different tracks in opposite directions.**
For each simulated tape supply its replacement symbol and motion. Use the rewritten pivot as
the initial neighbour for both scans. Emit a new center from its left/center/right neighbours
and emit one extra column at each fence, sufficient even for a step into previously blank tape.
The count is the number of scratch column writes by the scans, plus one for the new pivot;
reading back each newly written column requires one further visit per column.

Source: Figure 1.9 and its accompanying unbuffered shift construction in Arora–Barak, joint
8 January 2007 draft, §1.A, p. 36, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The particular streaming implementation and cost convention are supplied here. -/
@[no_expose] def shift {k A} (blank : A) (w : Window k A) (write : Column k A)
    (dir : Fin k → Option Bool) : Window k A × ℕ :=
  let z := fun _ => blank
  let L := copyRow z dir false write w.1; let R := copyRow z dir true write w.2.2
  let c := fun i => match dir i with | none => write i | some b => sides blank w b 0 i
  ((L.1,c,R.1),L.2+R.2+1)

/-- **Both full infinite side tapes after a shift agree with independent logical moves.**
For any packed window, blank, written column and arbitrary track motions, the new pivot is the
written symbol on a staying track or the former adjacent symbol on a moving track. A position
on either side receives its old value if stationary; moving toward that side pulls its next
farther symbol in. Moving away puts the written symbol at the nearest position and pulls each
other position from its predecessor. The equations apply even outside the stored window.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, Figure 1.9, p. 36,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source describes shifting whole tracks. The exact agreement at all relative positions is
proved here. -/
theorem shift_spec {k A} (blank : A) (w : Window k A) (write : Column k A)
    (dir : Fin k → Option Bool) :
    let w' := (shift blank w write dir).1
    (∀ i, w'.2.1 i = match dir i with | none => write i | some b => sides blank w b 0 i) ∧
    ∀ s j i, sides blank w' s j i = match dir i with
      | none => sides blank w s j i
      | some b => if b = s then sides blank w s (j+1) i else
          match j with | 0 => write i | h+1 => sides blank w s h i := by
  refine ⟨fun _ => rfl,?_⟩; intro s j i
  have scan := congrFun (at_scan (fun _ => blank) dir s write (if s then w.2.2 else w.1) j) i
  cases s <;> cases j <;> cases e : dir i <;> simpa [shift,copied,sides,takeC,choose,e] using scan

/-- **Bounded simulation of any independent-head transition table.**
Given an initial control state and packed work window, read the pivot column, use the provided
table to choose a next state, writes and independent directions, then apply the sweeps. A
missing transition stops immediately; zero fuel performs no inspection. Return the state,
window and cumulative number of column emissions: for each active step, the columns emitted by
the two side scans plus one for the new pivot, with copy-back not counted. The sequential
control table has finite domain whenever its state set and the fixed track alphabet are finite.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, Figure 1.9, p. 36,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The transition table and finite iteration convention for these unbuffered shifts are
specified here. -/
@[no_expose] def simulate {Q A : Type} {k : ℕ} (blank : A)
    (next : Q → Column k A → Option (Q × Column k A × (Fin k → Option Bool))) :
    ℕ → Q → Window k A → Q × Window k A × ℕ
  | 0,q,w => (q,w,0)
  | t+1,q,w => match next q w.2.1 with
    | none => (q,w,0)
    | some (v,wr,d) => let (p,c) := shift blank w wr d; let (a,b,h) := simulate blank next t v p
                       (a,b,h+c)
private def size {k A} (w : Window k A) := w.1.length+w.2.2.length+1
private theorem size_shift {k A} (blank : A) (w : Window k A) (wr : Column k A) (d : D k) :
    size (shift blank w wr d).1 = size w+2 ∧ (shift blank w wr d).2 = size w+2 := by
  simp [size,shift,copied,swept]; omega
private abbrev View (k : ℕ) (A : Type) := Column k A × (Bool → ℕ → Column k A)
private def view {k A} (blank : A) (w : Window k A) : View k A := (w.2.1,sides blank w)
private def move {k A} (w : View k A) (wr : Column k A) (d : D k) : View k A :=
  (fun i => match d i with | none => wr i | some b => w.2 b 0 i,
   fun s j i => match d i with | none => w.2 s j i | some b => if b = s then w.2 s (j+1) i else
     match j with | 0 => wr i | h+1 => w.2 s h i)
private theorem commutes {k A} (blank : A) (w : Window k A) (wr : Column k A) (d : D k) :
    view blank (shift blank w wr d).1 = move (view blank w) wr d := by
  obtain ⟨c,p⟩ := shift_spec blank w wr d
  exact Prod.ext (funext c) (funext fun s => funext fun j => funext (p s j))

/-- **Logical run on tapes whose heads move independently.**
Read a current column and two infinite relative streams per track. A transition rewrites the
center and moves each tape according to its own direction, or stops when the table says halt.
The result is the logical control, pivot symbols and complete side streams after at most the
supplied number of transitions. No finite-window assumption is needed by this reference run.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, Figure 1.9, p. 36,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
Here the source machine is interpreted by indexing each tape relative to its own head. -/
@[no_expose] def independent {Q A : Type} {k : ℕ}
    (next : Q → Column k A → Option (Q × Column k A × (Fin k → Option Bool))) :
    ℕ → Q → (Column k A × (Bool → ℕ → Column k A)) → Q × (Column k A × (Bool → ℕ → Column k A))
  | 0,q,w => (q,w)
  | t+1,q,w => match next q w.1 with
    | none => (q,w) | some (v,wr,d) => independent next t v (move w wr d)

/-- **The packed simulator preserves entire runs, with quadratic worst-case sweep volume.**
For every finite budget $T$, blank symbol, transition table, starting state and packed window
of width $W$ (including the pivot), the simulator returns the same state, center and infinite
relative tapes as the independent machine. It emits at most $T(W+T+1)$ columns, counting for
each active step the columns emitted by the two side scans and one new pivot, and not counting
copy-back. This is a column-volume bound for the simple unbuffered method, not the faster
amortized universal simulation or a bit-time bound with an unbounded number of tracks.

Source: Figure 1.9 and discussion of the cost of shifting entire tracks in Arora–Barak, joint
8 January 2007 draft, §1.A, p. 36, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The exact bound and comparison to independently indexed streams are supplied here. -/
theorem simulation {k Q A} (blank : A)
    (next : Q → Column k A → Option (Q × Column k A × (Fin k → Option Bool)))
    (t : ℕ) (q : Q) (w : Window k A) :
    let res := simulate blank next t q w
    (res.1,res.2.1.2.1,sides blank res.2.1) = independent next t q (w.2.1,sides blank w) ∧
    res.2.2 ≤ t*(w.1.length+w.2.2.length+1+t+1) := by
  change (_,view blank _) = independent next t q (view blank w) ∧ _ ≤ t*(size w+t+1)
  induction t generalizing w q with
  | zero => simp [simulate,independent]
  | succ t ih => cases e : next q w.2.1 with
    | none => simp [simulate,independent,view,e]
    | some v => obtain ⟨p,wr,d⟩ := v
                have h := ih p (shift blank w wr d).1; have sz := size_shift blank w wr d
                simp only [simulate,e,independent,view] at h ⊢
                change _ = independent next t p (move (view blank w) wr d) ∧ _ ≤ _
                rw [←commutes]; refine ⟨h.1,?_⟩; rw [sz.1] at h; rw [sz.2]; nlinarith only [h.2]

end Cslib.Computability.ShiftSweep
