/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Log

/-! # Complementary buffer zones for shifting a simulated tape

Level zero holds two symbols across its two banks. Each symbol at the next level is a pair of
symbols of the preceding level. Both banks are ordered nearest-first. The potential weights an
unbalanced level by both its width and its distance from the outer boundary.
-/

@[expose] public section
namespace Cslib.Complexity.PairedZones

/-- **The three occupancies of two complementary tape zones.**
Store two chunks in total: two on the left, one per side, or two on the right. On either side
the nearer chunk comes first. A chunk may contain ordinary machine blanks; it is not a hole.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. The three paired
occupancy cases encode that invariant. -/
inductive PairZone (α : Type) where
  | left (a b : α)
  | split (a b : α)
  | right (a b : α)
  deriving DecidableEq, Repr

/-- **Nested representation of a finite tape window.**
At depth $d+1$ the innermost zone holds two single symbols. The remaining $d$ zones hold
ordered pairs, pairs of pairs, and so on. The central scanned symbol is separate. No list of
all tape cells is used by the shift algorithm.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. The nested
finite window representation is specified here. -/
def Banks (α : Type) : ℕ → Type
  | 0 => Unit
  | d+1 => PairZone α × Banks (α × α) d

private def face {α} (forward : Bool) (z : PairZone α) := if forward then z else match z with
  | .left a b => .right a b | .right a b => .left a b | .split a b => .split b a
private def rights {α} : PairZone α → List α
  | .left .. => [] | .split _ b => [b] | .right a b => [a,b]
private theorem twice {α} (b : Bool) (z : PairZone α) : face b (face b z) = z := by
  cases b <;> cases z <;> rfl
private def flatten {α} (w : List (α × α)) := w.flatMap fun p => [p.1,p.2]

/-- **Decode one side nearest symbol first.**
Read the right bank when the flag is true, the left bank otherwise. Expand each outer chunk
into its two constituents in order. This is the reference word for proving the shift correct,
not a preprocessing pass performed by a simulated head move.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. The nearest-
symbol-first decoding convention is defined here. -/
@[no_expose] def bank {α : Type} {d : ℕ} (dir : Bool) (s : Banks α d) : List α := match d with
  | 0 => []
  | _+1 => rights (face dir s.1) ++ flatten (bank dir s.2)

/-- **Move the simulated head and rebalance the touched zones.**
Push the newly written center symbol onto the side opposite the direction of motion. Take
one symbol from the moving side. If that side's first zone is empty, transfer a pair through
the next level and restore both inner zones to half occupancy. Return the new center, banks,
and touched volume (one unit at depth zero, twice as much per level outwards). Return none
exactly at the finite window boundary. Orient only the visited zones, not the entire tape.

Source: Arora–Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10
and the shift on pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is
zone-volume accounting, not a universal transition-table interpreter or a count of Lean steps. -/
@[no_expose] def move {α : Type} {d : ℕ} (dir : Bool) (x : α) (s : Banks α d) :
    Option (α × Banks α d × ℕ) := match d with
  | 0 => none
  | _+1 => match face dir s.1 with
    | .right r v => some (r,(face dir (.split x v),s.2),1)
    | .split l r => some (r,(face dir (.left x l),s.2),1)
    | .left a b => (move dir (a,b) s.2).map fun (p,z,c) =>
        (p.1,(face dir (.split x p.2),z),1+2*c)
private def off {α} : PairZone α → ℕ | .split .. => 0 | _ => 1
private def potential {α : Type} {d : ℕ} (s : Banks α d) : ℕ := match d with
  | 0 => 0 | k+1 => (2*k+1)*off s.1+2*potential s.2
private theorem step_aux {α : Type} {d : ℕ} (dir : Bool) (x : α) (s : Banks α d) :
    match move dir x s with
    | none => bank dir s = []
    | some (y,z,c) => bank dir s = y :: bank dir z ∧ bank (!dir) z = x :: bank (!dir) s ∧
      c + potential z ≤ 2*d + potential s := by
  induction d generalizing α with
  | zero => rfl
  | succ d ih =>
    obtain ⟨sl,tail⟩ := s
    have flip {v : PairZone α} (e : face dir sl = v) : sl = face dir v := by
      rw [←e,twice]
    simp only [move]; cases e : face dir sl with
    | right r v =>
      rw [flip e]; cases dir <;> simp [bank,potential,face,rights,off] <;> omega
    | split l r =>
      rw [flip e]; cases dir <;> simp [bank,potential,face,rights,off] <;> omega
    | left a b =>
      have spec := ih (a,b) tail
      cases h : move dir (a,b) tail with
      | none => simp [h] at spec ⊢; simp [bank,e,rights,spec,flatten]
      | some z =>
        obtain ⟨⟨u,v⟩,z,c⟩ := z
        simp only [h] at spec
        obtain ⟨p,q,cost⟩ := spec
        rw [flip e]; cases dir <;> simp only [Bool.not_false,Bool.not_true] at q <;>
          simp [h,bank,potential,face,off,rights,p,q,flatten] <;> omega

/-- **A successful shift has exactly the decoded tape effect; failure means an empty bank.**
For either direction, the popped symbol was first on the moving side and the written symbol
becomes first on the other side. All farther symbols keep their order. When the finite window
has no symbol in the chosen direction the implementation reports failure, and only then.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. The exact tape-
order and boundary conditions are proved here. -/
theorem shift_spec {α : Type} {d : ℕ} (dir : Bool) (x : α) (s : Banks α d) :
    (move dir x s = none ↔ bank dir s = []) ∧ ∀ y z c, move dir x s = some (y,z,c) →
      bank dir s = y :: bank dir z ∧ bank (!dir) z = x :: bank (!dir) s := by
  have h := step_aux dir x s; cases e : move dir x s with
  | none => simp [e] at h; simp [h]
  | some v =>
    obtain ⟨y,z,c⟩ := v; simp only [e] at h
    simp only [h.1,reduceCtorEq,Option.some.injEq,Prod.mk.injEq,and_imp,
      forall_apply_eq_imp_iff₂,forall_apply_eq_imp_iff,forall_eq']
    exact ⟨trivial,trivial,h.2.1⟩

/-- **A centered window with a blank in every occupied slot.**
Prepare one chunk on each side of every zone, initially filled with the given symbol, including
ordinary machine blanks. Each decoded bank then extends $2^d-1$ cells from the center.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. Here the
centered initial window is filled with blanks. -/
def centered {α : Type} (blank : α) (d : ℕ) : Banks α d := match d with
  | 0 => () | d+1 => (.split blank blank,centered (blank,blank) d)
private theorem center_prop {α : Type} (v : α) (d : ℕ) (b : Bool) :
    potential (centered v d) = 0 ∧ (bank b (centered v d)).length+1 = 2^d := by
  induction d generalizing α with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨p,h⟩ := ih (v,v)
    have fl {β} (w : List (β × β)) : (flatten w).length = 2*w.length := by
      induction w with | nil => rfl | cons p ws hi => simp [flatten] at *; omega
    constructor
    · simp [centered,potential,off,p]
    · cases b <;> simp only [centered,bank] <;> change ([_] ++ flatten _).length+1 = 2^(d+1) <;>
        rw [List.length_append,fl,Nat.pow_succ] <;> simp only [List.length_singleton] <;> omega

/-- **Run a sequence of directed writes on the paired window.**
Each operation writes one symbol to the current cell and moves one step left or right. Retain
the new center after the last move and sum the touched zone volumes over all moves. No symbol
value or restriction on direction changes enters the amortized bound.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. The operation on
a finite sequence of directed writes is defined here. -/
def run {α : Type} {d : ℕ} (s : Banks α d) (center : α) : List (Bool × α) →
    Option (α × Banks α d × ℕ)
  | [] => some (center,s,0)
  | (dir,x)::ops => do
    let (v,z,c) ← move dir x s
    let (y,t,k) ← run z v ops
    return (y,t,c+k)
private theorem run_aux {α d} (s : Banks α d) (y : α) (ops : List (Bool × α))
    (room : ∀ b, ops.length ≤ (bank b s).length) :
    ∃ v z c, run s y ops = some (v,z,c) ∧ c+potential z ≤ 2*d*ops.length+potential s := by
  induction ops generalizing s y with
  | nil => exact ⟨_,_,0,rfl,by omega⟩
  | cons p ops ih =>
    obtain ⟨b,x⟩ := p
    have step := step_aux b x s
    cases eq : move b x s with
    | none => simp only [eq] at step; have := room b; simp [step] at this
    | some w =>
      obtain ⟨v,z,c⟩ := w; simp only [eq] at step
      obtain ⟨f,r,bound⟩ := step
      have left := room b; rw [f,List.length_cons,List.length_cons] at left
      have right := room (!b); rw [List.length_cons] at right
      obtain ⟨last,t,k,res,cost⟩ := ih z v (fun e => by
        by_cases he : e = b
        · subst e; omega
        · have hn : e = !b := by cases b <;> cases e <;> first | rfl | contradiction
          rw [hn,r,List.length_cons]; omega)
      refine ⟨last,t,c+k,by simp [run,eq,res],?_⟩
      rw [List.length_cons,Nat.mul_succ]; omega

/-- **Logarithmically many zones suffice with linear cost per level over the whole trace.**
For $T$ directed writes choose $d=\lceil\log_2(T+1)\rceil$ paired zones. Starting centered,
no requested shift hits the boundary, and the aggregate touched volume is at most $2dT$.
A single carry may span many levels; the guarantee is for the sum over arbitrary reversals.
Each level-$i$ visit costs $2^i$ units of touched zone volume. A fixed number of scans of those
zones changes only the constant. The theorem does not count interpreter startup or table lookup.

Source: Arora and Barak, joint 8 January 2007 draft, §1.A, proof of Theorem 1.13, Figure 1.10,
pp. 37–38, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source organizes tape shifts into zones of geometrically increasing size. The depth and
the precise bound on charged zone volume are proved here for this window. -/
theorem trace_bound {α : Type} (blank : α) (ops : List (Bool × α)) :
    let d := Nat.clog 2 (ops.length+1)
    ∃ v z c, run (centered blank d) blank ops = some (v,z,c) ∧ c ≤ 2*d*ops.length := by
  let d := Nat.clog 2 (ops.length+1)
  have bound := Nat.le_pow_clog (by decide : 1 < 2) (ops.length+1)
  obtain ⟨v,z,c,eq,h⟩ := run_aux (centered blank d) blank ops (fun b => by
    have len := (center_prop blank d b).2; change _ ≤ 2^d at bound; omega)
  rw [(center_prop blank d true).1] at h
  exact ⟨v,z,c,eq,(Nat.le_add_right c _).trans h⟩

end Cslib.Complexity.PairedZones
