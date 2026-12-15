/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Std

/-!
# Tree semantics for recursive copying collection

Pointers distinguish atoms from heap cells. `Represents` unfolds a heap into a finite binary
value, permitting shared DAGs but excluding cycles on the represented paths. Recursive copying
uses an immutable source and a destination that grows by fresh allocations. Cells below `mark`
are retained, assuming their children are also old and the destination agrees with the source
on that region. There is no forwarding table: repeated visits can duplicate a shared cell.

`collect_frame` preserves existing destination cells and all addresses below `mark`.
`collect_preserves` preserves tree contents, not cons-cell identity. `relocation_preserves`
handles address remapping under an explicit edge-image hypothesis.

This is an original formalization by jcguu95, motivated by the recursive collector in
[Sector Lisp's C reference](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/lisp.c).
It is an independent abstract model with upward-growing natural addresses, not a refinement
proof for that C program, its arithmetic, physical compaction or the 8086 binary.
-/
@[expose] public section

namespace Cslib.GarbageCollection.RecursiveCopying

/-- An atom identifier or a heap-cell address. -/
inductive Ptr where
  | atom : Nat → Ptr
  | cell : Nat → Ptr
  deriving DecidableEq, Repr

/-- Finite tree contents observed independently of cons-cell addresses. -/
inductive Value where
  | atom : Nat → Value
  | cons : Value → Value → Value
  deriving DecidableEq, Repr

/-- The two pointers stored in a cons cell. -/
abbrev Cell := Ptr × Ptr
/-- A partial heap indexed by natural-number addresses. -/
abbrev Heap := Nat → Option Cell

/-- A finite unfolding of a pointer into tree contents in a fixed heap. -/
inductive Represents (h : Heap) : Ptr → Value → Prop where
  | atom (s) : Represents h (.atom s) (.atom s)
  | cons {a : Nat} {p q : Ptr} {x y : Value} : h a = some (p, q) →
      Represents h p x → Represents h q y → Represents h (.cell a) (.cons x y)

/-- Extending a heap never changes a previously allocated cell. -/
def Extends (h k : Heap) : Prop := ∀ a c, h a = some c → k a = some c

/-- Every heap extends itself. -/
theorem extends_refl (h : Heap) : Extends h h := fun _ _ hc => hc

/-- Heap extension is transitive. -/
theorem extends_trans {h k l : Heap} (hk : Extends h k) (kl : Extends k l) :
    Extends h l := fun a c hc => kl a c (hk a c hc)

theorem represents_mono {h k : Heap} (hk : Extends h k)
    {p : Ptr} {v : Value} (hv : Represents h p v) : Represents k p v := by
  induction hv with
  | atom s => exact .atom s
  | cons hc _ _ ihp ihq => exact .cons (hk _ _ hc) ihp ihq

/-- The representation gives a unique tree value, even when the heap shares cells. -/
theorem represents_unique {h : Heap} {p : Ptr} {x y : Value}
    (hx : Represents h p x) (hy : Represents h p y) : x = y := by
  induction hx generalizing y with
  | atom s => cases hy; rfl
  | cons hc hp hq ihp ihq =>
    cases hy with
    | cons hc' hp' hq' =>
      have he := Option.some.inj (hc.symm.trans hc')
      cases he
      rw [ihp hp', ihq hq']

/-- An atom, or a cell whose address is strictly below the saved mark. -/
def OldPtr (mark : Nat) : Ptr → Prop
  | .atom _ => True
  | .cell a => a < mark

/-- Every source cell below the mark points only to atoms or cells below the mark. -/
def OldClosed (src : Heap) (mark : Nat) : Prop :=
  ∀ a p q, a < mark → src a = some (p, q) → OldPtr mark p ∧ OldPtr mark q

/-- Agreement of the source and destination at every address below the mark. -/
def OldAgree (src dst : Heap) (mark : Nat) : Prop :=
  ∀ a, a < mark → dst a = src a

theorem represents_old {src dst : Heap} {mark : Nat}
    (closed : OldClosed src mark) (agree : OldAgree src dst mark)
    {p : Ptr} {v : Value} (hv : Represents src p v) (old : OldPtr mark p) :
    Represents dst p v := by
  induction hv with
  | atom s => exact .atom s
  | @cons a p q x y hc hp hq ihp ihq =>
    have children := closed a p q old hc
    exact .cons ((agree a old).trans hc) (ihp children.1) (ihq children.2)

/-- Write one cons cell, leaving every other address unchanged. -/
def write (h : Heap) (a : Nat) (c : Cell) : Heap :=
  fun b => if b = a then some c else h b

theorem write_here (h : Heap) (a : Nat) (c : Cell) : write h a c a = some c := by
  simp [write]

theorem write_extends {h : Heap} {a : Nat} (fresh : h a = none) (c : Cell) :
    Extends h (write h a c) := by
  intro b d hd
  have ne : b ≠ a := by
    intro he
    subst b
    rw [fresh] at hd
    cases hd
  simp [write, ne, hd]

theorem oldAgree_mono {src h k : Heap} {mark : Nat}
    (agree : OldAgree src h mark) (hk : ∀ a, a < mark → k a = h a) :
    OldAgree src k mark := fun a ha => (hk a ha).trans (agree a ha)

/-- Execution relation for recursive copying, with a fresh final allocation.
The source is fixed; repeated visits to a shared new cell allocate separate copies.
No semantic preservation premise is hidden in this relation. -/
inductive Collect (src : Heap) (mark : Nat) : Heap → Ptr → Heap → Ptr → Prop where
  | atom (h s) : Collect src mark h (.atom s) h (.atom s)
  | old (h a) : a < mark → Collect src mark h (.cell a) h (.cell a)
  | copy {h h₁ h₂ : Heap} {a : Nat} {p q p' q' : Ptr} {n : Nat} :
      mark ≤ a → src a = some (p, q) →
      Collect src mark h p h₁ p' → Collect src mark h₁ q h₂ q' →
      h₂ n = none → mark ≤ n →
      Collect src mark h (.cell a) (write h₂ n (p', q')) (.cell n)

/-- Every copying execution preserves already allocated destination cells
and the entire old region, including unallocated addresses in that region. -/
theorem collect_frame {src : Heap} {mark : Nat} {h k : Heap} {p q : Ptr}
    (run : Collect src mark h p k q) :
    Extends h k ∧ (∀ a, a < mark → k a = h a) := by
  induction run with
  | atom => exact ⟨extends_refl _, fun _ _ => rfl⟩
  | old => exact ⟨extends_refl _, fun _ _ => rfl⟩
  | @copy h h₁ h₂ a p q p' q' n ha hc rp rq fresh hn ihp ihq =>
    refine ⟨extends_trans ihp.1 (extends_trans ihq.1 (write_extends fresh _)), ?_⟩
    intro b hb
    have ne : b ≠ n := by omega
    simp only [write, ite_eq_right ne]
    exact (ihq.2 b hb).trans (ihp.2 b hb)

/-- Recursive copying preserves a represented finite tree if old source cells only point to old
objects and the initial destination agrees with the source below `mark`. The execution supplies
fresh allocations. Shared DAGs are allowed; preservation of cons-cell identity is not asserted. -/
theorem collect_preserves {src : Heap} {mark : Nat}
    (closed : OldClosed src mark) {h k : Heap} {p q : Ptr}
    (run : Collect src mark h p k q) (agree : OldAgree src h mark)
    {v : Value} (hv : Represents src p v) : Represents k q v := by
  induction run generalizing v with
  | atom => cases hv; exact .atom _
  | old h a ha => exact represents_old closed agree hv ha
  | @copy h h₁ h₂ a p q p' q' n ha hc rp rq fresh hn ihp ihq =>
    cases hv with
    | cons hc' hp hq =>
      have he := Option.some.inj (hc.symm.trans hc')
      cases he
      have vp := ihp agree hp
      have agree₁ := oldAgree_mono agree (collect_frame rp).2
      have vq := ihq agree₁ hq
      have extension := write_extends fresh (p', q')
      exact .cons (write_here h₂ n (p', q'))
        (represents_mono (extends_trans (collect_frame rq).1 extension) vp)
        (represents_mono extension vq)

/-- Map cell addresses while retaining atom identifiers. -/
def mapPtr (f : Nat → Nat) : Ptr → Ptr
  | .atom s => .atom s
  | .cell a => .cell (f a)

/-- Translating every source cell edge along an address map preserves each represented finite
tree. The edge-image hypothesis suffices; injectivity or physical memory safety is not asserted. -/
theorem relocation_preserves {h k : Heap} (f : Nat → Nat)
    (image : ∀ a p q, h a = some (p, q) →
      k (f a) = some (mapPtr f p, mapPtr f q))
    {p : Ptr} {v : Value} (hv : Represents h p v) : Represents k (mapPtr f p) v := by
  induction hv with
  | atom s => exact .atom s
  | cons hc _ _ ihp ihq => exact .cons (image _ _ _ hc) ihp ihq

/-- Atom equality is invariant under address relocation. -/
theorem relocation_atom_eq (f : Nat → Nat) (x y : Nat) :
    (mapPtr f (.atom x) = mapPtr f (.atom y)) ↔ x = y := by
  simp [mapPtr]

end Cslib.GarbageCollection.RecursiveCopying
