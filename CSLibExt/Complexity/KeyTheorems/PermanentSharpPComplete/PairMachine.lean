/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairSpec
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-!
# The pair stage of the grid-matrix emitter: the machine

A component machine on Boolean stacks. It copies its input `x` onto two stacks `I` and `J`. For
each item read from `I` (descriptor `d` into the label, coordinates into counters `cn`), it walks
the whole of `J`, reading each item (descriptor `e` into the label, each coordinate into a
counter `cm` that it compares with the matching `cn`), pushes the bit of the rule for the pair
on `buf` and keeps the walked bits on `Jb`, from which `J` is restored. Finally `buf` is moved
onto the output and the item count is written in unary on top.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

instance : Fintype Cmp := ⟨{.lt, .eq, .succ, .gt}, by intro c; cases c <;> simp⟩

/-- Coordinates of an item. -/
inductive Co | a | b | c
  deriving DecidableEq

instance : Fintype Co := ⟨{.a, .b, .c}, by intro x; cases x <;> simp⟩

/-- Stacks. -/
inductive K | inp | tmp | I | J | Jb | cn (x : Co) | cm (x : Co) | ta | tb | n | buf | out
  deriving DecidableEq

instance : Fintype K where
  elems := {.inp, .tmp, .I, .J, .Jb, .cn .a, .cn .b, .cn .c, .cm .a, .cm .b, .cm .c, .ta, .tb, .n,
    .buf, .out}
  complete k := by rcases k with _ | _ | _ | _ | _ | x | x | _ <;> (try cases x) <;> simp

/-- Labels; `D` bounds the descriptor codes read into the finite control. -/
inductive Lab (D : ℕ)
  | cp1 | cp2 | top
  | od (i : Fin (D + 1))
  | oc (d : Fin (D + 1)) (x : Co)
  | inc (d : Fin (D + 1))
  | wtop (d : Fin (D + 1))
  | wd (d i : Fin (D + 1))
  | wc (d e : Fin (D + 1)) (x : Co) (p q : Cmp)
  | cs (d e : Fin (D + 1)) (x : Co) (p q : Cmp)
  | cA (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (o : Ordering)
  | cB (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (o : Ordering)
  | dc (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (o : Ordering)
  | cs2 (d e : Fin (D + 1)) (x : Co) (p q : Cmp)
  | cA2 (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (o : Ordering)
  | cB2 (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (o : Ordering)
  | dc2 (d e : Fin (D + 1)) (x : Co) (p q : Cmp) (o : Ordering)
  | fin (d e : Fin (D + 1)) (x : Co) (p q r : Cmp)
  | em (d e : Fin (D + 1)) (p q r : Cmp)
  | rs
  | cl (x : Co)
  | f1 | f2 | f3 | done
  deriving DecidableEq

variable {D : ℕ}

/-- Parameters of a label. -/
abbrev LabArgs (D : ℕ) := Fin 25 × Fin (D + 1) × Fin (D + 1) × Co × Cmp × Cmp × Cmp × Ordering

/-- Every label from its tag and parameters. -/
def ofArgs : LabArgs D → Lab D
  | (t, d, e, x, p, q, r, o) =>
    match t.val with
    | 0 => .cp1 | 1 => .cp2 | 2 => .top | 3 => .od d | 4 => .oc d x | 5 => .inc d
    | 6 => .wtop d | 7 => .wd d e | 8 => .wc d e x p q | 9 => .cs d e x p q
    | 10 => .cA d e x p q o | 11 => .cB d e x p q o | 12 => .dc d e x p q o
    | 13 => .cs2 d e x p q | 14 => .cA2 d e x p q o | 15 => .cB2 d e x p q o
    | 16 => .dc2 d e x p q o | 17 => .fin d e x p q r | 18 => .em d e p q r | 19 => .rs
    | 20 => .cl x | 21 => .f1 | 22 => .f2 | 23 => .f3 | _ => .done

theorem ofArgs_surjective : Function.Surjective (ofArgs (D := D)) := by
  intro l
  cases l with
  | cp1 => exact ⟨(0, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | cp2 => exact ⟨(1, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | top => exact ⟨(2, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | od d => exact ⟨(3, d, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | oc d x => exact ⟨(4, d, 0, x, .lt, .lt, .lt, .lt), rfl⟩
  | inc d => exact ⟨(5, d, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | wtop d => exact ⟨(6, d, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | wd d e => exact ⟨(7, d, e, .a, .lt, .lt, .lt, .lt), rfl⟩
  | wc d e x p q => exact ⟨(8, d, e, x, p, q, .lt, .lt), rfl⟩
  | cs d e x p q => exact ⟨(9, d, e, x, p, q, .lt, .lt), rfl⟩
  | cA d e x p q o => exact ⟨(10, d, e, x, p, q, .lt, o), rfl⟩
  | cB d e x p q o => exact ⟨(11, d, e, x, p, q, .lt, o), rfl⟩
  | dc d e x p q o => exact ⟨(12, d, e, x, p, q, .lt, o), rfl⟩
  | cs2 d e x p q => exact ⟨(13, d, e, x, p, q, .lt, .lt), rfl⟩
  | cA2 d e x p q o => exact ⟨(14, d, e, x, p, q, .lt, o), rfl⟩
  | cB2 d e x p q o => exact ⟨(15, d, e, x, p, q, .lt, o), rfl⟩
  | dc2 d e x p q o => exact ⟨(16, d, e, x, p, q, .lt, o), rfl⟩
  | fin d e x p q r => exact ⟨(17, d, e, x, p, q, r, .lt), rfl⟩
  | em d e p q r => exact ⟨(18, d, e, .a, p, q, r, .lt), rfl⟩
  | rs => exact ⟨(19, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | cl x => exact ⟨(20, 0, 0, x, .lt, .lt, .lt, .lt), rfl⟩
  | f1 => exact ⟨(21, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | f2 => exact ⟨(22, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | f3 => exact ⟨(23, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩
  | done => exact ⟨(24, 0, 0, .a, .lt, .lt, .lt, .lt), rfl⟩

noncomputable instance : Fintype (Lab D) := Fintype.ofSurjective ofArgs ofArgs_surjective

/-- Saturating successor in `Fin (D + 1)`. -/
def sat (i : Fin (D + 1)) : Fin (D + 1) := ⟨min (i.val + 1) D, by omega⟩

/-- Saturating addition of a natural number. -/
def satAdd (i : Fin (D + 1)) (n : ℕ) : Fin (D + 1) := ⟨min (i.val + n) D, by omega⟩

/-- Pop a bit of `src`: on a one go to `t`, otherwise (a zero or an empty stack) to `nx`. -/
def rdL (src : K) (t nx : Lab D) : TM2.Stmt (fun _ : K => Bool) (Lab D) Bool :=
  .pop src (fun _ o => o == some true) (.branch id (.goto fun _ => t) (.goto fun _ => nx))

/-- As `rdL`, pushing a one onto `k` for every one read. -/
def rdC (src k : K) (t nx : Lab D) : TM2.Stmt (fun _ : K => Bool) (Lab D) Bool :=
  .pop src (fun _ o => o == some true)
    (.branch id (.push k (fun _ => true) (.goto fun _ => t)) (.goto fun _ => nx))

/-- Pop a bit of `J`, keeping it on `Jb`: on a one go to `t`, otherwise to `nx`. -/
def rdJL (t nx : Lab D) : TM2.Stmt (fun _ : K => Bool) (Lab D) Bool :=
  .peek .J (fun _ o => o.isSome) (.branch id
    (.pop .J (fun _ o => o.getD false) (.push .Jb id
      (.branch id (.goto fun _ => t) (.goto fun _ => nx))))
    (.goto fun _ => nx))

/-- As `rdJL`, pushing a one onto `k` for every one read. -/
def rdJC (k : K) (t nx : Lab D) : TM2.Stmt (fun _ : K => Bool) (Lab D) Bool :=
  .peek .J (fun _ o => o.isSome) (.branch id
    (.pop .J (fun _ o => o.getD false) (.push .Jb id
      (.branch id (.push k (fun _ => true) (.goto fun _ => t)) (.goto fun _ => nx))))
    (.goto fun _ => nx))

/-- The next outer coordinate. -/
def nextO (d : Fin (D + 1)) : Co → Lab D
  | .a => .oc d .b
  | .b => .oc d .c
  | .c => .inc d

/-- After comparing coordinate `x` with result `r`. -/
def nextC (d e : Fin (D + 1)) (p q r : Cmp) : Co → Lab D
  | .a => .wc d e .b r q
  | .b => .wc d e .c p r
  | .c => .em d e p q r

/-- After clearing counter `x`. -/
def nextCl : Co → Lab D
  | .a => .cl .b
  | .b => .cl .c
  | .c => .top

/-- The result of the second comparison (coordinate minus one against the first). -/
def succCmp : Ordering → Cmp
  | .lt => .lt
  | .eq => .succ
  | .gt => .gt

/-- The program, for a rule `f`. -/
def prog (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool) : Lab D → TM2.Stmt (fun _ : K => Bool) (Lab D) Bool
  | .cp1 => moveB .inp .tmp some id .cp1 .cp2
  | .cp2 => .peek .tmp (fun _ o => o.isSome) (.branch id
      (.pop .tmp (fun _ o => o.getD false) (.push .I id (.push .J id (.goto fun _ => .cp2))))
      (.goto fun _ => .top))
  | .top => .peek .I (fun _ o => o.isSome) (.branch id (.goto fun _ => .od 0) (.goto fun _ => .f1))
  | .od i => rdL .I (.od (sat i)) (.oc i .a)
  | .oc d x => rdC .I (.cn x) (.oc d x) (nextO d x)
  | .inc d => .push .n (fun _ => true) (.goto fun _ => .wtop d)
  | .wtop d => .peek .J (fun _ o => o.isSome)
      (.branch id (.goto fun _ => .wd d 0) (.goto fun _ => .rs))
  | .wd d i => rdJL (.wd d (sat i)) (.wc d i .a .eq .eq)
  | .wc d e x p q => rdJC (.cm x) (.wc d e x p q) (.cs d e x p q)
  | .cs d e x p q => cmpStep (.cm x) (.cn x) .ta .tb true true (.cs d e x p q)
      (.cA d e x p q .lt) (.cA d e x p q .eq) (.cA d e x p q .gt)
  | .cA d e x p q o => xfer .ta [⟨.cm x, true⟩] (.cA d e x p q o) (.cB d e x p q o)
  | .cB d e x p q o => xfer .tb [⟨.cn x, true⟩] (.cB d e x p q o) (.dc d e x p q o)
  | .dc d e x p q o => match o with
      | .lt => .goto fun _ => .fin d e x p q .lt
      | .eq => .goto fun _ => .fin d e x p q .eq
      | .gt => .pop (.cm x) (fun s _ => s) (.goto fun _ => .cs2 d e x p q)
  | .cs2 d e x p q => cmpStep (.cm x) (.cn x) .ta .tb true true (.cs2 d e x p q)
      (.cA2 d e x p q .lt) (.cA2 d e x p q .eq) (.cA2 d e x p q .gt)
  | .cA2 d e x p q o => xfer .ta [⟨.cm x, true⟩] (.cA2 d e x p q o) (.cB2 d e x p q o)
  | .cB2 d e x p q o => xfer .tb [⟨.cn x, true⟩] (.cB2 d e x p q o) (.dc2 d e x p q o)
  | .dc2 d e x p q o => .goto fun _ => .fin d e x p q (succCmp o)
  | .fin d e x p q r => xfer (.cm x) [] (.fin d e x p q r) (nextC d e p q r x)
  | .em d e p q r => .push .buf (fun _ => f d.val e.val p q r) (.goto fun _ => .wtop d)
  | .rs => moveB .Jb .J some id .rs (.cl .a)
  | .cl x => xfer (.cn x) [] (.cl x) (nextCl x)
  | .f1 => moveB .buf .out some id .f1 .f2
  | .f2 => .push .out (fun _ => false) (.goto fun _ => .f3)
  | .f3 => xfer .n [⟨.out, true⟩] .f3 .done
  | .done => .halt

/-! ### Stack contents -/

/-- The contents of all stacks. -/
structure W where
  /-- Input. -/
  inp : List Bool
  /-- Copy buffer. -/
  tmp : List Bool
  /-- Outer items. -/
  I : List Bool
  /-- Inner items. -/
  J : List Bool
  /-- Walked inner bits. -/
  Jb : List Bool
  /-- Outer coordinates. -/
  cn : Co → List Bool
  /-- Inner coordinates. -/
  cm : Co → List Bool
  /-- Comparison scratch. -/
  ta : List Bool
  /-- Comparison scratch. -/
  tb : List Bool
  /-- Item count. -/
  n : List Bool
  /-- Pair bits, last first. -/
  buf : List Bool
  /-- Output. -/
  out : List Bool

/-- The stack function of a `W`. -/
def W.S (w : W) : ∀ _ : K, List Bool
  | .inp => w.inp
  | .tmp => w.tmp
  | .I => w.I
  | .J => w.J
  | .Jb => w.Jb
  | .cn x => w.cn x
  | .cm x => w.cm x
  | .ta => w.ta
  | .tb => w.tb
  | .n => w.n
  | .buf => w.buf
  | .out => w.out

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine
