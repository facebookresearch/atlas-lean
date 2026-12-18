/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Cells
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Fueled

/-!
# The pair-table step machine

The state of a machine that, for each fragment row, updates a table of cells over all pairs of
columns. One step moves or rotates a constant number of list elements, so `IsPolyTime.iterate`
runs it in polynomial time; padding in the certificate supplies the steps.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- A raw bit payload, encoded as itself. -/
structure RawBits where
  bits : List Bool

instance : BitstringEncoding RawBits :=
  ⟨{ encode := fun r => r.bits, decode := fun l => some ⟨l⟩, decode_encode := fun _ => rfl }⟩

theorem bitEncode_raw (r : RawBits) : bitEncode r = r.bits := rfl

/-- The pair-table machine's state. -/
structure St where
  rowsR : List (List E)
  inner : List E
  memo : List E
  pv : List E
  tabF : List Cell
  tabB : List Cell
  build : Bool
  bad : Bool
  fin : Bool
  fuel : RawBits

abbrev T := List (List E) × List E × List E × List E × List Cell × List Cell × Bool × Bool × Bool ×
  RawBits

def St.toT (s : St) : T :=
  (s.rowsR, s.inner, s.memo, s.pv, s.tabF, s.tabB, s.build, s.bad, s.fin, s.fuel)

def St.ofT (t : T) : St :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2⟩

theorem St.ofT_toT (s : St) : St.ofT s.toT = s := rfl
theorem St.toT_ofT (t : T) : (St.ofT t).toT = t := rfl

instance : BitstringEncoding St :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := T) l).map St.ofT
     decode_encode := fun s => by simp [St.ofT_toT] }⟩

theorem bitEncode_St (s : St) : bitEncode s = bitEncode s.toT := rfl

theorem rep_toT : Rep St.toT := ⟨_root_.id, isPolyTime_id, fun s => by simp [bitEncode_St]⟩
theorem rep_ofT : Rep St.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [bitEncode_St, St.toT_ofT]⟩

section Fields
variable {α : Type} [BitstringEncoding α]

theorem rep_ofT' {g : α → T} (hg : Rep g) : Rep (fun a => St.ofT (g a)) := Rep.comp hg rep_ofT

theorem rep_proj {β : Type} [BitstringEncoding β] {h : T → β} (hh : Rep h) :
    Rep (fun s : St => h s.toT) := Rep.comp rep_toT hh

end Fields

theorem rep_rowsR : Rep (fun s : St => s.rowsR) :=
  rep_proj (h := fun t => t.1) Rep.fst

theorem rep_inner : Rep (fun s : St => s.inner) :=
  rep_proj (h := fun t => t.2.1) (Rep.comp Rep.snd Rep.fst)

theorem rep_memo : Rep (fun s : St => s.memo) :=
  rep_proj (h := fun t => t.2.2.1) (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.fst)

theorem rep_pv : Rep (fun s : St => s.pv) :=
  rep_proj (h := fun t => t.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd)
      Rep.fst)

theorem rep_tabF : Rep (fun s : St => s.tabF) :=
  rep_proj (h := fun t => t.2.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd)
      Rep.snd) Rep.snd) Rep.fst)

theorem rep_tabB : Rep (fun s : St => s.tabB) :=
  rep_proj (h := fun t => t.2.2.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp (Rep.comp (Rep.comp Rep.snd
      Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.fst)

theorem rep_build : Rep (fun s : St => s.build) :=
  rep_proj (h := fun t => t.2.2.2.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp (Rep.comp (Rep.comp
      (Rep.comp Rep.snd Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.fst)

theorem rep_bad : Rep (fun s : St => s.bad) :=
  rep_proj (h := fun t => t.2.2.2.2.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp (Rep.comp (Rep.comp
      (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.fst)

theorem rep_fin : Rep (fun s : St => s.fin) :=
  rep_proj (h := fun t => t.2.2.2.2.2.2.2.2.1) (Rep.comp (Rep.comp (Rep.comp (Rep.comp (Rep.comp
      (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd)
      Rep.snd) Rep.fst)

theorem rep_fuel : Rep (fun s : St => s.fuel) :=
  rep_proj (h := fun t => t.2.2.2.2.2.2.2.2.2) (Rep.comp (Rep.comp (Rep.comp (Rep.comp (Rep.comp
      (Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd) Rep.snd)
      Rep.snd) Rep.snd)

theorem rep_bnot : Rep (fun b : Bool => !b) :=
  Rep.ofBounded _ 1 (by intro b; cases b <;> decide)

def bump' : List Bool × Bool × Bool → Bool × List Bool
  | ([], up, _) => (!up, [true])
  | (x :: t, up, neg) => (neg, if up == neg then t else true :: x :: t)

theorem bump_eq' (up neg : Bool) (mag : List Bool) : bump up neg mag = bump' (mag, up, neg) := by
  rcases mag with _ | ⟨x, t⟩ <;> cases up <;> cases neg <;> simp [bump, bump']

theorem rep_bump' : Rep bump' := by
  have hx : Rep (fun a : Bool × List Bool × (Bool × Bool) => a.1) := Rep.fst
  have ht : Rep (fun a : Bool × List Bool × (Bool × Bool) => a.2.1) :=
    Rep.comp Rep.snd Rep.fst
  have hq : Rep (fun a : Bool × List Bool × (Bool × Bool) => a.2.2) :=
    Rep.comp Rep.snd Rep.snd
  have hup : Rep (fun a : Bool × List Bool × (Bool × Bool) => a.2.2.1) := Rep.comp hq Rep.fst
  have hneg : Rep (fun a : Bool × List Bool × (Bool × Bool) => a.2.2.2) := Rep.comp hq Rep.snd
  have heq : Rep (fun q : Bool × Bool => q.1 == q.2) :=
    Rep.ofBounded _ 4 (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide)
  have h0 : Rep (fun q : Bool × Bool => (!q.1, [true])) :=
    Rep.pair (Rep.comp Rep.fst rep_bnot) (Rep.const [true])
  have hxt := Rep.comp (Rep.pair hx ht) Rep.cons
  have hbr := Rep.comp (Rep.pair (Rep.const true) hxt) Rep.cons
  have hc := Rep.comp (Rep.pair hup hneg) heq
  have h1 : Rep (fun a : Bool × List Bool × (Bool × Bool) =>
      (a.2.2.2, if a.2.2.1 == a.2.2.2 then a.2.1 else true :: a.1 :: a.2.1)) :=
    Rep.pair hneg (Rep.cond hc ht hbr)
  have := Rep.listCase h0 h1
  convert this using 1
  funext ⟨mag, up, neg⟩
  cases mag <;> rfl

abbrev P3 := E × E × Cell

theorem rep_beq : Rep (fun q : Bool × Bool => q.1 == q.2) :=
  Rep.ofBounded _ 4 (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide)

theorem rep_band : Rep (fun q : Bool × Bool => q.1 && q.2) :=
  Rep.ofBounded _ 4 (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide)

theorem rep_bor : Rep (fun q : Bool × Bool => q.1 || q.2) :=
  Rep.ofBounded _ 4 (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide)

theorem p_a : Rep (fun p : P3 => p.1) := Rep.fst
theorem p_b : Rep (fun p : P3 => p.2.1) := Rep.comp Rep.snd Rep.fst
theorem p_c : Rep (fun p : P3 => p.2.2) := Rep.comp Rep.snd Rep.snd
theorem p_a1 : Rep (fun p : P3 => p.1.1) := Rep.comp p_a Rep.fst
theorem p_a2 : Rep (fun p : P3 => p.1.2) := Rep.comp p_a Rep.snd
theorem p_b1 : Rep (fun p : P3 => p.2.1.1) := Rep.comp p_b Rep.fst
theorem p_b2 : Rep (fun p : P3 => p.2.1.2) := Rep.comp p_b Rep.snd
theorem c_skip : Rep (fun c : Cell => c.1) := Rep.fst
theorem c_same : Rep (fun c : Cell => c.2.1) := Rep.comp Rep.snd Rep.fst
theorem c_cov : Rep (fun c : Cell => c.2.2.1) := Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.fst
theorem c_neg : Rep (fun c : Cell => c.2.2.2.1) :=
  Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd) Rep.fst
theorem c_mag : Rep (fun c : Cell => c.2.2.2.2) :=
  Rep.comp (Rep.comp (Rep.comp Rep.snd Rep.snd) Rep.snd) Rep.snd
theorem p_skip : Rep (fun p : P3 => p.2.2.1) :=
  Rep.comp (f := fun p : P3 => p.2.2) (g := fun c : Cell => c.1) p_c c_skip
theorem p_same : Rep (fun p : P3 => p.2.2.2.1) :=
  Rep.comp (f := fun p : P3 => p.2.2) (g := fun c : Cell => c.2.1) p_c c_same
theorem p_cov : Rep (fun p : P3 => p.2.2.2.2.1) :=
  Rep.comp (f := fun p : P3 => p.2.2) (g := fun c : Cell => c.2.2.1) p_c c_cov
theorem p_neg : Rep (fun p : P3 => p.2.2.2.2.2.1) :=
  Rep.comp (f := fun p : P3 => p.2.2) (g := fun c : Cell => c.2.2.2.1) p_c c_neg
theorem p_mag : Rep (fun p : P3 => p.2.2.2.2.2.2) :=
  Rep.comp (f := fun p : P3 => p.2.2) (g := fun c : Cell => c.2.2.2.2) p_c c_mag

theorem rep_updCell : Rep (fun p : P3 => updCell p.1 p.2.1 p.2.2) := by
  have hnh := Rep.comp (Rep.pair (Rep.comp p_a1 rep_bnot) (Rep.comp p_b1 rep_bnot)) rep_band
  have hup := Rep.comp (Rep.pair p_a2 p_b2) rep_beq
  have hbump := Rep.comp (Rep.pair p_mag (Rep.pair hup p_neg)) rep_bump'
  have hb1 := Rep.comp hbump Rep.fst
  have hb2 := Rep.comp hbump Rep.snd
  have hnew := Rep.pair p_skip (Rep.pair p_same (Rep.pair (Rep.const true) (Rep.pair hb1 hb2)))
  have := Rep.cond hnh hnew p_c
  convert this using 1
  funext ⟨a, b, c⟩
  obtain ⟨s, sm, cv, ng, mg⟩ := c
  simp only [updCell, bump_eq']

theorem rep_mkCell : Rep (fun p : E × E × Bool => mkCell p.1 p.2.1 p.2.2) :=
  Rep.ofBounded _ 19 (by
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, f⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases f <;> decide)

/-! ### The step -/

/-- A placeholder entry for an empty list. -/
def eDef : E := (false, false)

/-- A placeholder cell for an empty table. -/
def blank : Cell := (true, true, false, false, [])

/-- A pivot is active and a partner remains. -/
def c1 (s : St) : Bool := !s.fin && !s.pv.isEmpty && !s.inner.isEmpty
/-- A pivot is active and no partner remains. -/
def c2 (s : St) : Bool := !s.fin && !s.pv.isEmpty && s.inner.isEmpty
/-- No pivot is active and entries remain. -/
def c3 (s : St) : Bool := !s.fin && s.pv.isEmpty && !s.inner.isEmpty
/-- The row is finished and another row waits. -/
def c4 (s : St) : Bool := !s.fin && s.pv.isEmpty && s.inner.isEmpty && !s.rowsR.isEmpty
/-- The last row is finished. -/
def c5 (s : St) : Bool := !s.fin && s.pv.isEmpty && s.inner.isEmpty && s.rowsR.isEmpty

def stCell (s : St) : Cell :=
  if s.build then mkCell (s.pv.headD eDef) (s.inner.headD eDef) s.memo.isEmpty
  else updCell (s.pv.headD eDef) (s.inner.headD eDef) (s.tabF.headD blank)

def nRowsR (s : St) : List (List E) := if c4 s then s.rowsR.tail else s.rowsR
def nInner (s : St) : List E :=
  if c1 s then s.inner.tail else if c2 s then s.memo.tail else if c4 s then s.rowsR.headD []
  else s.inner
def nMemo (s : St) : List E :=
  if c1 s then s.memo ++ [s.inner.headD eDef] else if c2 s || c4 s then [] else s.memo
def nPv (s : St) : List E :=
  if c2 s || c4 s then [] else if c3 s then [s.inner.headD eDef] else s.pv
def nTabF (s : St) : List Cell :=
  if c1 s && !s.build then s.tabF.tail else if c4 s || c5 s then s.tabB else s.tabF
def nTabB (s : St) : List Cell :=
  if c1 s then s.tabB ++ [stCell s] else if c4 s || c5 s then [] else s.tabB
def nBuild (s : St) : Bool := if c4 s then false else s.build
def nBad (s : St) : Bool :=
  s.bad || (c1 s && !s.build && s.tabF.isEmpty) || ((c4 s || c5 s) && !s.tabF.isEmpty)
def nFin (s : St) : Bool := s.fin || c5 s

/-- One step of the machine. -/
def tick1 (s : St) : St :=
  ⟨nRowsR s, nInner s, nMemo s, nPv s, nTabF s, nTabB s, nBuild s, nBad s, nFin s, s.fuel⟩

section Combinators
variable {α : Type} [BitstringEncoding α]

theorem rep_and {f g : α → Bool} (hf : Rep f) (hg : Rep g) : Rep (fun a => f a && g a) :=
  Rep.comp (Rep.pair hf hg) rep_band

theorem rep_or {f g : α → Bool} (hf : Rep f) (hg : Rep g) : Rep (fun a => f a || g a) :=
  Rep.comp (Rep.pair hf hg) rep_bor

theorem rep_not {f : α → Bool} (hf : Rep f) : Rep (fun a => !f a) := Rep.comp hf rep_bnot

end Combinators

theorem rep_pvE : Rep (fun s : St => s.pv.isEmpty) := Rep.comp rep_pv Rep.isEmpty
theorem rep_innerE : Rep (fun s : St => s.inner.isEmpty) := Rep.comp rep_inner Rep.isEmpty
theorem rep_rowsRE : Rep (fun s : St => s.rowsR.isEmpty) := Rep.comp rep_rowsR Rep.isEmpty
theorem rep_tabFE : Rep (fun s : St => s.tabF.isEmpty) := Rep.comp rep_tabF Rep.isEmpty
theorem rep_memoE : Rep (fun s : St => s.memo.isEmpty) := Rep.comp rep_memo Rep.isEmpty

theorem rep_c1 : Rep c1 := by
  have key := rep_and (rep_and (rep_not rep_fin) (rep_not rep_pvE)) (rep_not rep_innerE)
  exact key

theorem rep_c2 : Rep c2 := by
  have key := rep_and (rep_and (rep_not rep_fin) (rep_not rep_pvE)) rep_innerE
  exact key

theorem rep_c3 : Rep c3 := by
  have key := rep_and (rep_and (rep_not rep_fin) rep_pvE) (rep_not rep_innerE)
  exact key

theorem rep_c4 : Rep c4 := by
  have key := rep_and (rep_and (rep_and (rep_not rep_fin) rep_pvE) rep_innerE)
    (rep_not rep_rowsRE)
  exact key

theorem rep_c5 : Rep c5 := by
  have key := rep_and (rep_and (rep_and (rep_not rep_fin) rep_pvE) rep_innerE) rep_rowsRE
  exact key

theorem rep_headInner : Rep (fun s : St => s.inner.headD eDef) :=
  Rep.comp rep_inner (Rep.headD eDef)
theorem rep_headPv : Rep (fun s : St => s.pv.headD eDef) := Rep.comp rep_pv (Rep.headD eDef)
theorem rep_headTabF : Rep (fun s : St => s.tabF.headD blank) :=
  Rep.comp rep_tabF (Rep.headD blank)

theorem rep_stCell : Rep stCell := by
  have hm := Rep.comp (Rep.pair rep_headPv (Rep.pair rep_headInner rep_memoE)) rep_mkCell
  have hu := Rep.comp (Rep.pair rep_headPv (Rep.pair rep_headInner rep_headTabF)) rep_updCell
  have key := Rep.cond rep_build hm hu
  exact key

theorem rep_nRowsR : Rep nRowsR := by
  have key := Rep.cond rep_c4 (Rep.comp rep_rowsR Rep.tail) rep_rowsR
  exact key

theorem rep_nInner : Rep nInner := by
  have key := Rep.cond rep_c1 (Rep.comp rep_inner Rep.tail)
    (Rep.cond rep_c2 (Rep.comp rep_memo Rep.tail)
      (Rep.cond rep_c4 (Rep.comp rep_rowsR (Rep.headD ([] : List E))) rep_inner))
  exact key

theorem rep_nMemo : Rep nMemo := by
  have key := Rep.cond rep_c1 (Rep.comp (Rep.pair rep_headInner rep_memo) Rep.snoc)
    (Rep.cond (rep_or rep_c2 rep_c4) (Rep.const []) rep_memo)
  exact key

theorem rep_nPv : Rep nPv := by
  have key := Rep.cond (rep_or rep_c2 rep_c4) (Rep.const ([] : List E))
    (Rep.cond rep_c3 (Rep.comp (Rep.pair rep_headInner (Rep.const ([] : List E))) Rep.cons)
      rep_pv)
  exact key

theorem rep_nTabF : Rep nTabF := by
  have key := Rep.cond (rep_and rep_c1 (rep_not rep_build)) (Rep.comp rep_tabF Rep.tail)
    (Rep.cond (rep_or rep_c4 rep_c5) rep_tabB rep_tabF)
  exact key

theorem rep_nTabB : Rep nTabB := by
  have key := Rep.cond rep_c1 (Rep.comp (Rep.pair rep_stCell rep_tabB) Rep.snoc)
    (Rep.cond (rep_or rep_c4 rep_c5) (Rep.const ([] : List Cell)) rep_tabB)
  exact key

theorem rep_nBuild : Rep nBuild := by
  have key := Rep.cond rep_c4 (Rep.const false) rep_build
  exact key

theorem rep_nBad : Rep nBad := by
  have key := rep_or (rep_or rep_bad (rep_and (rep_and rep_c1 (rep_not rep_build)) rep_tabFE))
    (rep_and (rep_or rep_c4 rep_c5) (rep_not rep_tabFE))
  exact key

theorem rep_nFin : Rep nFin := by
  have key := rep_or rep_fin rep_c5
  exact key

theorem rep_tick1 : Rep tick1 := by
  have key := Rep.comp (Rep.pair rep_nRowsR (Rep.pair rep_nInner (Rep.pair rep_nMemo
    (Rep.pair rep_nPv (Rep.pair rep_nTabF (Rep.pair rep_nTabB (Rep.pair rep_nBuild
      (Rep.pair rep_nBad (Rep.pair rep_nFin rep_fuel))))))))) rep_ofT
  exact key

/-! ### Growth of the step -/

section Sizes
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

theorem len_pair (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

theorem len_cons (a : α) (l : List α) :
    (bitEncode (a :: l)).length = 2 * (bitEncode a).length + 1 + (bitEncode l).length := by
  rw [bitEncode_cons, List.length_append, length_delimit]

theorem len_append (l₁ l₂ : List α) :
    (bitEncode (l₁ ++ l₂)).length = (bitEncode l₁).length + (bitEncode l₂).length := by
  rw [Rep.bitEncode_append, List.length_append]

theorem len_singleton (a : α) : (bitEncode [a]).length = 2 * (bitEncode a).length + 1 := by
  rw [Rep.bitEncode_singleton, length_delimit]

theorem len_nil : (bitEncode ([] : List α)).length = 0 := by rw [bitEncode_nil]; rfl

theorem len_bool (b : Bool) : (bitEncode b).length = 1 := by rw [bitEncode_bool]; rfl

end Sizes

theorem len_E (e : E) : (bitEncode e).length = 4 := by
  obtain ⟨a, b⟩ := e
  simp [len_pair, len_bool]

theorem len_cell (c : Cell) : (bitEncode c).length = 12 + (bitEncode c.2.2.2.2).length := by
  obtain ⟨a, b, c, d, m⟩ := c
  simp [len_pair, len_bool]
  omega

theorem len_St (s : St) : (bitEncode s).length =
    2 * (bitEncode s.rowsR).length + 1 + (2 * (bitEncode s.inner).length + 1 +
    (2 * (bitEncode s.memo).length + 1 + (2 * (bitEncode s.pv).length + 1 +
    (2 * (bitEncode s.tabF).length + 1 + (2 * (bitEncode s.tabB).length + 1 +
    (3 + (3 + (3 + (bitEncode s.fuel).length)))))))) := by
  simp [bitEncode_St, St.toT, len_pair, len_bool]

theorem len_bump (up neg : Bool) (mag : List Bool) :
    (bitEncode (bump up neg mag).2).length ≤ (bitEncode mag).length + 3 := by
  rcases mag with _ | ⟨x, t⟩ <;> cases up <;> cases neg <;>
    simp [bump, len_cons, len_bool, len_nil] <;> omega

theorem len_updCell (a b : E) (c : Cell) :
    (bitEncode (updCell a b c)).length ≤ (bitEncode c).length + 3 := by
  have h := len_bump (a.2 == b.2) c.2.2.2.1 c.2.2.2.2
  unfold updCell
  split_ifs
  · rw [len_cell, len_cell]
    simp only
    omega
  · omega

theorem len_mkCell (a b : E) (f : Bool) : (bitEncode (mkCell a b f)).length = 12 := by
  simp [mkCell, len_pair, len_bool, len_nil]

theorem len_stCell (s : St) :
    (s.build = true → (bitEncode (stCell s)).length = 12) ∧
      (s.build = false →
        (bitEncode (stCell s)).length ≤ (bitEncode (s.tabF.headD blank)).length + 3) := by
  constructor
  · intro h
    simp [stCell, h, len_mkCell]
  · intro h
    simp only [stCell, h, Bool.false_eq_true, ite_false]
    exact len_updCell _ _ _

theorem len_blank : (bitEncode blank).length = 12 := by
  simp [blank, len_pair, len_bool, len_nil]

theorem len_tail {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l.tail).length ≤ (bitEncode l).length := by
  cases l with
  | nil => simp [len_nil]
  | cons a t => simp [len_cons]

theorem tick1_growth (s : St) : (bitEncode (tick1 s)).length ≤ (bitEncode s).length + 120 := by
  have hc := len_stCell s
  have hM := len_tail s.memo
  obtain ⟨R, I, M, V, F, B, bd, bad, fin, fuel⟩ := s
  rw [len_St, len_St]
  simp only [tick1] at *
  by_cases hfin : fin = true
  · simp [nRowsR, nInner, nMemo, nPv, nTabF, nTabB, c1, c2, c3, c4, c5, hfin]
  · rcases V with _ | ⟨a, V'⟩ <;> rcases I with _ | ⟨b, I'⟩ <;> rcases R with _ | ⟨r, R'⟩ <;>
      rcases F with _ | ⟨c, F'⟩ <;> cases bd <;>
      simp [nRowsR, nInner, nMemo, nPv, nTabF, nTabB, c1, c2, c3, c4, c5, hfin, len_cons,
        len_append, len_E, len_nil, len_blank] at hc ⊢ <;> omega

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
