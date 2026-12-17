/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentKit
import Mathlib.Tactic.Linarith

/-!
# The flow phase of the k-Flow Weight Assignment verifier

A component on `Bool` stacks that starts with the canonical encodings of the arc columns (tails
`us`, heads `vs`, flows `cs`, on `U`, `V`, `C`) and the entry columns (positions `ps`, weights `ws`,
tails `eus`, heads `evs`, on `P`, `W`, `EU`, `EV`). For the arc number `cnt` (a binary counter on
`CNT`) with tail `u`, head `v` and flow `c`, it runs over the entries: an entry at position `cnt`
must have tail `u` and head `v`, and its weight is added to a binary accumulator (`Kit.addS`). At
the end the accumulator must equal `c`; then the entry columns are restored and the counter
incremented. `run` says it halts at `yes` exactly when `phaseSem` holds.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Flows

/- The stacks. -/
inductive K | U | V | C | P | W | EU | EV | TP | TW | TU | TV | HU | HV | HC | CNT | ACC | B | AQ
  | Q | S1 | S2
  deriving DecidableEq

/- The comparison sites with a framed column. -/
inductive Site | pC | pU | pV
  deriving DecidableEq

/- The labels. -/
inductive Lab | o0 | o1 | o2 | e1 | e2 | k1 | k2 | k3 | k4 | k5 | k6 | i0 | i1 | i2 | i3
  | tst (σ : Site) | r1 (σ : Site) (o : Bool) | r2 (σ : Site) (o : Bool)
  | add (c : Bool) | addX (c bw : Bool) | inc (c : Bool) | ib | aw | mf | mg | mh | mi
  | j1 | j2 | j3 | tq | q1 (o : Bool) | q2 (o : Bool) | w1 | w2 | w3 | w4 | c1 | c2 | c3 | c4
  | n (c : Bool) | nb | yes | no
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.U, .V, .C, .P, .W, .EU, .EV, .TP, .TW, .TU, .TV, .HU, .HV, .HC, .CNT, .ACC, .B,
    .AQ, .Q, .S1, .S2], by decide⟩
  complete k := by cases k <;> decide

/- Every label, listed. -/
def allLabs : List Lab :=
  [Lab.o0, .o1, .o2, .e1, .e2, .k1, .k2, .k3, .k4, .k5, .k6, .i0, .i1, .i2, .i3] ++
    [Site.pC, .pU, .pV].flatMap (fun σ => [Lab.tst σ, .r1 σ false, .r1 σ true, .r2 σ false,
      .r2 σ true]) ++
    [false, true].flatMap (fun c => [Lab.add c, .inc c, .n c, .addX c false, .addX c true]) ++
    [Lab.ib, .aw, .mf, .mg, .mh, .mi, .j1, .j2, .j3, .tq, .q1 false, .q1 true, .q2 false,
      .q2 true, .w1, .w2, .w3, .w4, .c1, .c2, .c3, .c4, .nb, .yes, .no]

instance : Fintype Lab where
  elems := ⟨↑allLabs, by decide⟩
  complete l := by cases l <;> (repeat' (rename_i x; cases x)) <;> decide

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification Kit
open Cslib.Complexity.Karp.SSVerify

/- The raw stack of a site. -/
def Site.h : Site → K | .pC => .CNT | .pU => .HU | .pV => .HV
/- The column of a site. -/
def Site.x : Site → K | .pC => .P | .pU => .EU | .pV => .EV
/- Where a site continues, by the outcome of its comparison. -/
def Site.out : Site → Bool → Lab
  | .pC, o => if o then .tst .pU else .mf
  | .pU, o => if o then .tst .pV else .no
  | .pV, o => if o then .add false else .no

/- The program. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .o0 => peekB .U .o1 .o1 .e1
  | .e1 => peekB .V .no .no .e2
  | .e2 => peekB .C .no .no .yes
  | .o1 => peekB .V .o2 .o2 .no
  | .o2 => peekB .C .k1 .k1 .no
  | .k1 => readB .U .Q .k1 .k2 .no
  | .k2 => moveAll .Q .HU .k2 .k3
  | .k3 => readB .V .Q .k3 .k4 .no
  | .k4 => moveAll .Q .HV .k4 .k5
  | .k5 => readB .C .Q .k5 .k6 .no
  | .k6 => moveAll .Q .HC .k6 .i0
  | .i0 => peekB .P .i1 .i1 .j1
  | .i1 => peekB .W .i2 .i2 .no
  | .i2 => peekB .EU .i3 .i3 .no
  | .i3 => peekB .EV (.tst .pC) (.tst .pC) .no
  | .tst σ => eqHB σ.h σ.x .S1 .S2 (.tst σ) (.r1 σ true) (.r1 σ false)
  | .r1 σ o => moveAll .S1 σ.h (.r1 σ o) (.r2 σ o)
  | .r2 σ o => moveAll .S2 σ.x (.r2 σ o) (σ.out o)
  | .add c => addS .W .AQ .addX .inc c
  | .addX c bw => addXS .ACC .B .add c bw
  | .inc c => incS .ACC .B .inc .ib c
  | .ib => moveAll .B .ACC .ib .aw
  | .aw => moveAll .AQ .W .aw .mf
  | .mf => mvBlk .P .TP .mf .mg
  | .mg => mvBlk .W .TW .mg .mh
  | .mh => mvBlk .EU .TU .mh .mi
  | .mi => mvBlk .EV .TV .mi .i0
  | .j1 => peekB .W .no .no .j2
  | .j2 => peekB .EU .no .no .j3
  | .j3 => peekB .EV .no .no .tq
  | .tq => eqRaw .ACC .HC .S1 .S2 .tq (.q1 true) (.q1 false)
  | .q1 o => moveAll .S1 .ACC (.q1 o) (.q2 o)
  | .q2 o => moveAll .S2 .HC (.q2 o) (if o then .w1 else .no)
  | .w1 => moveAll .TP .P .w1 .w2
  | .w2 => moveAll .TW .W .w2 .w3
  | .w3 => moveAll .TU .EU .w3 .w4
  | .w4 => moveAll .TV .EV .w4 .c1
  | .c1 => clr .HU .c1 .c2
  | .c2 => clr .HV .c2 .c3
  | .c3 => clr .HC .c3 .c4
  | .c4 => clr .ACC .c4 (.n true)
  | .n c => incS .CNT .B .n .nb c
  | .nb => moveAll .B .CNT .nb .o0
  | .yes | .no => .halt

/-! ## Semantics -/

/- The inner loop for arc number `cnt` with tail `u`, head `v` and flow `c`, with the running
sum `acc`. -/
def innerSem (cnt u v c : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → ℕ → Bool
  | [], [], [], [], acc => acc == c
  | p :: ps, w :: ws, eu :: eus, ev :: evs, acc =>
      if p == cnt then eu == u && ev == v && innerSem cnt u v c ps ws eus evs (acc + w)
      else innerSem cnt u v c ps ws eus evs acc
  | _, _, _, _, _ => false

/- The outer loop, from arc number `cnt`. -/
def outerSem (ps ws eus evs : List ℕ) : ℕ → List ℕ → List ℕ → List ℕ → Bool
  | _, [], [], [] => true
  | cnt, u :: us, v :: vs, c :: cs =>
      innerSem cnt u v c ps ws eus evs 0 && outerSem ps ws eus evs (cnt + 1) us vs cs
  | _, _, _, _ => false

/- What the flow phase computes. -/
def phaseSem (us vs cs ps ws eus evs : List ℕ) : Bool := outerSem ps ws eus evs 0 us vs cs

/-! ## Stacks -/

/- The contents of the stacks other than the buffers. -/
structure Regs where
  /- The arc tails. -/
  u : List Bool
  /- The arc heads. -/
  v : List Bool
  /- The arc flows. -/
  c : List Bool
  /- The entry positions. -/
  p : List Bool
  /- The entry weights. -/
  w : List Bool
  /- The entry tails. -/
  eu : List Bool
  /- The entry heads. -/
  ev : List Bool
  /- The visited positions. -/
  tp : List Bool
  /- The visited weights. -/
  tw : List Bool
  /- The visited tails. -/
  tu : List Bool
  /- The visited heads. -/
  tv : List Bool
  /- The held tail. -/
  hu : List Bool
  /- The held head. -/
  hv : List Bool
  /- The held flow. -/
  hc : List Bool
  /- The arc counter. -/
  cnt : List Bool
  /- The accumulator. -/
  acc : List Bool

/- The stacks of the registers, with empty buffers. -/
def Regs.stk (X : Regs) : Stk K
  | .U => X.u | .V => X.v | .C => X.c | .P => X.p | .W => X.w | .EU => X.eu | .EV => X.ev
  | .TP => X.tp | .TW => X.tw | .TU => X.tu | .TV => X.tv | .HU => X.hu | .HV => X.hv
  | .HC => X.hc | .CNT => X.cnt | .ACC => X.acc | _ => []

local notation "e" => Computability.encodeNat

theorem distinct (σ : Site) : Distinct4 σ.h σ.x .S1 .S2 := by
  cases σ <;> constructor <;> simp [Site.h, Site.x]

theorem site_rch (σ : Site) {q p rest : List Bool} {S : Stk K} (hu : S σ.x = delimit q ++ rest)
    (hh : S σ.h = p) (h₁ : S .S1 = []) (h₂ : S .S2 = []) :
    Rch prog (4 * q.length + 5) (.tst σ) S (σ.out (decide (p = q))) S := fun v =>
  eqHB_test (M := prog) (self := .tst σ) (r₁ := Lab.r1 σ) (r₂ := Lab.r2 σ) (out := σ.out) rfl
    (fun _ => rfl) (fun _ => rfl) (distinct σ) hu hh h₁ h₂ v

theorem peek_frame (q rest : List Bool) (a b : Lab) :
    (match delimit q ++ rest with | [] => a | x :: _ => if x then b else b) = b := by
  cases q with
  | nil => rfl
  | cons c q => rfl

theorem bitEncode_cons (n : ℕ) (l : List ℕ) :
    bitEncode (n :: l) = delimit (e n) ++ bitEncode l := rfl

theorem bitEncode_nil : bitEncode ([] : List ℕ) = [] := rfl

theorem length_bitEncode_cons (n : ℕ) (l : List ℕ) :
    (bitEncode (n :: l)).length = 2 * (e n).length + 1 + (bitEncode l).length := by
  simp [bitEncode_cons, length_delimit]

theorem len_e (n : ℕ) : (e n).length = n.size := MetaMathlibExt.BinaryNatEncoding.length_encodeNat n

theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  calc a + b < 2 ^ a.size + 2 ^ b.size := by omega
    _ ≤ 2 ^ (a.size + b.size) + 2 ^ (a.size + b.size) := by
        gcongr <;> omega
    _ = 2 ^ (a.size + b.size + 1) := by ring

theorem beq_symm_nat (a b : ℕ) : (a == b) = (b == a) := by
  by_cases h : a = b
  · simp [h]
  · have h' : ¬ b = a := fun h' => h h'.symm
    simp [h, h']

theorem length_encodeNat_le (n : ℕ) : (e n).length ≤ n := by
  rw [len_e]; exact Nat.size_le.2 Nat.lt_two_pow_self

/-! ## The inner loop -/

/- The registers after visiting one entry, with the new running sum `a`. -/
def Regs.step (X : Regs) (ps ws eus evs : List ℕ) (p w eu ev a : ℕ) : Regs :=
  { X with p := bitEncode ps, w := bitEncode ws, eu := bitEncode eus, ev := bitEncode evs,
           tp := (delimit (e p)).reverse ++ X.tp, tw := (delimit (e w)).reverse ++ X.tw,
           tu := (delimit (e eu)).reverse ++ X.tu, tv := (delimit (e ev)).reverse ++ X.tv,
           acc := e a }

section Inner

variable (X : Regs) (cnt u v a p w eu ev : ℕ) (ps ws eus evs : List ℕ)
  (hcnt : X.cnt = e cnt) (hu : X.hu = e u) (hv : X.hv = e v) (ha : X.acc = e a)
  (hp : X.p = bitEncode (p :: ps)) (hw : X.w = bitEncode (w :: ws))
  (heu : X.eu = bitEncode (eu :: eus)) (hev : X.ev = bitEncode (ev :: evs))
include hcnt hu hv ha hp hw heu hev

omit hcnt hu hv ha in
/- The moves of an entry to the visited stacks. -/
theorem moves (a' : ℕ) (Y : Regs) (hY : Y = { X with acc := e a' }) :
    Rch prog ((e p).length + (e w).length + (e eu).length + (e ev).length + 4) .mf Y.stk .i0
      (X.step ps ws eus evs p w eu ev a').stk := by
  subst hY
  have m₁ := mvBlk_rch (M := prog) (self := .mf) (next := .mg) rfl (by decide) (q := e p)
    (rest := bitEncode ps) (S := ({ X with acc := e a' } : Regs).stk)
    (by simp [Regs.stk, hp, bitEncode_cons])
  set S₁ := update (update ({ X with acc := e a' } : Regs).stk .P (bitEncode ps)) .TP
    ((delimit (e p)).reverse ++ ({ X with acc := e a' } : Regs).stk .TP)
  have m₂ := mvBlk_rch (M := prog) (self := .mg) (next := .mh) rfl (by decide) (q := e w)
    (rest := bitEncode ws) (S := S₁) (by simp [S₁, Regs.stk, hw, bitEncode_cons])
  set S₂ := update (update S₁ .W (bitEncode ws)) .TW ((delimit (e w)).reverse ++ S₁ .TW)
  have m₃ := mvBlk_rch (M := prog) (self := .mh) (next := .mi) rfl (by decide) (q := e eu)
    (rest := bitEncode eus) (S := S₂) (by simp [S₂, S₁, Regs.stk, heu, bitEncode_cons])
  set S₃ := update (update S₂ .EU (bitEncode eus)) .TU ((delimit (e eu)).reverse ++ S₂ .TU)
  have m₄ := mvBlk_rch (M := prog) (self := .mi) (next := .i0) rfl (by decide) (q := e ev)
    (rest := bitEncode evs) (S := S₃) (by simp [S₃, S₂, S₁, Regs.stk, hev, bitEncode_cons])
  have chain := ((m₁.trans m₂).trans m₃).trans m₄
  refine (chain.of_eq rfl ?_).mono (by omega)
  funext k
  cases k <;> simp [S₃, S₂, S₁, Regs.stk, Regs.step]

/- One entry of the inner loop. -/
theorem inner_body :
    Seg prog .no (12 * ((e p).length + (e w).length + (e eu).length + (e ev).length) +
        3 * (e a).length + 3 * (e (a + w)).length + 40) .i0 X.stk
      (if p == cnt then eu == u && ev == v else true) .i0
      (X.step ps ws eus evs p w eu ev (if p == cnt then a + w else a)).stk := by
  have h₁ : Rch prog 1 .i0 X.stk .i1 X.stk := (peekB_rch (M := prog) (self := .i0) rfl X.stk).of_eq
    (by simp only [Regs.stk, hp, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₂ : Rch prog 1 .i1 X.stk .i2 X.stk := (peekB_rch (M := prog) (self := .i1) rfl X.stk).of_eq
    (by simp only [Regs.stk, hw, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₃ : Rch prog 1 .i2 X.stk .i3 X.stk := (peekB_rch (M := prog) (self := .i2) rfl X.stk).of_eq
    (by simp only [Regs.stk, heu, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₄ : Rch prog 1 .i3 X.stk (.tst .pC) X.stk :=
    (peekB_rch (M := prog) (self := .i3) rfl X.stk).of_eq
      (by simp only [Regs.stk, hev, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have tC := site_rch .pC (q := e p) (p := e cnt) (rest := bitEncode ps) (S := X.stk)
    (by simp [Site.x, Regs.stk, hp, bitEncode_cons]) (by simp [Site.h, Regs.stk, hcnt]) rfl rfl
  simp only [Site.out, decide_encodeNat] at tC
  have hX : X = { X with acc := e a } := by cases X; simp_all
  by_cases hpc : p = cnt
  · subst hpc
    simp only [beq_self_eq_true, ite_true] at tC ⊢
    have tU := site_rch .pU (q := e eu) (p := e u) (rest := bitEncode eus) (S := X.stk)
      (by simp [Site.x, Regs.stk, heu, bitEncode_cons]) (by simp [Site.h, Regs.stk, hu]) rfl rfl
    simp only [Site.out, decide_encodeNat] at tU
    have tV := site_rch .pV (q := e ev) (p := e v) (rest := bitEncode evs) (S := X.stk)
      (by simp [Site.x, Regs.stk, hev, bitEncode_cons]) (by simp [Site.h, Regs.stk, hv]) rfl rfl
    simp only [Site.out, decide_encodeNat] at tV
    have sU : Seg prog .no (4 * (e eu).length + 5) (.tst .pU) X.stk (u == eu) (.tst .pV) X.stk :=
      ⟨X.stk, tU, fun _ => rfl⟩
    have sV : Seg prog .no (4 * (e ev).length + 5) (.tst .pV) X.stk (v == ev) (.add false)
      X.stk := ⟨X.stk, tV, fun _ => rfl⟩
    have ad := addS_rch (M := prog) (add := Lab.add) (inc := Lab.inc) (addX := Lab.addX)
      (back := .ib) (a := .ACC) (w := .W) (b := .B) (aq := .AQ) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (e w) (e a) (bitEncode ws) false X.stk (by simp [Regs.stk, ha])
      (by simp [Regs.stk, hw, bitEncode_cons])
    set S₁ := update (update (update (update X.stk .ACC []) .W (bitEncode ws)) .B
      ((addB false (e a) (e w)).reverse ++ X.stk .B)) .AQ ((delimit (e w)).reverse ++ X.stk .AQ)
    have ib := moveAll_rch (M := prog) (self := .ib) (next := .aw) rfl (by decide) S₁
    set S₂ := update (update S₁ .B []) .ACC ((S₁ .B).reverse ++ S₁ .ACC)
    have aw := moveAll_rch (M := prog) (self := .aw) (next := .mf) rfl (by decide) S₂
    have e₃ : update (update S₂ .AQ []) .W ((S₂ .AQ).reverse ++ S₂ .W) =
        ({ X with acc := e (a + w) } : Regs).stk := by
      funext k
      cases k <;> simp [S₂, S₁, Regs.stk, hw, bitEncode_cons, addB_encodeNat]
    rw [e₃] at aw
    have mv := moves X p w eu ev ps ws eus evs hp hw heu hev (a + w) _ rfl
    have chain := (Seg.of_rch ((((h₁.trans h₂).trans h₃).trans h₄).trans tC)).trans fun _ =>
      sU.trans fun _ => sV.trans fun _ => Seg.of_rch ((((ad.trans ib).trans aw)).trans mv)
    refine (chain.of_eq (by simp [beq_symm_nat])).mono ?_
    simp [S₂, S₁, Regs.stk, addB_encodeNat]
    omega
  · have hpc' : (cnt == p) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hpc h.symm
    have hpc'' : (p == cnt) = false := by simpa using hpc
    simp only [hpc', hpc'', Bool.false_eq_true, ite_false] at tC ⊢
    have mv := moves X p w eu ev ps ws eus evs hp hw heu hev a X hX
    exact (Seg.of_rch ((((((h₁.trans h₂).trans h₃).trans h₄).trans tC).trans mv))).mono
      (by omega)

end Inner

/- The registers after the inner loop, with the running sum equal to the flow `c`. -/
def Regs.done (X : Regs) (ps ws eus evs : List ℕ) (c : ℕ) : Regs :=
  { X with p := [], w := [], eu := [], ev := [], tp := (bitEncode ps).reverse ++ X.tp,
           tw := (bitEncode ws).reverse ++ X.tw, tu := (bitEncode eus).reverse ++ X.tu,
           tv := (bitEncode evs).reverse ++ X.tv, acc := e c }

theorem eqRaw_acc {S : Stk K} {p q : List Bool} (hh : S .ACC = p) (hu : S .HC = q)
    (h₁ : S .S1 = []) (h₂ : S .S2 = []) :
    Seg prog .no (3 * p.length + 5) .tq S (decide (p = q)) .w1 S :=
  eqRaw_seg (M := prog) (self := .tq) (r₁ := Lab.q1) (r₂ := Lab.q2) rfl (fun _ => rfl)
    (fun _ => rfl) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hh hu h₁ h₂

theorem len_add (a w : ℕ) : (e (a + w)).length ≤ (e a).length + (e w).length + 1 := by
  simp only [len_e]; exact size_add_le a w

/- The inner loop. -/
theorem inner_loop (cnt u v c L : ℕ) : ∀ (ps ws eus evs : List ℕ) (a : ℕ) (X : Regs),
    X.cnt = e cnt → X.hu = e u → X.hv = e v → X.hc = e c → X.acc = e a →
    X.p = bitEncode ps → X.w = bitEncode ws → X.eu = bitEncode eus → X.ev = bitEncode evs →
    (e a).length + (bitEncode ws).length ≤ L → (bitEncode ps).length ≤ L →
    (bitEncode eus).length ≤ L → (bitEncode evs).length ≤ L →
    Seg prog .no (((bitEncode ps).length + 1) * (60 * L + 60)) .i0 X.stk
      (innerSem cnt u v c ps ws eus evs a) .w1 (X.done ps ws eus evs c).stk
  | [], ws, eus, evs, a, X, hcnt, hu, hv, hc, ha, hp, hw, heu, hev, hL₁, hL₂, hL₃, hL₄ => by
      have h₁ : Rch prog 1 .i0 X.stk .j1 X.stk :=
        (peekB_rch (M := prog) (self := .i0) rfl X.stk).of_eq
          (by simp [Regs.stk, hp, bitEncode_nil]) rfl
      have hB : ∀ k, k ≤ 4 + 3 * L + 5 →
          k ≤ ((bitEncode ([] : List ℕ)).length + 1) * (60 * L + 60) := by
        intro k hk; simp [bitEncode_nil]; omega
      cases ws with
      | cons w ws =>
        have h₂ : Rch prog 1 .j1 X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .j1) rfl X.stk).of_eq
            (by simp only [Regs.stk, hw, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        have hf : innerSem cnt u v c [] (w :: ws) eus evs a = false := by
          cases eus <;> cases evs <;> rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (hB _ (by omega)),
          fun h => absurd h (by rw [hf]; decide)⟩
      | nil =>
        have h₂ : Rch prog 1 .j1 X.stk .j2 X.stk :=
          (peekB_rch (M := prog) (self := .j1) rfl X.stk).of_eq
            (by simp [Regs.stk, hw, bitEncode_nil]) rfl
        cases eus with
        | cons eu eus =>
          have h₃ : Rch prog 1 .j2 X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .j2) rfl X.stk).of_eq
              (by simp only [Regs.stk, heu, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have hf : innerSem cnt u v c [] [] (eu :: eus) evs a = false := by cases evs <;> rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (hB _ (by omega)),
            fun h => absurd h (by rw [hf]; decide)⟩
        | nil =>
          have h₃ : Rch prog 1 .j2 X.stk .j3 X.stk :=
            (peekB_rch (M := prog) (self := .j2) rfl X.stk).of_eq
              (by simp [Regs.stk, heu, bitEncode_nil]) rfl
          cases evs with
          | cons ev evs =>
            have h₄ : Rch prog 1 .j3 X.stk .no X.stk :=
              (peekB_rch (M := prog) (self := .j3) rfl X.stk).of_eq
                (by simp only [Regs.stk, hev, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
            have hf : innerSem cnt u v c [] [] [] (ev :: evs) a = false := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono (hB _ (by omega))
            exact ⟨X.stk, by rw [hf]; exact r, fun h => absurd h (by rw [hf]; decide)⟩
          | nil =>
            have h₄ : Rch prog 1 .j3 X.stk .tq X.stk :=
              (peekB_rch (M := prog) (self := .j3) rfl X.stk).of_eq
                (by simp [Regs.stk, hev, bitEncode_nil]) rfl
            have tq := (eqRaw_acc (S := X.stk) (p := e a) (q := e c) (by simp [Regs.stk, ha])
              (by simp [Regs.stk, hc]) rfl rfl).of_eq (decide_encodeNat a c)
            have hf : innerSem cnt u v c [] [] [] [] a = (a == c) := rfl
            rw [hf]
            obtain ⟨S', r, hS'⟩ := (Seg.of_rch (((h₁.trans h₂).trans h₃).trans h₄)).trans
              (fun _ => tq)
            refine ⟨S', ?_, fun h => ?_⟩
            · simpa using r.mono (hB _ (by omega))
            · rw [hS' (by simpa using h)]
              have hac : a = c := by simpa using h
              subst hac
              cases X
              simp only at hp hw heu hev ha ⊢
              subst hp hw heu hev ha
              rfl
  | p :: ps, ws, eus, evs, a, X, hcnt, hu, hv, hc, ha, hp, hw, heu, hev, hL₁, hL₂, hL₃, hL₄ => by
      have h₁ : Rch prog 1 .i0 X.stk .i1 X.stk := (peekB_rch (M := prog) (self := .i0) rfl
        X.stk).of_eq (by simp only [Regs.stk, hp, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
      have hP : 1 ≤ (bitEncode (p :: ps)).length := by rw [length_bitEncode_cons]; omega
      cases ws with
      | nil =>
        have h₂ : Rch prog 1 .i1 X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .i1) rfl X.stk).of_eq
            (by simp [Regs.stk, hw, bitEncode_nil]) rfl
        have hf : innerSem cnt u v c (p :: ps) [] eus evs a = false := rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (by nlinarith),
          fun h => absurd h (by rw [hf]; decide)⟩
      | cons w ws =>
        have h₂ : Rch prog 1 .i1 X.stk .i2 X.stk := (peekB_rch (M := prog) (self := .i1) rfl
          X.stk).of_eq (by simp only [Regs.stk, hw, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        cases eus with
        | nil =>
          have h₃ : Rch prog 1 .i2 X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .i2) rfl X.stk).of_eq
              (by simp [Regs.stk, heu, bitEncode_nil]) rfl
          have hf : innerSem cnt u v c (p :: ps) (w :: ws) [] evs a = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (by nlinarith),
            fun h => absurd h (by rw [hf]; decide)⟩
        | cons eu eus =>
          cases evs with
          | nil =>
            have h₃ : Rch prog 1 .i2 X.stk .i3 X.stk := (peekB_rch (M := prog) (self := .i2) rfl
              X.stk).of_eq (by simp only [Regs.stk, heu, bitEncode_cons]; exact peek_frame _ _ _ _)
              rfl
            have h₄ : Rch prog 1 .i3 X.stk .no X.stk :=
              (peekB_rch (M := prog) (self := .i3) rfl X.stk).of_eq
                (by simp [Regs.stk, hev, bitEncode_nil]) rfl
            have hf : innerSem cnt u v c (p :: ps) (w :: ws) (eu :: eus) [] a = false := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono
              (B' := ((bitEncode (p :: ps)).length + 1) * (60 * L + 60)) (by nlinarith)
            exact ⟨X.stk, by rw [hf]; exact r, fun h => absurd h (by rw [hf]; decide)⟩
          | cons ev evs =>
            have hb := inner_body X cnt u v a p w eu ev ps ws eus evs hcnt hu hv ha hp hw heu hev
            set a' := if p == cnt then a + w else a
            have hw' := length_bitEncode_cons w ws
            have hla := len_add a w
            have ha' : (e a').length + (bitEncode ws).length ≤ L := by
              by_cases h : p = cnt
              · simp only [a', h, beq_self_eq_true, ite_true]; omega
              · simp only [a', show (p == cnt) = false by simpa using h, Bool.false_eq_true,
                  ite_false]; omega
            have hl := inner_loop cnt u v c L ps ws eus evs a' (X.step ps ws eus evs p w eu ev a')
              hcnt hu hv hc rfl rfl rfl rfl rfl ha'
              (by rw [length_bitEncode_cons] at hL₂; omega)
              (by rw [length_bitEncode_cons] at hL₃; omega)
              (by rw [length_bitEncode_cons] at hL₄; omega)
            have hd : (X.step ps ws eus evs p w eu ev a').done ps ws eus evs c =
                X.done (p :: ps) (w :: ws) (eu :: eus) (ev :: evs) c := by
              simp [Regs.step, Regs.done, bitEncode_cons]
            rw [hd] at hl
            have hc' : innerSem cnt u v c (p :: ps) (w :: ws) (eu :: eus) (ev :: evs) a =
                ((if p == cnt then eu == u && ev == v else true) &&
                  innerSem cnt u v c ps ws eus evs a') := by
              by_cases h : p = cnt
              · simp [innerSem, a', h, Bool.and_assoc]
              · simp [innerSem, a', show (p == cnt) = false by simpa using h]
            rw [hc']
            refine (hb.trans fun _ => hl).mono ?_
            have hP' : (bitEncode ps).length + 1 ≤ (bitEncode (p :: ps)).length := by
              rw [length_bitEncode_cons]; omega
            have k₁ : (e p).length + (e eu).length + (e ev).length ≤ 3 * L := by
              rw [length_bitEncode_cons] at hL₂ hL₃ hL₄; omega
            nlinarith

/-! ## The outer loop -/

/- The registers at the head of the outer loop, at arc number `cnt`. -/
def oregs (us vs cs ps ws eus evs : List ℕ) (cnt : ℕ) : Regs :=
  ⟨bitEncode us, bitEncode vs, bitEncode cs, bitEncode ps, bitEncode ws, bitEncode eus,
    bitEncode evs, [], [], [], [], [], [], [], e cnt, []⟩

/- The total length of the columns. -/
def otot (us vs cs ps ws eus evs : List ℕ) : ℕ :=
  (bitEncode us).length + (bitEncode vs).length + (bitEncode cs).length + (bitEncode ps).length +
    (bitEncode ws).length + (bitEncode eus).length + (bitEncode evs).length

/- One arc of the outer loop. -/
theorem outer_body (u v c : ℕ) (us vs cs ps ws eus evs : List ℕ) (cnt L : ℕ)
    (hL : otot (u :: us) (v :: vs) (c :: cs) ps ws eus evs ≤ L) (hc : (e (cnt + 1)).length ≤ L) :
    Seg prog .no (((bitEncode ps).length + 1) * (60 * L + 60) + 20 * L + 30) .o0
      (oregs (u :: us) (v :: vs) (c :: cs) ps ws eus evs cnt).stk
      (innerSem cnt u v c ps ws eus evs 0) .o0 (oregs us vs cs ps ws eus evs (cnt + 1)).stk := by
  set X₀ := oregs (u :: us) (v :: vs) (c :: cs) ps ws eus evs cnt
  have p₁ : Rch prog 1 .o0 X₀.stk .o1 X₀.stk := (peekB_rch (M := prog) (self := .o0) rfl
    X₀.stk).of_eq (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _)
    rfl
  have p₂ : Rch prog 1 .o1 X₀.stk .o2 X₀.stk := (peekB_rch (M := prog) (self := .o1) rfl
    X₀.stk).of_eq (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _)
    rfl
  have p₃ : Rch prog 1 .o2 X₀.stk .k1 X₀.stk := (peekB_rch (M := prog) (self := .o2) rfl
    X₀.stk).of_eq (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _)
    rfl
  have t₁ := take_rch (M := prog) (l₁ := .k1) (l₂ := .k2) (next := .k3) (bad := .no) rfl rfl
    (by decide) (by decide) (by decide) (S := X₀.stk) (p := e u) (rest := bitEncode us) rfl rfl
    rfl
  set X₁ : Regs := { X₀ with u := bitEncode us, hu := e u }
  have e₁ : update (update X₀.stk .U (bitEncode us)) .HU (e u) = X₁.stk := by
    funext k; cases k <;> rfl
  rw [e₁] at t₁
  have t₂ := take_rch (M := prog) (l₁ := .k3) (l₂ := .k4) (next := .k5) (bad := .no) rfl rfl
    (by decide) (by decide) (by decide) (S := X₁.stk) (p := e v) (rest := bitEncode vs) rfl rfl
    rfl
  set X₂ : Regs := { X₁ with v := bitEncode vs, hv := e v }
  have e₂ : update (update X₁.stk .V (bitEncode vs)) .HV (e v) = X₂.stk := by
    funext k; cases k <;> rfl
  rw [e₂] at t₂
  have t₃ := take_rch (M := prog) (l₁ := .k5) (l₂ := .k6) (next := .i0) (bad := .no) rfl rfl
    (by decide) (by decide) (by decide) (S := X₂.stk) (p := e c) (rest := bitEncode cs) rfl rfl
    rfl
  set X₃ : Regs := { X₂ with c := bitEncode cs, hc := e c }
  have e₃ : update (update X₂.stk .C (bitEncode cs)) .HC (e c) = X₃.stk := by
    funext k; cases k <;> rfl
  rw [e₃] at t₃
  simp only [otot, length_bitEncode_cons] at hL
  have il := inner_loop cnt u v c L ps ws eus evs 0 X₃ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp; omega) (by omega) (by omega) (by omega)
  set X₄ := X₃.done ps ws eus evs c
  have w₁ := moveAll_rch (M := prog) (self := .w1) (next := .w2) rfl (by decide) X₄.stk
  set S₁ := update (update X₄.stk .TP []) .P ((X₄.stk .TP).reverse ++ X₄.stk .P)
  have w₂ := moveAll_rch (M := prog) (self := .w2) (next := .w3) rfl (by decide) S₁
  set S₂ := update (update S₁ .TW []) .W ((S₁ .TW).reverse ++ S₁ .W)
  have w₃ := moveAll_rch (M := prog) (self := .w3) (next := .w4) rfl (by decide) S₂
  set S₃ := update (update S₂ .TU []) .EU ((S₂ .TU).reverse ++ S₂ .EU)
  have w₄ := moveAll_rch (M := prog) (self := .w4) (next := .c1) rfl (by decide) S₃
  set X₅ : Regs := { X₃ with acc := e c }
  have e₅ : update (update S₃ .TV []) .EV ((S₃ .TV).reverse ++ S₃ .EV) = X₅.stk := by
    funext k
    cases k <;> simp [S₃, S₂, S₁, X₄, X₅, Regs.done, Regs.stk, X₃, X₂, X₁, X₀, oregs]
  rw [e₅] at w₄
  have c₁ := clr_rch (M := prog) (self := .c1) (next := .c2) rfl X₅.stk
  have c₂ := clr_rch (M := prog) (self := .c2) (next := .c3) rfl (update X₅.stk .HU [])
  have c₃ := clr_rch (M := prog) (self := .c3) (next := .c4) rfl
    (update (update X₅.stk .HU []) .HV [])
  have c₄ := clr_rch (M := prog) (self := .c4) (next := .n true) rfl
    (update (update (update X₅.stk .HU []) .HV []) .HC [])
  set X₆ := oregs us vs cs ps ws eus evs cnt
  have e₆ : update (update (update (update X₅.stk .HU []) .HV []) .HC []) .ACC [] = X₆.stk := by
    funext k; cases k <;> rfl
  rw [e₆] at c₄
  have n₁ := incS_rch (M := prog) (self := Lab.n) (back := .nb) (fun _ => rfl) (by decide)
    (e cnt) true X₆.stk rfl
  have n₂ := moveAll_rch (M := prog) (self := .nb) (next := .o0) rfl (by decide)
    (update (update X₆.stk .CNT []) .B ((incB true (e cnt)).reverse ++ X₆.stk .B))
  have e₇ : update (update (update (update X₆.stk .CNT []) .B ((incB true (e cnt)).reverse ++
      X₆.stk .B)) .B []) .CNT (((update (update X₆.stk .CNT []) .B ((incB true (e cnt)).reverse ++
        X₆.stk .B)) .B).reverse ++ (update (update X₆.stk .CNT []) .B ((incB true (e cnt)).reverse
          ++ X₆.stk .B)) .CNT) = (oregs us vs cs ps ws eus evs (cnt + 1)).stk := by
    funext k; cases k <;> simp [X₆, oregs, Regs.stk, incB_encodeNat]
  rw [e₇] at n₂
  have chain := (Seg.of_rch (((((p₁.trans p₂).trans p₃).trans t₁).trans t₂).trans t₃)).trans
    fun _ => il.trans fun _ => Seg.of_rch (((((((((w₁.trans w₂).trans w₃).trans w₄).trans
      c₁).trans c₂).trans c₃).trans c₄).trans n₁).trans n₂)
  refine (chain.of_eq (by simp)).mono ?_
  have k₀ : (e cnt).length ≤ (e (cnt + 1)).length := by
    simp only [len_e]; exact Nat.size_le_size (Nat.le_add_right cnt 1)
  simp [X₀, X₁, X₂, X₃, X₄, X₅, X₆, S₁, S₂, S₃, Regs.stk, Regs.done, oregs, incB_encodeNat]
  simp only [len_e] at *
  nlinarith

/- The outer loop. -/
theorem outer_loop (ps ws eus evs : List ℕ) (L : ℕ) :
    ∀ (us vs cs : List ℕ) (cnt : ℕ), cnt + (bitEncode us).length ≤ L →
      otot us vs cs ps ws eus evs ≤ L →
      Seg prog .no (((bitEncode us).length + 1) * (((bitEncode ps).length + 1) * (60 * L + 60) +
        20 * L + 34)) .o0 (oregs us vs cs ps ws eus evs cnt).stk
        (outerSem ps ws eus evs cnt us vs cs) .yes
        (oregs [] [] [] ps ws eus evs (cnt + us.length)).stk
  | [], vs, cs, cnt, _, _ => by
      set X := oregs [] vs cs ps ws eus evs cnt
      have h₁ : Rch prog 1 .o0 X.stk .e1 X.stk :=
        (peekB_rch (M := prog) (self := .o0) rfl X.stk).of_eq rfl rfl
      have hB : ∀ k, k ≤ 3 → k ≤ ((bitEncode ([] : List ℕ)).length + 1) *
          (((bitEncode ps).length + 1) * (60 * L + 60) + 20 * L + 34) := by
        intro k hk; simp only [bitEncode_nil, List.length_nil, Nat.zero_add, Nat.one_mul]; omega
      cases vs with
      | cons v vs =>
        have h₂ : Rch prog 1 .e1 X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .e1) rfl X.stk).of_eq
            (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        have hf : outerSem ps ws eus evs cnt [] (v :: vs) cs = false := rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (hB _ (by omega)),
          fun h => absurd h (by rw [hf]; decide)⟩
      | nil =>
        have h₂ : Rch prog 1 .e1 X.stk .e2 X.stk :=
          (peekB_rch (M := prog) (self := .e1) rfl X.stk).of_eq rfl rfl
        cases cs with
        | cons c cs =>
          have h₃ : Rch prog 1 .e2 X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .e2) rfl X.stk).of_eq
              (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have hf : outerSem ps ws eus evs cnt [] [] (c :: cs) = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (hB _ (by omega)),
            fun h => absurd h (by rw [hf]; decide)⟩
        | nil =>
          have h₃ : Rch prog 1 .e2 X.stk .yes X.stk :=
            (peekB_rch (M := prog) (self := .e2) rfl X.stk).of_eq rfl rfl
          have hf : outerSem ps ws eus evs cnt [] [] [] = true := by cases cnt <;> rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (hB _ (by omega)),
            fun _ => by simp [X]⟩
  | u :: us, vs, cs, cnt, hcnt, hL => by
      set X := oregs (u :: us) vs cs ps ws eus evs cnt
      set M := ((bitEncode ps).length + 1) * (60 * L + 60)
      have hU : 1 ≤ (bitEncode (u :: us)).length := by rw [length_bitEncode_cons]; omega
      have hB : ∀ k, k ≤ 34 → k ≤ ((bitEncode (u :: us)).length + 1) * (M + 20 * L + 34) := by
        intro k hk
        exact le_trans (by omega : k ≤ M + 20 * L + 34) (Nat.le_mul_of_pos_left _ (by omega))
      have h₁ : Rch prog 1 .o0 X.stk .o1 X.stk := (peekB_rch (M := prog) (self := .o0) rfl
        X.stk).of_eq (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _)
        rfl
      cases vs with
      | nil =>
        have h₂ : Rch prog 1 .o1 X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .o1) rfl X.stk).of_eq rfl rfl
        have hf : outerSem ps ws eus evs cnt (u :: us) [] cs = false := rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (hB _ (by omega)),
          fun h => absurd h (by rw [hf]; decide)⟩
      | cons v vs =>
        have h₂ : Rch prog 1 .o1 X.stk .o2 X.stk := (peekB_rch (M := prog) (self := .o1) rfl
          X.stk).of_eq (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _)
          rfl
        cases cs with
        | nil =>
          have h₃ : Rch prog 1 .o2 X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .o2) rfl X.stk).of_eq rfl rfl
          have hf : outerSem ps ws eus evs cnt (u :: us) (v :: vs) [] = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (hB _ (by omega)),
            fun h => absurd h (by rw [hf]; decide)⟩
        | cons c cs =>
          have hl := length_bitEncode_cons u us
          have hc : (e (cnt + 1)).length ≤ L := by
            have := length_encodeNat_le (cnt + 1); omega
          have hb := outer_body u v c us vs cs ps ws eus evs cnt L hL hc
          have ht : otot us vs cs ps ws eus evs ≤ L := by
            simp only [otot, length_bitEncode_cons] at hL ⊢; omega
          have hr := outer_loop ps ws eus evs L us vs cs (cnt + 1) (by omega) ht
          rw [show cnt + 1 + us.length = cnt + (u :: us).length by simp; omega] at hr
          refine (hb.trans fun _ => hr).of_eq rfl |>.mono ?_
          have hU' : (bitEncode us).length + 1 ≤ (bitEncode (u :: us)).length := by omega
          have m := Nat.mul_le_mul_right (M + 20 * L + 34) hU'
          have e₁ : ((bitEncode (u :: us)).length + 1) * (M + 20 * L + 34) =
              (bitEncode (u :: us)).length * (M + 20 * L + 34) + (M + 20 * L + 34) := by ring
          change M + 20 * L + 30 + ((bitEncode us).length + 1) * (M + 20 * L + 34) ≤ _
          linarith

/- The step bound of the flow phase, in the total length of its columns. -/
def bound (L : ℕ) : ℕ := (L + 1) * ((L + 1) * (60 * L + 60) + 20 * L + 34)

/- **The flow phase.** From the canonical encodings of its columns and an empty counter and
accumulator, the flow phase reaches `yes` exactly when `phaseSem` holds, and `no` otherwise. -/
theorem run (us vs cs ps ws eus evs : List ℕ) : ∃ S', Rch prog
    (bound (otot us vs cs ps ws eus evs)) .o0 (oregs us vs cs ps ws eus evs 0).stk
    (if phaseSem us vs cs ps ws eus evs then .yes else .no) S' := by
  obtain ⟨S', r, -⟩ := outer_loop ps ws eus evs (otot us vs cs ps ws eus evs) us vs cs 0
    (by simp only [otot]; omega) le_rfl
  refine ⟨S', r.mono ?_⟩
  have h₁ : (bitEncode us).length ≤ otot us vs cs ps ws eus evs := by simp only [otot]; omega
  have h₂ : (bitEncode ps).length ≤ otot us vs cs ps ws eus evs := by simp only [otot]; omega
  unfold bound
  have := Nat.mul_le_mul (Nat.add_le_add_right h₁ 1) (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right (60 * otot us vs cs ps ws eus evs + 60)
      (Nat.add_le_add_right h₂ 1)) (20 * otot us vs cs ps ws eus evs)) 34)
  exact this

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Flows
