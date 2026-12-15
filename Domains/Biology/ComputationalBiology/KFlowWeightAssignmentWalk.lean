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
# The walk phase of the k-Flow Weight Assignment verifier

A component on `Bool` stacks that starts with the canonical encodings of the columns `[s]`, `[t]`
(on `S`, `T`), the empty-path marks (on `E`), the first-entry marks `fs` (on `F`), and the weights,
tails and heads `ws`, `us`, `vs` the certificate lists for the entries (on `W`, `U`, `V`). For each
entry it checks that the weight is positive, that a first entry has tail `s`, and that the entry
either is last (the next entry is first, or there is none) and has head `t`, or has as its head the
tail of the next entry and the weight of the next entry. It then checks that the columns run out
together and that an empty path forces `s = t`. `run` says it halts at `yes` exactly when
`phaseSem` holds.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Walk

/- The stacks. -/
inductive K | S | T | E | F | W | U | V | HW | HU | HV | Q | S1 | S2
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.S, .T, .E, .F, .W, .U, .V, .HW, .HU, .HV, .Q, .S1, .S2], by decide⟩
  complete k := by cases k <;> decide

/- The comparison sites. -/
inductive Site | sU | lT | cU | cW | zT
  deriving DecidableEq

/- The labels. -/
inductive Lab | st0 | st1 | a0 | a1 | a2 | a3 | a4
  | rf (f : Bool) | cq (f : Bool) | tw (f : Bool) | mw (f : Bool) | tu (f : Bool) | mu (f : Bool)
  | tv (f : Bool) | mv (f : Bool) | sf (f : Bool)
  | n0 | c0 | c1 | tst (s : Site) | r1 (s : Site) (o : Bool) | r2 (s : Site) (o : Bool)
  | k0 | k1 | k2 | z1 | z2 | z3 | z4 | z5 | z6 | yes | no
  deriving DecidableEq

/- Every label, listed. -/
def allLabs : List Lab :=
  [Lab.st0, .st1, .a0, .a1, .a2, .a3, .a4] ++
    [false, true].flatMap (fun f => [Lab.rf f, .cq f, .tw f, .mw f, .tu f, .mu f, .tv f, .mv f,
      .sf f]) ++ [Lab.n0, .c0, .c1] ++
    [Site.sU, .lT, .cU, .cW, .zT].flatMap (fun s => [Lab.tst s, .r1 s false, .r1 s true,
      .r2 s false, .r2 s true]) ++
    [Lab.k0, .k1, .k2, .z1, .z2, .z3, .z4, .z5, .z6, .yes, .no]

instance : Fintype Lab where
  elems := ⟨↑allLabs, by decide⟩
  complete l := by cases l <;> (repeat' (rename_i x; cases x)) <;> decide

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification Kit

/- The raw stack of a site. -/
def Site.h : Site → K | .sU => .HU | .lT => .HV | .cU => .HV | .cW => .HW | .zT => .HU
/- The column of a site. -/
def Site.x : Site → K | .sU => .S | .lT => .T | .cU => .U | .cW => .W | .zT => .T
/- Where a site continues when its comparison succeeds. -/
def Site.next : Site → Lab | .sU => .n0 | .lT => .k0 | .cU => .tst .cW | .cW => .k0 | .zT => .yes

/- The program. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .st0 => peekB .S .st1 .st1 .no
  | .st1 => peekB .T .a0 .a0 .no
  | .a0 => peekB .F .a1 .a1 .z1
  | .a1 => peekB .W .a2 .no .no
  | .a2 => peekB .U .a3 .a3 .no
  | .a3 => peekB .V .a4 .a4 .no
  | .a4 => peekB .F (.rf true) (.rf false) .no
  | .rf f => readB .F .Q (.rf f) (.cq f) .no
  | .cq f => clr .Q (.cq f) (.tw f)
  | .tw f => readB .W .Q (.tw f) (.mw f) .no
  | .mw f => moveAll .Q .HW (.mw f) (.tu f)
  | .tu f => readB .U .Q (.tu f) (.mu f) .no
  | .mu f => moveAll .Q .HU (.mu f) (.tv f)
  | .tv f => readB .V .Q (.tv f) (.mv f) .no
  | .mv f => moveAll .Q .HV (.mv f) (.sf f)
  | .sf f => .goto fun _ => if f then .tst .sU else .n0
  | .n0 => peekB .F (.tst .lT) .c0 (.tst .lT)
  | .c0 => peekB .U .c1 .c1 .no
  | .c1 => peekB .W (.tst .cU) (.tst .cU) .no
  | .tst s => eqHB s.h s.x .S1 .S2 (.tst s) (.r1 s true) (.r1 s false)
  | .r1 s o => moveAll .S1 s.h (.r1 s o) (.r2 s o)
  | .r2 s o => moveAll .S2 s.x (.r2 s o) (if o then s.next else .no)
  | .k0 => clr .HW .k0 .k1
  | .k1 => clr .HU .k1 .k2
  | .k2 => clr .HV .k2 .a0
  | .z1 => peekB .W .no .no .z2
  | .z2 => peekB .U .no .no .z3
  | .z3 => peekB .V .no .no .z4
  | .z4 => peekB .E .z5 .z5 .yes
  | .z5 => readB .S .Q .z5 .z6 .no
  | .z6 => moveAll .Q .HU .z6 (.tst .zT)
  | .yes | .no => .halt

/-! ## Semantics -/

/- The lookahead condition of an entry with head `v` and weight `w`: if it is the last entry (the
next one is first, or there is none), its head is `t`; otherwise its head is the next tail and its
weight the next weight. -/
def lookOk (t v w : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], _, _ => v == t
  | f' :: _, us, ws => if f' != 0 then v == t else
      match us, ws with
      | u' :: _, w' :: _ => v == u' && w == w'
      | _, _ => false

/- The conditions on one entry. -/
def bodyOk (s t f w u v : ℕ) (fs ws us : List ℕ) : Bool :=
  (w != 0) && (f == 0 || u == s) && lookOk t v w fs us ws

/- The walk loop. -/
def walkSem (s t : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [] => true
  | f :: fs, w :: ws, u :: us, v :: vs => bodyOk s t f w u v fs ws us && walkSem s t fs ws us vs
  | _, _, _, _ => false

/- What the walk phase computes. -/
def phaseSem (sC tC eC fs ws us vs : List ℕ) : Bool :=
  match sC, tC with
  | s :: _, t :: _ => walkSem s t fs ws us vs && (eC.isEmpty || s == t)
  | _, _ => false

/-! ## Runs -/

local notation "e" => Computability.encodeNat

/- The stacks with the given contents and empty buffers. -/
def st (sC tC eC fC wC uC vC hw hu hv : List Bool) : Stk K
  | .S => sC | .T => tC | .E => eC | .F => fC | .W => wC | .U => uC | .V => vC
  | .HW => hw | .HU => hu | .HV => hv | _ => []

theorem distinct (s : Site) : Distinct4 s.h s.x .S1 .S2 := by
  cases s <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem site_seg (s : Site) {q p rest : List Bool} {S : Stk K} (hu : S s.x = delimit q ++ rest)
    (hh : S s.h = p) (h₁ : S .S1 = []) (h₂ : S .S2 = []) :
    Seg prog .no (4 * q.length + 5) (.tst s) S (decide (p = q)) s.next S :=
  eqHB_seg (M := prog) (self := .tst s) (next := s.next) (no := .no) (r₁ := Lab.r1 s)
    (r₂ := Lab.r2 s) rfl (fun _ => rfl) (fun _ => rfl) (distinct s) hu hh h₁ h₂

theorem frame_ne (q rest : List Bool) : delimit q ++ rest ≠ [] := by cases q <;> simp [delimit]

theorem peek_frame (q rest : List Bool) (a b : Lab) :
    (match delimit q ++ rest with | [] => a | x :: _ => if x then b else b) = b := by
  cases q with
  | nil => rfl
  | cons c q => rfl

theorem bitEncode_cons (n : ℕ) (l : List ℕ) :
    bitEncode (n :: l) = delimit (e n) ++ bitEncode l := rfl

theorem bitEncode_nil : bitEncode ([] : List ℕ) = [] := rfl

theorem top_bit (n : ℕ) (rest : List Bool) {α : Type} (a b c : α) :
    (match delimit (e n) ++ rest with | [] => c | x :: _ => if x then a else b) =
      if n != 0 then a else b := by
  obtain ⟨r, hr⟩ := delimit_encodeNat_head n rest
  rw [hr]

section Body

variable (SC TC EC : List Bool)

/- The lookahead after an entry with head `v` and weight `w` held on `HV` and `HW`. -/
theorem look_seg (t v w : ℕ) (hT : ∃ r, TC = delimit (e t) ++ r) (fs ws us vs : List ℕ)
    (u : List Bool) :
    Seg prog .no (4 * (TC.length + (bitEncode us).length + (bitEncode ws).length) + 14) .n0
      (st SC TC EC (bitEncode fs) (bitEncode ws) (bitEncode us) (bitEncode vs) (e w) u (e v))
      (lookOk t v w fs us ws) .k0
      (st SC TC EC (bitEncode fs) (bitEncode ws) (bitEncode us) (bitEncode vs) (e w) u (e v)) := by
  obtain ⟨tr, rfl⟩ := hT
  set S₀ := st (SC) (delimit (e t) ++ tr) EC (bitEncode fs) (bitEncode ws) (bitEncode us)
    (bitEncode vs) (e w) u (e v)
  have hlT : Seg prog .no (4 * (e t).length + 5) (.tst .lT) S₀ (v == t) .k0 S₀ :=
    (site_seg .lT (q := e t) (p := e v) (rest := tr) rfl rfl rfl rfl).of_eq (decide_encodeNat _ _)
  have hlen : (e t).length ≤ (delimit (e t) ++ tr).length := by simp [length_delimit]; omega
  cases fs with
  | nil =>
    have h₁ : Rch prog 1 .n0 S₀ (.tst .lT) S₀ :=
      (peekB_rch (M := prog) (self := .n0) rfl S₀).of_eq rfl rfl
    exact ((Seg.of_rch h₁).trans fun _ => hlT).of_eq (by simp [lookOk]) |>.mono (by omega)
  | cons f' fs =>
    have h₁ : Rch prog 1 .n0 S₀ (if f' != 0 then .tst .lT else .c0) S₀ :=
      (peekB_rch (M := prog) (self := .n0) rfl S₀).of_eq (top_bit f' _ _ _ _) rfl
    by_cases hf : f' = 0
    · subst hf
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h₁
      cases us with
      | nil =>
        have h₂ : Rch prog 1 .c0 S₀ .no S₀ := (peekB_rch (M := prog) (self := .c0) rfl S₀).of_eq
          rfl rfl
        exact ⟨S₀, by simpa [lookOk] using (h₁.trans h₂).mono (by omega), by simp [lookOk]⟩
      | cons u' us =>
        have h₂ : Rch prog 1 .c0 S₀ .c1 S₀ := (peekB_rch (M := prog) (self := .c0) rfl S₀).of_eq
          (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        cases ws with
        | nil =>
          have h₃ : Rch prog 1 .c1 S₀ .no S₀ := (peekB_rch (M := prog) (self := .c1) rfl S₀).of_eq
            rfl rfl
          exact ⟨S₀, by simpa [lookOk] using ((h₁.trans h₂).trans h₃).mono (by omega),
            by simp [lookOk]⟩
        | cons w' ws =>
          have h₃ : Rch prog 1 .c1 S₀ (.tst .cU) S₀ :=
            (peekB_rch (M := prog) (self := .c1) rfl S₀).of_eq
              (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have h₄ : Seg prog .no (4 * (e u').length + 5) (.tst .cU) S₀ (v == u') (.tst .cW) S₀ :=
            (site_seg .cU (q := e u') (p := e v) (rest := bitEncode us) rfl rfl rfl rfl).of_eq
              (decide_encodeNat _ _)
          have h₅ : Seg prog .no (4 * (e w').length + 5) (.tst .cW) S₀ (w == w') .k0 S₀ :=
            (site_seg .cW (q := e w') (p := e w) (rest := bitEncode ws) rfl rfl rfl rfl).of_eq
              (decide_encodeNat _ _)
          have hu : (e u').length ≤ (bitEncode (u' :: us)).length := by
            simp [bitEncode_cons, length_delimit]; omega
          have hw' : (e w').length ≤ (bitEncode (w' :: ws)).length := by
            simp [bitEncode_cons, length_delimit]; omega
          refine ((Seg.of_rch ((h₁.trans h₂).trans h₃)).trans fun _ => h₄.trans fun _ => h₅).of_eq
            (by simp [lookOk]) |>.mono (by omega)
    · have hf' : (f' != 0) = true := by simpa using hf
      simp only [hf', ite_true] at h₁
      exact ((Seg.of_rch h₁).trans fun _ => hlT).of_eq (by simp [lookOk, hf']) |>.mono (by omega)

end Body

section Body2

variable (SC TC EC : List Bool)

/- One entry of the walk loop. -/
theorem body_seg (s t : ℕ) (hS : ∃ r, SC = delimit (e s) ++ r) (hT : ∃ r, TC = delimit (e t) ++ r)
    (f w u v : ℕ) (fs ws us vs : List ℕ) :
    Seg prog .no (8 * (SC.length + TC.length + (bitEncode (f :: fs)).length +
        (bitEncode (w :: ws)).length + (bitEncode (u :: us)).length +
        (bitEncode (v :: vs)).length) + 40) .a0
      (st SC TC EC (bitEncode (f :: fs)) (bitEncode (w :: ws)) (bitEncode (u :: us))
        (bitEncode (v :: vs)) [] [] [])
      (bodyOk s t f w u v fs ws us) .a0
      (st SC TC EC (bitEncode fs) (bitEncode ws) (bitEncode us) (bitEncode vs) [] [] []) := by
  obtain ⟨sr, rfl⟩ := hS
  simp only [bitEncode_cons]
  set F := bitEncode fs
  set W := bitEncode ws
  set U := bitEncode us
  set V := bitEncode vs
  set SC := delimit (e s) ++ sr
  set S₀ := st SC TC EC (delimit (e f) ++ F) (delimit (e w) ++ W) (delimit (e u) ++ U)
    (delimit (e v) ++ V) [] [] []
  have h₁ : Rch prog 1 .a0 S₀ .a1 S₀ :=
    (peekB_rch (M := prog) (self := .a0) rfl S₀).of_eq (peek_frame _ _ _ _) rfl
  have h₂ : Seg prog .no 1 .a1 S₀ (w != 0) .a2 S₀ :=
    ⟨S₀, (peekB_rch (M := prog) (self := .a1) rfl S₀).of_eq (top_bit w _ _ _ _) rfl,
      fun _ => rfl⟩
  have h₃ : Rch prog 1 .a2 S₀ .a3 S₀ :=
    (peekB_rch (M := prog) (self := .a2) rfl S₀).of_eq (peek_frame _ _ _ _) rfl
  have h₄ : Rch prog 1 .a3 S₀ .a4 S₀ :=
    (peekB_rch (M := prog) (self := .a3) rfl S₀).of_eq (peek_frame _ _ _ _) rfl
  have h₅ : Rch prog 1 .a4 S₀ (.rf (f != 0)) S₀ :=
    (peekB_rch (M := prog) (self := .a4) rfl S₀).of_eq
      ((top_bit f F _ _ _).trans (by cases (f != 0) <;> rfl)) rfl
  set b := f != 0
  have h₆ := readB_rch (M := prog) (self := .rf b) (good := .cq b) (bad := .no) rfl (by decide)
    (S := S₀) rfl
  have h₇ := clr_rch (M := prog) (self := .cq b) (next := .tw b) rfl
    (update (update S₀ .F F) .Q ((e f).reverse ++ S₀ .Q))
  set S₂ := st SC TC EC F (delimit (e w) ++ W) (delimit (e u) ++ U) (delimit (e v) ++ V) [] [] []
  have e₂ : update (update (update S₀ .F F) .Q ((e f).reverse ++ S₀ .Q)) .Q [] = S₂ := by
    funext x; cases x <;> rfl
  rw [e₂] at h₇
  have h₈ := take_rch (M := prog) (l₁ := .tw b) (l₂ := .mw b) (next := .tu b) (bad := .no) rfl rfl
    (by decide) (by decide) (by decide) (S := S₂) (p := e w) (rest := W) rfl rfl rfl
  set S₃ := st SC TC EC F W (delimit (e u) ++ U) (delimit (e v) ++ V) (e w) [] []
  have e₃ : update (update S₂ .W W) .HW (e w) = S₃ := by funext x; cases x <;> rfl
  rw [e₃] at h₈
  have h₉ := take_rch (M := prog) (l₁ := .tu b) (l₂ := .mu b) (next := .tv b) (bad := .no) rfl rfl
    (by decide) (by decide) (by decide) (S := S₃) (p := e u) (rest := U) rfl rfl rfl
  set S₄ := st SC TC EC F W U (delimit (e v) ++ V) (e w) (e u) []
  have e₄ : update (update S₃ .U U) .HU (e u) = S₄ := by funext x; cases x <;> rfl
  rw [e₄] at h₉
  have h₁₀ := take_rch (M := prog) (l₁ := .tv b) (l₂ := .mv b) (next := .sf b) (bad := .no) rfl
    rfl (by decide) (by decide) (by decide) (S := S₄) (p := e v) (rest := V) rfl rfl rfl
  set S₅ := st SC TC EC F W U V (e w) (e u) (e v)
  have e₅ : update (update S₄ .V V) .HV (e v) = S₅ := by funext x; cases x <;> rfl
  rw [e₅] at h₁₀
  have h₁₁ : Seg prog .no (4 * (e s).length + 6) (.sf b) S₅ (f == 0 || u == s) .n0 S₅ := by
    by_cases hf : f = 0
    · have hb : b = false := by simp [b, hf]
      rw [hb]
      exact (Seg.of_rch (Rch.of_run fun v => ⟨v, Run.single (by simp [prog, TM2.stepAux])⟩)).of_eq
        (by simp [hf]) |>.mono (by omega)
    · have hb : b = true := by simp [b, hf]
      rw [hb]
      have r : Rch prog 1 (.sf true) S₅ (.tst .sU) S₅ :=
        Rch.of_run fun v => ⟨v, Run.single (by simp [prog, TM2.stepAux])⟩
      have t₁ : Seg prog .no (4 * (e s).length + 5) (.tst .sU) S₅ (u == s) .n0 S₅ :=
        (site_seg .sU (q := e s) (p := e u) (rest := sr) rfl rfl rfl rfl).of_eq
          (decide_encodeNat _ _)
      exact ((Seg.of_rch r).trans fun _ => t₁).of_eq (by simp [hf]) |>.mono (by omega)
  have h₁₂ := look_seg SC TC EC t v w hT fs ws us vs (e u)
  have h₁₃ := clr_rch (M := prog) (self := .k0) (next := .k1) rfl S₅
  have h₁₄ := clr_rch (M := prog) (self := .k1) (next := .k2) rfl (update S₅ .HW [])
  have h₁₅ := clr_rch (M := prog) (self := .k2) (next := .a0) rfl
    (update (update S₅ .HW []) .HU [])
  have e₆ : update (update (update S₅ .HW []) .HU []) .HV [] = st SC TC EC F W U V [] [] [] := by
    funext x; cases x <;> rfl
  rw [e₆] at h₁₅
  have hlen : (e s).length ≤ SC.length := by simp [SC, length_delimit]; omega
  have chain := ((((Seg.of_rch h₁).trans fun _ => h₂).trans fun _ =>
    Seg.of_rch ((((((((h₃.trans h₄).trans h₅).trans h₆).trans h₇).trans h₈).trans h₉).trans
      h₁₀))).trans fun _ => h₁₁.trans fun _ => h₁₂.trans fun _ =>
        Seg.of_rch ((h₁₃.trans h₁₄).trans h₁₅))
  refine (chain.of_eq (by simp [bodyOk, Bool.and_assoc])).mono ?_
  have k₁ : (bitEncode us).length = U.length := rfl
  have k₂ : (bitEncode ws).length = W.length := rfl
  have k₃ : s.size ≤ SC.length := by
    simpa [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] using hlen
  simp [S₀, S₅, st, length_delimit]
  omega

end Body2

section Loop

variable (SC TC EC : List Bool)

/- The total length of the walk columns. -/
def tot (fs ws us vs : List ℕ) : ℕ :=
  SC.length + TC.length + (bitEncode fs).length + (bitEncode ws).length + (bitEncode us).length +
    (bitEncode vs).length

theorem length_bitEncode_cons (n : ℕ) (l : List ℕ) :
    (bitEncode (n :: l)).length = 2 * (e n).length + 1 + (bitEncode l).length := by
  simp [bitEncode_cons, length_delimit]

/- The walk loop. -/
theorem loop_seg (s t : ℕ) (hS : ∃ r, SC = delimit (e s) ++ r)
    (hT : ∃ r, TC = delimit (e t) ++ r) :
    ∀ (fs ws us vs : List ℕ), Seg prog .no (((bitEncode fs).length + 1) *
      (8 * tot SC TC fs ws us vs + 48)) .a0
      (st SC TC EC (bitEncode fs) (bitEncode ws) (bitEncode us) (bitEncode vs) [] [] [])
      (walkSem s t fs ws us vs) .z4 (st SC TC EC [] [] [] [] [] [] [])
  | [], ws, us, vs => by
      set S₀ := st SC TC EC [] (bitEncode ws) (bitEncode us) (bitEncode vs) [] [] []
      have h₁ : Rch prog 1 .a0 S₀ .z1 S₀ :=
        (peekB_rch (M := prog) (self := .a0) rfl S₀).of_eq rfl rfl
      cases ws with
      | cons w ws =>
        have h₂ : Rch prog 1 .z1 S₀ .no S₀ := (peekB_rch (M := prog) (self := .z1) rfl S₀).of_eq
          (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        have hf : walkSem s t [] (w :: ws) us vs = false := rfl
        exact ⟨S₀, by rw [hf]; exact (h₁.trans h₂).mono (by simp [bitEncode_nil]),
          fun h => absurd h (by rw [hf]; decide)⟩
      | nil =>
        have h₂ : Rch prog 1 .z1 S₀ .z2 S₀ := (peekB_rch (M := prog) (self := .z1) rfl S₀).of_eq
          rfl rfl
        cases us with
        | cons u us =>
          have h₃ : Rch prog 1 .z2 S₀ .no S₀ :=
            (peekB_rch (M := prog) (self := .z2) rfl S₀).of_eq
              (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have hf : walkSem s t [] [] (u :: us) vs = false := rfl
          exact ⟨S₀, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (by simp [bitEncode_nil]),
            fun h => absurd h (by rw [hf]; decide)⟩
        | nil =>
          have h₃ : Rch prog 1 .z2 S₀ .z3 S₀ :=
            (peekB_rch (M := prog) (self := .z2) rfl S₀).of_eq rfl rfl
          cases vs with
          | cons v vs =>
            have h₄ : Rch prog 1 .z3 S₀ .no S₀ :=
              (peekB_rch (M := prog) (self := .z3) rfl S₀).of_eq
                (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
            have hf : walkSem s t [] [] [] (v :: vs) = false := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono
              (B' := ((bitEncode ([] : List ℕ)).length + 1) *
                (8 * tot SC TC [] [] [] (v :: vs) + 48))
              (by simp [bitEncode_nil])
            exact ⟨S₀, by rw [hf]; exact r, fun h => absurd h (by rw [hf]; decide)⟩
          | nil =>
            have h₄ : Rch prog 1 .z3 S₀ .z4 S₀ :=
              (peekB_rch (M := prog) (self := .z3) rfl S₀).of_eq rfl rfl
            have hf : walkSem s t [] [] [] [] = true := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono
              (B' := ((bitEncode ([] : List ℕ)).length + 1) * (8 * tot SC TC [] [] [] [] + 48))
              (by simp [bitEncode_nil])
            exact ⟨S₀, by rw [hf]; exact r, fun _ => rfl⟩
  | f :: fs, ws, us, vs => by
      set S₀ := st SC TC EC (bitEncode (f :: fs)) (bitEncode ws) (bitEncode us) (bitEncode vs)
        [] [] []
      have h₁ : Rch prog 1 .a0 S₀ .a1 S₀ := (peekB_rch (M := prog) (self := .a0) rfl S₀).of_eq
        (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
      have hF : 1 ≤ (bitEncode (f :: fs)).length := by rw [length_bitEncode_cons]; omega
      cases ws with
      | nil =>
        have h₂ : Rch prog 1 .a1 S₀ .no S₀ := (peekB_rch (M := prog) (self := .a1) rfl S₀).of_eq
          rfl rfl
        have hf : walkSem s t (f :: fs) [] us vs = false := rfl
        have hB : 2 ≤ ((bitEncode (f :: fs)).length + 1) *
            (8 * tot SC TC (f :: fs) [] us vs + 48) := by nlinarith
        exact ⟨S₀, by rw [hf]; exact (h₁.trans h₂).mono hB,
          fun h => absurd h (by rw [hf]; decide)⟩
      | cons w ws =>
        cases us with
        | nil =>
          have h₂ : Seg prog .no 1 .a1 S₀ (w != 0) .a2 S₀ :=
            ⟨S₀, (peekB_rch (M := prog) (self := .a1) rfl S₀).of_eq (top_bit w _ _ _ _) rfl,
              fun _ => rfl⟩
          have h₃ : Rch prog 1 .a2 S₀ .no S₀ :=
            (peekB_rch (M := prog) (self := .a2) rfl S₀).of_eq rfl rfl
          have := ((Seg.of_rch h₁).trans fun _ => h₂.trans fun _ => Seg.of_rch h₃)
          obtain ⟨S', r, -⟩ := this
          have hf : walkSem s t (f :: fs) (w :: ws) [] vs = false := rfl
          refine ⟨S', ?_, fun h => absurd h (by rw [hf]; decide)⟩
          have hr : (if (true && ((w != 0) && true)) = true then Lab.no else Lab.no) = Lab.no := by
            split <;> rfl
          rw [hr] at r
          have hB : 1 + (1 + 1) ≤
              ((bitEncode (f :: fs)).length + 1) * (8 * tot SC TC (f :: fs) (w :: ws) [] vs + 48) :=
            by nlinarith
          rw [hf]; exact r.mono hB
        | cons u us =>
          cases vs with
          | nil =>
            have h₂ : Seg prog .no 1 .a1 S₀ (w != 0) .a2 S₀ :=
              ⟨S₀, (peekB_rch (M := prog) (self := .a1) rfl S₀).of_eq (top_bit w _ _ _ _) rfl,
                fun _ => rfl⟩
            have h₃ : Rch prog 1 .a2 S₀ .a3 S₀ :=
              (peekB_rch (M := prog) (self := .a2) rfl S₀).of_eq
                (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
            have h₄ : Rch prog 1 .a3 S₀ .no S₀ :=
              (peekB_rch (M := prog) (self := .a3) rfl S₀).of_eq rfl rfl
            obtain ⟨S', r, -⟩ := ((Seg.of_rch h₁).trans fun _ => h₂.trans fun _ =>
              Seg.of_rch (h₃.trans h₄))
            have hf : walkSem s t (f :: fs) (w :: ws) (u :: us) [] = false := rfl
            refine ⟨S', ?_, fun h => absurd h (by rw [hf]; decide)⟩
            have hr : (if (true && ((w != 0) && true)) = true then Lab.no else Lab.no) =
                Lab.no := by split <;> rfl
            rw [hr] at r
            have hB : 1 + (1 + (1 + 1)) ≤ ((bitEncode (f :: fs)).length + 1) *
                (8 * tot SC TC (f :: fs) (w :: ws) (u :: us) [] + 48) := by nlinarith
            rw [hf]; exact r.mono hB
          | cons v vs =>
            have h₂ := body_seg SC TC EC s t hS hT f w u v fs ws us vs
            have h₃ := loop_seg s t hS hT fs ws us vs
            have hl := length_bitEncode_cons f fs
            have ht : tot SC TC fs ws us vs ≤
                tot SC TC (f :: fs) (w :: ws) (u :: us) (v :: vs) := by
              simp only [tot, length_bitEncode_cons]; omega
            have hF' : (bitEncode fs).length + 1 ≤ (bitEncode (f :: fs)).length := by
              rw [hl]; omega
            refine (h₂.trans fun _ => h₃).of_eq rfl |>.mono ?_
            have m₁ := Nat.mul_le_mul_left ((bitEncode fs).length + 1) ht
            change 8 * tot SC TC (f :: fs) (w :: ws) (u :: us) (v :: vs) + 40 + _ ≤ _
            nlinarith

end Loop

/- The step bound of the walk phase, in the total length of its columns. -/
def bound (L : ℕ) : ℕ := (L + 1) * (8 * L + 48) + 12 * L + 30

/- **The walk phase.** From the canonical encodings of its columns, the walk phase reaches `yes`
exactly when `phaseSem` holds, and `no` otherwise. -/
theorem run (sC tC eC fs ws us vs : List ℕ) : ∃ S', Rch prog
    (bound ((bitEncode sC).length + (bitEncode tC).length + (bitEncode eC).length +
      (bitEncode fs).length + (bitEncode ws).length + (bitEncode us).length +
      (bitEncode vs).length)) .st0
    (st (bitEncode sC) (bitEncode tC) (bitEncode eC) (bitEncode fs) (bitEncode ws) (bitEncode us)
      (bitEncode vs) [] [] [])
    (if phaseSem sC tC eC fs ws us vs then .yes else .no) S' := by
  set S₀ := st (bitEncode sC) (bitEncode tC) (bitEncode eC) (bitEncode fs) (bitEncode ws)
    (bitEncode us) (bitEncode vs) [] [] []
  cases sC with
  | nil =>
    exact ⟨S₀, ((peekB_rch (M := prog) (self := .st0) rfl S₀).of_eq rfl rfl).mono
      (by unfold bound; omega)⟩
  | cons s sr =>
  cases tC with
  | nil =>
    have h₁ : Rch prog 1 .st0 S₀ .st1 S₀ := (peekB_rch (M := prog) (self := .st0) rfl S₀).of_eq
      (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
    exact ⟨S₀, (h₁.trans ((peekB_rch (M := prog) (self := .st1) rfl S₀).of_eq rfl rfl)).mono
      (by unfold bound; omega)⟩
  | cons t tr =>
  have h₁ : Rch prog 1 .st0 S₀ .st1 S₀ := (peekB_rch (M := prog) (self := .st0) rfl S₀).of_eq
    (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₂ : Rch prog 1 .st1 S₀ .a0 S₀ := (peekB_rch (M := prog) (self := .st1) rfl S₀).of_eq
    (by simp only [S₀, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₃ := loop_seg (bitEncode (s :: sr)) (bitEncode (t :: tr)) (bitEncode eC) s t
    ⟨_, bitEncode_cons s sr⟩ ⟨_, bitEncode_cons t tr⟩ fs ws us vs
  set SC := bitEncode (s :: sr)
  set TC := bitEncode (t :: tr)
  set S₁ := st SC TC (bitEncode eC) [] [] [] [] [] [] []
  have hl : (bitEncode fs).length + 1 ≤ (bitEncode fs).length + 1 := le_rfl
  have hB : ((bitEncode fs).length + 1) * (8 * tot SC TC fs ws us vs + 48) ≤
      ((SC.length + TC.length + (bitEncode eC).length + (bitEncode fs).length +
        (bitEncode ws).length + (bitEncode us).length + (bitEncode vs).length) + 1) *
        (8 * (SC.length + TC.length + (bitEncode eC).length + (bitEncode fs).length +
        (bitEncode ws).length + (bitEncode us).length + (bitEncode vs).length) + 48) := by
    unfold tot; nlinarith
  obtain ⟨S₂, r₃, hS₂⟩ := h₃
  by_cases hw : walkSem s t fs ws us vs = true
  · rw [hS₂ hw] at r₃
    simp only [hw, ite_true] at r₃
    cases eC with
    | nil =>
      have h₄ : Rch prog 1 .z4 S₁ .yes S₁ := (peekB_rch (M := prog) (self := .z4) rfl S₁).of_eq
        rfl rfl
      refine ⟨S₁, (((h₁.trans h₂).trans r₃).trans h₄).of_eq (by simp [phaseSem, hw]) rfl |>.mono
        ?_⟩
      unfold bound; nlinarith
    | cons a eC =>
      have h₄ : Rch prog 1 .z4 S₁ .z5 S₁ := (peekB_rch (M := prog) (self := .z4) rfl S₁).of_eq
        (by simp only [S₁, st, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
      have h₅ := take_rch (M := prog) (l₁ := .z5) (l₂ := .z6) (next := .tst .zT) (bad := .no) rfl
        rfl (by decide) (by decide) (by decide) (S := S₁) (p := e s) (rest := bitEncode sr)
        rfl rfl rfl
      have h₆ : Seg prog .no (4 * (e t).length + 5) (.tst .zT) (update (update S₁ .S
          (bitEncode sr)) .HU (e s)) (s == t) .yes (update (update S₁ .S (bitEncode sr)) .HU
          (e s)) :=
        (site_seg .zT (q := e t) (p := e s) (rest := bitEncode tr) rfl rfl rfl rfl).of_eq
          (decide_encodeNat _ _)
      obtain ⟨S₃, r₆, -⟩ := h₆
      refine ⟨S₃, ((((h₁.trans h₂).trans r₃).trans h₄).trans (h₅.trans r₆)).of_eq
        (by by_cases hst : s = t
            · subst hst; simp [phaseSem, hw]
            · simp [phaseSem, hw, hst]) rfl |>.mono ?_⟩
      have k₁ : (e s).length ≤ SC.length := by simp [SC, bitEncode_cons, length_delimit]; omega
      have k₂ : (e t).length ≤ TC.length := by simp [TC, bitEncode_cons, length_delimit]; omega
      unfold bound; nlinarith
  · have hw' : walkSem s t fs ws us vs = false := by simpa using hw
    simp only [hw', Bool.false_eq_true, ite_false] at r₃
    refine ⟨S₂, ((h₁.trans h₂).trans r₃).of_eq (by simp [phaseSem, hw']) rfl |>.mono ?_⟩
    unfold bound; nlinarith

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Walk
