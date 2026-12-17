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
# The arc phase of the k-Flow Weight Assignment verifier

A component on `Bool` stacks that starts with the canonical encodings of the columns `[s]`, `[t]`
(on `S`, `T`), the outer arc records (tails `us`, heads `vs`, tail ranks `rs`, head ranks `rhs`, on
`U`, `V`, `R`, `RH`) and the inner arc records (tails, heads and tail ranks, on `IU`, `IV`, `IR`).
For each outer record `(u, v, r, rh)` it checks `r < rh`, `v ≠ s` and `u ≠ t`, then runs over the
inner records `(u', v', r')`: an equal tail forces an equal rank (`u = u' → r = r'`), a head equal
to an inner tail forces the head rank (`v = u' → rh = r'`), and it records whether some inner head
is `u` and some inner tail is `v`. It requires `u = s` or an inner head equal to `u`, and `v = t` or
an inner tail equal to `v`, and restores the inner columns. `run` says it halts at `yes` exactly
when `phaseSem` holds.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Arcs

/- The stacks. -/
inductive K | S | T | U | V | R | RH | IU | IV | IR | TU | TV | TR | HU | HV | HR | HRH | Q | S1
  | S2
  deriving DecidableEq

/- The comparison sites, with the flags the inner loop carries. -/
inductive Site | vS | uT | uS | vT (p : Bool)
  | iA (p s : Bool) | iB (p s : Bool) | iC (p s : Bool) | iD (p s : Bool) | iE (p s : Bool)
  deriving DecidableEq

/- The labels. -/
inductive Lab | st0 | st1 | o0 | o1 | o2 | o3 | e1 | e2 | e3
  | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8 | lt (f : Bool) | lr1 (o : Bool) | lr2 (o : Bool)
  | tst (σ : Site) | r1 (σ : Site) (o : Bool) | r2 (σ : Site) (o : Bool)
  | i0 (p s : Bool) | i1 (p s : Bool) | i2 (p s : Bool) | mf (p s : Bool) | mg (p s : Bool)
  | mh (p s : Bool) | j1 (p s : Bool) | j2 (p s : Bool) | j3 (p s : Bool)
  | w1 | w2 | w3 | c1 | c2 | c3 | c4 | yes | no
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.S, .T, .U, .V, .R, .RH, .IU, .IV, .IR, .TU, .TV, .TR, .HU, .HV, .HR, .HRH, .Q,
    .S1, .S2], by decide⟩
  complete k := by cases k <;> decide

/- Pairs of flags. -/
def bb : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/- Every site, listed. -/
def allSites : List Site :=
  [Site.vS, .uT, .uS, .vT false, .vT true] ++
    bb.flatMap fun q => [Site.iA q.1 q.2, .iB q.1 q.2, .iC q.1 q.2, .iD q.1 q.2, .iE q.1 q.2]

/- Every label, listed. -/
def allLabs : List Lab :=
  [Lab.st0, .st1, .o0, .o1, .o2, .o3, .e1, .e2, .e3, .k1, .k2, .k3, .k4, .k5, .k6, .k7, .k8] ++
    [false, true].flatMap (fun f => [Lab.lt f, .lr1 f, .lr2 f]) ++
    allSites.flatMap (fun σ => [Lab.tst σ, .r1 σ false, .r1 σ true, .r2 σ false, .r2 σ true]) ++
    bb.flatMap (fun q => [Lab.i0 q.1 q.2, .i1 q.1 q.2, .i2 q.1 q.2, .mf q.1 q.2, .mg q.1 q.2,
      .mh q.1 q.2, .j1 q.1 q.2, .j2 q.1 q.2, .j3 q.1 q.2]) ++
    [Lab.w1, .w2, .w3, .c1, .c2, .c3, .c4, .yes, .no]

set_option maxRecDepth 20000 in
instance : Fintype Lab where
  elems := ⟨↑allLabs, by decide⟩
  complete l := by cases l <;> (repeat' (rename_i x; cases x)) <;> decide

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification Kit

/- The raw stack of a site. -/
def Site.h : Site → K
  | .vS => .HV | .uT => .HU | .uS => .HU | .vT _ => .HV | .iA _ _ => .HU | .iB _ _ => .HR
  | .iC _ _ => .HV | .iD _ _ => .HRH | .iE _ _ => .HU

/- The column of a site. -/
def Site.x : Site → K
  | .vS => .S | .uT => .T | .uS => .S | .vT _ => .T | .iA _ _ => .IU | .iB _ _ => .IR
  | .iC _ _ => .IU | .iD _ _ => .IR | .iE _ _ => .IV

/- Where a site continues, by the outcome of its comparison. -/
def Site.out : Site → Bool → Lab
  | .vS, o => if o then .no else .tst .uT
  | .uT, o => if o then .no else .tst .uS
  | .uS, o => .tst (.vT o)
  | .vT p, o => .i0 p o
  | .iA p s, o => if o then .tst (.iB p s) else .tst (.iC p s)
  | .iB p s, o => if o then .tst (.iC p s) else .no
  | .iC p s, o => if o then .tst (.iD p s) else .tst (.iE p s)
  | .iD p _, o => if o then .tst (.iE p true) else .no
  | .iE p s, o => .mf (p || o) s

/- The program. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .st0 => peekB .S .st1 .st1 .no
  | .st1 => peekB .T .o0 .o0 .no
  | .o0 => peekB .U .o1 .o1 .e1
  | .e1 => peekB .V .no .no .e2
  | .e2 => peekB .R .no .no .e3
  | .e3 => peekB .RH .no .no .yes
  | .o1 => peekB .V .o2 .o2 .no
  | .o2 => peekB .R .o3 .o3 .no
  | .o3 => peekB .RH .k1 .k1 .no
  | .k1 => readB .U .Q .k1 .k2 .no
  | .k2 => moveAll .Q .HU .k2 .k3
  | .k3 => readB .V .Q .k3 .k4 .no
  | .k4 => moveAll .Q .HV .k4 .k5
  | .k5 => readB .R .Q .k5 .k6 .no
  | .k6 => moveAll .Q .HR .k6 .k7
  | .k7 => readB .RH .Q .k7 .k8 .no
  | .k8 => moveAll .Q .HRH .k8 (.lt false)
  | .lt f => ltRaw .HR .HRH .S1 .S2 .lt .lr1 f
  | .lr1 o => moveAll .S1 .HR (.lr1 o) (.lr2 o)
  | .lr2 o => moveAll .S2 .HRH (.lr2 o) (if o then .tst .vS else .no)
  | .tst σ => eqHB σ.h σ.x .S1 .S2 (.tst σ) (.r1 σ true) (.r1 σ false)
  | .r1 σ o => moveAll .S1 σ.h (.r1 σ o) (.r2 σ o)
  | .r2 σ o => moveAll .S2 σ.x (.r2 σ o) (σ.out o)
  | .i0 p s => peekB .IU (.i1 p s) (.i1 p s) (.j1 p s)
  | .i1 p s => peekB .IV (.i2 p s) (.i2 p s) .no
  | .i2 p s => peekB .IR (.tst (.iA p s)) (.tst (.iA p s)) .no
  | .mf p s => mvBlk .IU .TU (.mf p s) (.mg p s)
  | .mg p s => mvBlk .IV .TV (.mg p s) (.mh p s)
  | .mh p s => mvBlk .IR .TR (.mh p s) (.i0 p s)
  | .j1 p s => peekB .IV .no .no (.j2 p s)
  | .j2 p s => peekB .IR .no .no (.j3 p s)
  | .j3 p s => .goto fun _ => if p && s then .w1 else .no
  | .w1 => moveAll .TU .IU .w1 .w2
  | .w2 => moveAll .TV .IV .w2 .w3
  | .w3 => moveAll .TR .IR .w3 .c1
  | .c1 => clr .HU .c1 .c2
  | .c2 => clr .HV .c2 .c3
  | .c3 => clr .HR .c3 .c4
  | .c4 => clr .HRH .c4 .o0
  | .yes | .no => .halt

/-! ## Semantics -/

/- The inner loop for the outer record `(u, v, r, rh)`, with the flags `p` (some inner head is `u`)
and `s` (some inner tail is `v`). -/
def innerSem (u v r rh : ℕ) : List ℕ → List ℕ → List ℕ → Bool → Bool → Bool
  | [], [], [], p, s => p && s
  | iu :: ius, iv :: ivs, ir :: irs, p, s =>
      (iu != u || ir == r) && (iu != v || ir == rh) &&
        innerSem u v r rh ius ivs irs (p || iv == u) (s || iu == v)
  | _, _, _, _, _ => false

/- The outer loop. -/
def outerSem (s t : ℕ) (ius ivs irs : List ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | [], [], [], [] => true
  | u :: us, v :: vs, r :: rs, rh :: rhs =>
      decide (r < rh) && (v != s) && (u != t) && innerSem u v r rh ius ivs irs (u == s) (v == t) &&
        outerSem s t ius ivs irs us vs rs rhs
  | _, _, _, _ => false

/- What the arc phase computes. -/
def phaseSem (sC tC us vs rs rhs ius ivs irs : List ℕ) : Bool :=
  match sC, tC with
  | s :: _, t :: _ => outerSem s t ius ivs irs us vs rs rhs
  | _, _ => false

/-! ## Stacks -/

/- The contents of the stacks other than the buffers. -/
structure Regs where
  /- The column `[s]`. -/
  s : List Bool
  /- The column `[t]`. -/
  t : List Bool
  /- The outer tails. -/
  u : List Bool
  /- The outer heads. -/
  v : List Bool
  /- The outer tail ranks. -/
  r : List Bool
  /- The outer head ranks. -/
  rh : List Bool
  /- The inner tails. -/
  iu : List Bool
  /- The inner heads. -/
  iv : List Bool
  /- The inner tail ranks. -/
  ir : List Bool
  /- The visited inner tails. -/
  tu : List Bool
  /- The visited inner heads. -/
  tv : List Bool
  /- The visited inner tail ranks. -/
  tr : List Bool
  /- The held tail. -/
  hu : List Bool
  /- The held head. -/
  hv : List Bool
  /- The held tail rank. -/
  hr : List Bool
  /- The held head rank. -/
  hrh : List Bool

/- The stacks of the registers, with empty buffers. -/
def Regs.stk (X : Regs) : Stk K
  | .S => X.s | .T => X.t | .U => X.u | .V => X.v | .R => X.r | .RH => X.rh | .IU => X.iu
  | .IV => X.iv | .IR => X.ir | .TU => X.tu | .TV => X.tv | .TR => X.tr | .HU => X.hu
  | .HV => X.hv | .HR => X.hr | .HRH => X.hrh | _ => []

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

theorem reverse_bitEncode_cons (n : ℕ) (l : List ℕ) (acc : List Bool) :
    (bitEncode l).reverse ++ ((delimit (e n)).reverse ++ acc) =
      (bitEncode (n :: l)).reverse ++ acc := by
  simp [bitEncode_cons]

/-! ## The inner loop -/

theorem beq_symm (a b : ℕ) : (a == b) = (b == a) := by
  by_cases h : a = b
  · simp [h]
  · have h' : ¬ b = a := fun h' => h h'.symm
    simp [h, h']

section Inner

variable (X : Regs) (u v r rh iu iv ir : ℕ) (ius ivs irs : List ℕ)

/- The registers after visiting one inner record. -/
def Regs.step (X : Regs) (ius ivs irs : List ℕ) (iu iv ir : ℕ) : Regs :=
  { X with iu := bitEncode ius, iv := bitEncode ivs, ir := bitEncode irs,
           tu := (delimit (e iu)).reverse ++ X.tu, tv := (delimit (e iv)).reverse ++ X.tv,
           tr := (delimit (e ir)).reverse ++ X.tr }

variable (hu : X.hu = e u) (hv : X.hv = e v) (hr : X.hr = e r) (hrh : X.hrh = e rh)
  (hiu : X.iu = bitEncode (iu :: ius)) (hiv : X.iv = bitEncode (iv :: ivs))
  (hir : X.ir = bitEncode (ir :: irs))
include hu hv hr hrh hiu hiv hir

omit hv hr hrh in
/- The last comparison of an inner record and its move to the visited stacks. -/
theorem partE (p s' : Bool) :
    Rch prog (5 * ((e iu).length + (e iv).length + (e ir).length) + 8) (.tst (.iE p s')) X.stk
      (.i0 (p || iv == u) s') (X.step ius ivs irs iu iv ir).stk := by
  have t := site_rch (.iE p s') (q := e iv) (p := e u) (rest := bitEncode ivs) (S := X.stk)
    (by simp [Site.x, Regs.stk, hiv, bitEncode_cons]) (by simp [Site.h, Regs.stk, hu]) rfl rfl
  simp only [Site.out, decide_encodeNat, beq_symm u iv] at t
  have m₁ := mvBlk_rch (M := prog) (self := .mf (p || iv == u) s') (next := .mg (p || iv == u) s')
    rfl (by decide) (q := e iu) (rest := bitEncode ius) (S := X.stk)
    (by simp [Regs.stk, hiu, bitEncode_cons])
  have m₂ := mvBlk_rch (M := prog) (self := .mg (p || iv == u) s') (next := .mh (p || iv == u) s')
    rfl (by decide) (q := e iv) (rest := bitEncode ivs)
    (S := update (update X.stk .IU (bitEncode ius)) .TU ((delimit (e iu)).reverse ++ X.stk .TU))
    (by simp [Regs.stk, hiv, bitEncode_cons])
  have m₃ := mvBlk_rch (M := prog) (self := .mh (p || iv == u) s') (next := .i0 (p || iv == u) s')
    rfl (by decide) (q := e ir) (rest := bitEncode irs)
    (S := update (update (update (update X.stk .IU (bitEncode ius)) .TU
      ((delimit (e iu)).reverse ++ X.stk .TU)) .IV (bitEncode ivs)) .TV
      ((delimit (e iv)).reverse ++ (update (update X.stk .IU (bitEncode ius)) .TU
        ((delimit (e iu)).reverse ++ X.stk .TU)) .TV))
    (by simp [Regs.stk, hir, bitEncode_cons])
  have chain := ((t.trans m₁).trans m₂).trans m₃
  refine (chain.of_eq rfl ?_).mono ?_
  · funext k
    cases k <;> simp [Regs.stk, Regs.step]
  · omega

omit hr in
/- The comparisons of the head with an inner record. -/
theorem partC (p s : Bool) :
    Seg prog .no (13 * ((e iu).length + (e iv).length + (e ir).length) + 18) (.tst (.iC p s))
      X.stk (iu != v || ir == rh) (.i0 (p || iv == u) (s || iu == v))
      (X.step ius ivs irs iu iv ir).stk := by
  have tC := site_rch (.iC p s) (q := e iu) (p := e v) (rest := bitEncode ius) (S := X.stk)
    (by simp [Site.x, Regs.stk, hiu, bitEncode_cons]) (by simp [Site.h, Regs.stk, hv]) rfl rfl
  simp only [Site.out, decide_encodeNat] at tC
  by_cases hvi : v = iu
  · subst hvi
    simp only [beq_self_eq_true, ite_true] at tC
    have tD := site_rch (.iD p s) (q := e ir) (p := e rh) (rest := bitEncode irs) (S := X.stk)
      (by simp [Site.x, Regs.stk, hir, bitEncode_cons]) (by simp [Site.h, Regs.stk, hrh]) rfl rfl
    simp only [Site.out, decide_encodeNat] at tD
    by_cases hri : rh = ir
    · subst hri
      simp only [beq_self_eq_true, ite_true] at tD
      have tE := partE X u v iv rh ius ivs irs hu hiu hiv hir p true
      simp only [beq_self_eq_true, Bool.or_true, bne_self_eq_false]
      exact (Seg.of_rch ((tC.trans tD).trans tE)).mono (by omega)
    · refine ⟨X.stk, ?_, fun h => (hri (by simp at h; exact h.symm)).elim⟩
      have : (if (v != v || ir == rh) = true then Lab.i0 (p || iv == u) (s || v == v) else
          Lab.no) = Lab.no := by
        have : ¬ ir = rh := fun h => hri h.symm
        simp [this]
      rw [this]
      simp only [show (rh == ir) = false by simpa using hri, Bool.false_eq_true, ite_false] at tD
      exact (tC.trans tD).mono (by omega)
  · have hvi' : (v == iu) = false := by simpa using hvi
    simp only [hvi', Bool.false_eq_true, ite_false] at tC
    have tE := partE X u iu iv ir ius ivs irs hu hiu hiv hir p s
    have hne : iu ≠ v := fun h => hvi h.symm
    have hs : (s || iu == v) = s := by simp [hne]
    have hc : (iu != v || ir == rh) = true := by simp [hne]
    rw [hs, hc]
    exact (Seg.of_rch (tC.trans tE)).mono (by omega)

/- One inner record. -/
theorem inner_body (p s : Bool) :
    Seg prog .no (25 * ((e iu).length + (e iv).length + (e ir).length) + 40) (.i0 p s) X.stk
      ((iu != u || ir == r) && (iu != v || ir == rh)) (.i0 (p || iv == u) (s || iu == v))
      (X.step ius ivs irs iu iv ir).stk := by
  have h₁ : Rch prog 1 (.i0 p s) X.stk (.i1 p s) X.stk :=
    (peekB_rch (M := prog) (self := .i0 p s) rfl X.stk).of_eq
      (by simp only [Regs.stk, hiu, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₂ : Rch prog 1 (.i1 p s) X.stk (.i2 p s) X.stk :=
    (peekB_rch (M := prog) (self := .i1 p s) rfl X.stk).of_eq
      (by simp only [Regs.stk, hiv, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₃ : Rch prog 1 (.i2 p s) X.stk (.tst (.iA p s)) X.stk :=
    (peekB_rch (M := prog) (self := .i2 p s) rfl X.stk).of_eq
      (by simp only [Regs.stk, hir, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have tA := site_rch (.iA p s) (q := e iu) (p := e u) (rest := bitEncode ius) (S := X.stk)
    (by simp [Site.x, Regs.stk, hiu, bitEncode_cons]) (by simp [Site.h, Regs.stk, hu]) rfl rfl
  simp only [Site.out, decide_encodeNat] at tA
  have pC := partC X u v rh iu iv ir ius ivs irs hu hv hrh hiu hiv hir p s
  by_cases hui : u = iu
  · subst hui
    simp only [beq_self_eq_true, ite_true] at tA
    have tB := site_rch (.iB p s) (q := e ir) (p := e r) (rest := bitEncode irs) (S := X.stk)
      (by simp [Site.x, Regs.stk, hir, bitEncode_cons]) (by simp [Site.h, Regs.stk, hr]) rfl rfl
    simp only [Site.out, decide_encodeNat] at tB
    by_cases hri : r = ir
    · subst hri
      simp only [beq_self_eq_true, ite_true] at tB
      refine (Seg.of_rch (((h₁.trans h₂).trans h₃).trans (tA.trans tB))).trans (fun _ => pC)
        |>.of_eq (by simp) |>.mono (by omega)
    · refine ⟨X.stk, ?_, fun h => (hri (by
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.symm)).elim⟩
      have : (if ((u != u || ir == r) && (u != v || ir == rh)) = true then
          Lab.i0 (p || iv == u) (s || u == v) else Lab.no) = Lab.no := by
        have : ¬ ir = r := fun h => hri h.symm
        simp [this]
      rw [this]
      simp only [show (r == ir) = false by simpa using hri, Bool.false_eq_true, ite_false] at tB
      exact (((h₁.trans h₂).trans h₃).trans (tA.trans tB)).mono (by omega)
  · have hui' : (u == iu) = false := by simpa using hui
    simp only [hui', Bool.false_eq_true, ite_false] at tA
    refine (Seg.of_rch (((h₁.trans h₂).trans h₃).trans tA)).trans (fun _ => pC)
      |>.of_eq (by have hne : iu ≠ u := fun h => hui h.symm; simp [hne]) |>.mono (by omega)

end Inner

/- The registers after the inner loop over `ius`, `ivs`, `irs`. -/
def Regs.done (X : Regs) (ius ivs irs : List ℕ) : Regs :=
  { X with iu := [], iv := [], ir := [], tu := (bitEncode ius).reverse ++ X.tu,
           tv := (bitEncode ivs).reverse ++ X.tv, tr := (bitEncode irs).reverse ++ X.tr }

/- The inner loop. -/
theorem inner_loop (u v r rh : ℕ) : ∀ (ius ivs irs : List ℕ) (p s : Bool) (X : Regs),
    X.hu = e u → X.hv = e v → X.hr = e r → X.hrh = e rh → X.iu = bitEncode ius →
    X.iv = bitEncode ivs → X.ir = bitEncode irs →
    Seg prog .no (25 * ((bitEncode ius).length + (bitEncode ivs).length +
      (bitEncode irs).length) + 4) (.i0 p s) X.stk (innerSem u v r rh ius ivs irs p s) .w1
      (X.done ius ivs irs).stk
  | [], ivs, irs, p, s, X, hu, hv, hr, hrh, hiu, hiv, hir => by
      have h₁ : Rch prog 1 (.i0 p s) X.stk (.j1 p s) X.stk :=
        (peekB_rch (M := prog) (self := .i0 p s) rfl X.stk).of_eq
          (by simp [Regs.stk, hiu, bitEncode_nil]) rfl
      cases ivs with
      | cons iv ivs =>
        have h₂ : Rch prog 1 (.j1 p s) X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .j1 p s) rfl X.stk).of_eq
            (by simp only [Regs.stk, hiv, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        have hf : innerSem u v r rh [] (iv :: ivs) irs p s = false := by
          cases irs <;> rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (by omega),
          fun h => absurd h (by rw [hf]; decide)⟩
      | nil =>
        have h₂ : Rch prog 1 (.j1 p s) X.stk (.j2 p s) X.stk :=
          (peekB_rch (M := prog) (self := .j1 p s) rfl X.stk).of_eq
            (by simp [Regs.stk, hiv, bitEncode_nil]) rfl
        cases irs with
        | cons ir irs =>
          have h₃ : Rch prog 1 (.j2 p s) X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .j2 p s) rfl X.stk).of_eq
              (by simp only [Regs.stk, hir, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have hf : innerSem u v r rh [] [] (ir :: irs) p s = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (by omega),
            fun h => absurd h (by rw [hf]; decide)⟩
        | nil =>
          have h₃ : Rch prog 1 (.j2 p s) X.stk (.j3 p s) X.stk :=
            (peekB_rch (M := prog) (self := .j2 p s) rfl X.stk).of_eq
              (by simp [Regs.stk, hir, bitEncode_nil]) rfl
          have h₄ : Rch prog 1 (.j3 p s) X.stk (if p && s then .w1 else .no) X.stk :=
            Rch.of_run fun v => ⟨v, Run.single (by simp [prog, TM2.stepAux])⟩
          have hd : X.done [] [] [] = X := by
            cases X
            simp only at hiu hiv hir
            subst hiu hiv hir
            rfl
          refine ⟨X.stk, ?_, fun _ => by rw [hd]⟩
          exact (((h₁.trans h₂).trans h₃).trans h₄).mono (by omega)
  | iu :: ius, ivs, irs, p, s, X, hu, hv, hr, hrh, hiu, hiv, hir => by
      have h₁ : Rch prog 1 (.i0 p s) X.stk (.i1 p s) X.stk :=
        (peekB_rch (M := prog) (self := .i0 p s) rfl X.stk).of_eq
          (by simp only [Regs.stk, hiu, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
      cases ivs with
      | nil =>
        have h₂ : Rch prog 1 (.i1 p s) X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .i1 p s) rfl X.stk).of_eq
            (by simp [Regs.stk, hiv, bitEncode_nil]) rfl
        have hf : innerSem u v r rh (iu :: ius) [] irs p s = false := rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (by omega),
          fun h => absurd h (by rw [hf]; decide)⟩
      | cons iv ivs =>
        cases irs with
        | nil =>
          have h₂ : Rch prog 1 (.i1 p s) X.stk (.i2 p s) X.stk :=
            (peekB_rch (M := prog) (self := .i1 p s) rfl X.stk).of_eq
              (by simp only [Regs.stk, hiv, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have h₃ : Rch prog 1 (.i2 p s) X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .i2 p s) rfl X.stk).of_eq
              (by simp [Regs.stk, hir, bitEncode_nil]) rfl
          have hf : innerSem u v r rh (iu :: ius) (iv :: ivs) [] p s = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (by omega),
            fun h => absurd h (by rw [hf]; decide)⟩
        | cons ir irs =>
          have hb := inner_body X u v r rh iu iv ir ius ivs irs hu hv hr hrh hiu hiv hir p s
          have hl := inner_loop u v r rh ius ivs irs (p || iv == u) (s || iu == v)
            (X.step ius ivs irs iu iv ir) hu hv hr hrh rfl rfl rfl
          have hd : (X.step ius ivs irs iu iv ir).done ius ivs irs =
              X.done (iu :: ius) (iv :: ivs) (ir :: irs) := by
            simp [Regs.step, Regs.done, bitEncode_cons]
          rw [hd] at hl
          refine (hb.trans fun _ => hl).of_eq rfl |>.mono ?_
          simp only [length_bitEncode_cons]
          omega

/-! ## The outer loop -/

/- The registers at the head of the outer loop. -/
def oregs (SC TC : List Bool) (us vs rs rhs ius ivs irs : List ℕ) : Regs :=
  ⟨SC, TC, bitEncode us, bitEncode vs, bitEncode rs, bitEncode rhs, bitEncode ius, bitEncode ivs,
    bitEncode irs, [], [], [], [], [], [], []⟩

/- The total length of the columns at the head of the outer loop. -/
def otot (SC TC : List Bool) (us vs rs rhs ius ivs irs : List ℕ) : ℕ :=
  SC.length + TC.length + (bitEncode us).length + (bitEncode vs).length + (bitEncode rs).length +
    (bitEncode rhs).length + (bitEncode ius).length + (bitEncode ivs).length +
    (bitEncode irs).length

theorem lt_seg {S : Stk K} {p q : List Bool} (hh : S .HR = p) (hu : S .HRH = q)
    (h₁ : S .S1 = []) (h₂ : S .S2 = []) :
    Seg prog .no (3 * p.length + 5) (.lt false) S (ltSer false p q) (.tst .vS) S :=
  ltRaw_seg (M := prog) (self := Lab.lt) (r₁ := Lab.lr1) (r₂ := Lab.lr2) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ⟨by decide, by decide, by decide, by decide, by decide,
      by decide⟩ hh hu h₁ h₂

/- One outer record. -/
theorem outer_body (s t : ℕ) (sr tr : List Bool) (u v r rh : ℕ)
    (us vs rs rhs ius ivs irs : List ℕ) :
    Seg prog .no (40 * otot (delimit (e s) ++ sr) (delimit (e t) ++ tr) (u :: us) (v :: vs)
      (r :: rs) (rh :: rhs) ius ivs irs + 60) .o0
      (oregs (delimit (e s) ++ sr) (delimit (e t) ++ tr) (u :: us) (v :: vs) (r :: rs) (rh :: rhs)
        ius ivs irs).stk
      (decide (r < rh) && (v != s) && (u != t) && innerSem u v r rh ius ivs irs (u == s) (v == t))
      .o0 (oregs (delimit (e s) ++ sr) (delimit (e t) ++ tr) us vs rs rhs ius ivs irs).stk := by
  set SC := delimit (e s) ++ sr
  set TC := delimit (e t) ++ tr
  set X₀ := oregs SC TC (u :: us) (v :: vs) (r :: rs) (rh :: rhs) ius ivs irs
  have p₁ : Rch prog 1 .o0 X₀.stk .o1 X₀.stk :=
    (peekB_rch (M := prog) (self := .o0) rfl X₀.stk).of_eq
      (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have p₂ : Rch prog 1 .o1 X₀.stk .o2 X₀.stk :=
    (peekB_rch (M := prog) (self := .o1) rfl X₀.stk).of_eq
      (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have p₃ : Rch prog 1 .o2 X₀.stk .o3 X₀.stk :=
    (peekB_rch (M := prog) (self := .o2) rfl X₀.stk).of_eq
      (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have p₄ : Rch prog 1 .o3 X₀.stk .k1 X₀.stk :=
    (peekB_rch (M := prog) (self := .o3) rfl X₀.stk).of_eq
      (by simp only [X₀, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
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
  have t₃ := take_rch (M := prog) (l₁ := .k5) (l₂ := .k6) (next := .k7) (bad := .no) rfl rfl
    (by decide) (by decide) (by decide) (S := X₂.stk) (p := e r) (rest := bitEncode rs) rfl rfl
    rfl
  set X₃ : Regs := { X₂ with r := bitEncode rs, hr := e r }
  have e₃ : update (update X₂.stk .R (bitEncode rs)) .HR (e r) = X₃.stk := by
    funext k; cases k <;> rfl
  rw [e₃] at t₃
  have t₄ := take_rch (M := prog) (l₁ := .k7) (l₂ := .k8) (next := .lt false) (bad := .no) rfl
    rfl (by decide) (by decide) (by decide) (S := X₃.stk) (p := e rh) (rest := bitEncode rhs) rfl
    rfl rfl
  set X₄ : Regs := { X₃ with rh := bitEncode rhs, hrh := e rh }
  have e₄ : update (update X₃.stk .RH (bitEncode rhs)) .HRH (e rh) = X₄.stk := by
    funext k; cases k <;> rfl
  rw [e₄] at t₄
  have q₁ : Seg prog .no (3 * (e r).length + 5) (.lt false) X₄.stk (decide (r < rh)) (.tst .vS)
      X₄.stk := (lt_seg (p := e r) (q := e rh) rfl rfl rfl rfl).of_eq (ltSer_false_encodeNat _ _)
  have q₂ : Seg prog .no (4 * (e s).length + 5) (.tst .vS) X₄.stk (v != s) (.tst .uT) X₄.stk := by
    have := site_rch .vS (q := e s) (p := e v) (rest := sr) (S := X₄.stk) rfl rfl rfl rfl
    simp only [Site.out, decide_encodeNat] at this
    refine ⟨X₄.stk, ?_, fun _ => rfl⟩
    by_cases h : v = s <;> simpa [h] using this
  have q₃ : Seg prog .no (4 * (e t).length + 5) (.tst .uT) X₄.stk (u != t) (.tst .uS) X₄.stk := by
    have := site_rch .uT (q := e t) (p := e u) (rest := tr) (S := X₄.stk) rfl rfl rfl rfl
    simp only [Site.out, decide_encodeNat] at this
    refine ⟨X₄.stk, ?_, fun _ => rfl⟩
    by_cases h : u = t <;> simpa [h] using this
  have q₄ : Rch prog (4 * (e s).length + 5) (.tst .uS) X₄.stk (.tst (.vT (u == s))) X₄.stk := by
    have := site_rch .uS (q := e s) (p := e u) (rest := sr) (S := X₄.stk) rfl rfl rfl rfl
    simpa only [Site.out, decide_encodeNat] using this
  have q₅ : Rch prog (4 * (e t).length + 5) (.tst (.vT (u == s))) X₄.stk
      (.i0 (u == s) (v == t)) X₄.stk := by
    have := site_rch (.vT (u == s)) (q := e t) (p := e v) (rest := tr) (S := X₄.stk) rfl rfl rfl
      rfl
    simpa only [Site.out, decide_encodeNat] using this
  have il := inner_loop u v r rh ius ivs irs (u == s) (v == t) X₄ rfl rfl rfl rfl rfl rfl rfl
  set X₅ := X₄.done ius ivs irs
  have w₁ := moveAll_rch (M := prog) (self := .w1) (next := .w2) rfl (by decide) X₅.stk
  have w₂ := moveAll_rch (M := prog) (self := .w2) (next := .w3) rfl (by decide)
    (update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU))
  have w₃ := moveAll_rch (M := prog) (self := .w3) (next := .c1) rfl (by decide)
    (update (update (update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .TV
      []) .IV (((update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU))
        .TV).reverse ++ (update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU))
          .IV))
  set X₆ : Regs := { X₄ with tu := [], tv := [], tr := [] }
  have e₆ : update (update (update (update (update (update X₅.stk .TU []) .IU
      ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .TV []) .IV (((update (update X₅.stk .TU []) .IU
        ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .TV).reverse ++ (update (update X₅.stk .TU []) .IU
          ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .IV)) .TR []) .IR
      (((update (update (update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU))
        .TV []) .IV (((update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU))
          .TV).reverse ++ (update (update X₅.stk .TU []) .IU ((X₅.stk .TU).reverse ++
            X₅.stk .IU)) .IV)) .TR).reverse ++ (update (update (update (update X₅.stk .TU []) .IU
              ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .TV []) .IV (((update (update X₅.stk .TU [])
                .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .TV).reverse ++ (update (update X₅.stk
                  .TU []) .IU ((X₅.stk .TU).reverse ++ X₅.stk .IU)) .IV)) .IR) = X₄.stk := by
    funext k
    cases k <;> simp [X₅, Regs.done, Regs.stk, X₄, X₃, X₂, X₁, X₀, oregs]
  rw [e₆] at w₃
  have c₁ := clr_rch (M := prog) (self := .c1) (next := .c2) rfl X₄.stk
  have c₂ := clr_rch (M := prog) (self := .c2) (next := .c3) rfl (update X₄.stk .HU [])
  have c₃ := clr_rch (M := prog) (self := .c3) (next := .c4) rfl
    (update (update X₄.stk .HU []) .HV [])
  have c₄ := clr_rch (M := prog) (self := .c4) (next := .o0) rfl
    (update (update (update X₄.stk .HU []) .HV []) .HR [])
  have e₇ : update (update (update (update X₄.stk .HU []) .HV []) .HR []) .HRH [] =
      (oregs SC TC us vs rs rhs ius ivs irs).stk := by
    funext k; cases k <;> rfl
  rw [e₇] at c₄
  have chain := (Seg.of_rch (((((((p₁.trans p₂).trans p₃).trans p₄).trans t₁).trans t₂).trans
    t₃).trans t₄)).trans fun _ => q₁.trans fun _ => q₂.trans fun _ => q₃.trans fun _ =>
      (Seg.of_rch (q₄.trans q₅)).trans fun _ => il.trans fun _ =>
        Seg.of_rch ((((((w₁.trans w₂).trans w₃).trans c₁).trans c₂).trans c₃).trans c₄)
  refine (chain.of_eq (by simp [Bool.and_assoc])).mono ?_
  have k₁ : (e s).length ≤ SC.length := by simp [SC, length_delimit]; omega
  have k₂ : (e t).length ≤ TC.length := by simp [TC, length_delimit]; omega
  simp only [otot, length_bitEncode_cons] at *
  simp [X₀, X₁, X₂, X₃, X₄, X₅, Regs.stk, Regs.done, oregs,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at *
  omega

/- The outer loop. -/
theorem outer_loop (s t : ℕ) (sr tr : List Bool) (ius ivs irs : List ℕ) :
    ∀ (us vs rs rhs : List ℕ), Seg prog .no (((bitEncode us).length + 1) *
      (40 * otot (delimit (e s) ++ sr) (delimit (e t) ++ tr) us vs rs rhs ius ivs irs + 64)) .o0
      (oregs (delimit (e s) ++ sr) (delimit (e t) ++ tr) us vs rs rhs ius ivs irs).stk
      (outerSem s t ius ivs irs us vs rs rhs) .yes
      (oregs (delimit (e s) ++ sr) (delimit (e t) ++ tr) [] [] [] [] ius ivs irs).stk
  | [], vs, rs, rhs => by
      set X := oregs (delimit (e s) ++ sr) (delimit (e t) ++ tr) [] vs rs rhs ius ivs irs
      have h₁ : Rch prog 1 .o0 X.stk .e1 X.stk :=
        (peekB_rch (M := prog) (self := .o0) rfl X.stk).of_eq rfl rfl
      cases vs with
      | cons v vs =>
        have h₂ : Rch prog 1 .e1 X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .e1) rfl X.stk).of_eq
            (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        have hf : outerSem s t ius ivs irs [] (v :: vs) rs rhs = false := rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (by simp [bitEncode_nil]),
          fun h => absurd h (by rw [hf]; decide)⟩
      | nil =>
        have h₂ : Rch prog 1 .e1 X.stk .e2 X.stk :=
          (peekB_rch (M := prog) (self := .e1) rfl X.stk).of_eq rfl rfl
        cases rs with
        | cons r rs =>
          have h₃ : Rch prog 1 .e2 X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .e2) rfl X.stk).of_eq
              (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          have hf : outerSem s t ius ivs irs [] [] (r :: rs) rhs = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (by simp [bitEncode_nil]),
            fun h => absurd h (by rw [hf]; decide)⟩
        | nil =>
          have h₃ : Rch prog 1 .e2 X.stk .e3 X.stk :=
            (peekB_rch (M := prog) (self := .e2) rfl X.stk).of_eq rfl rfl
          cases rhs with
          | cons rh rhs =>
            have h₄ : Rch prog 1 .e3 X.stk .no X.stk :=
              (peekB_rch (M := prog) (self := .e3) rfl X.stk).of_eq
                (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
            have hf : outerSem s t ius ivs irs [] [] [] (rh :: rhs) = false := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono
              (B' := ((bitEncode ([] : List ℕ)).length + 1) * (40 * otot (delimit (e s) ++ sr)
                (delimit (e t) ++ tr) [] [] [] (rh :: rhs) ius ivs irs + 64))
              (by simp [bitEncode_nil])
            exact ⟨X.stk, by rw [hf]; exact r, fun h => absurd h (by rw [hf]; decide)⟩
          | nil =>
            have h₄ : Rch prog 1 .e3 X.stk .yes X.stk :=
              (peekB_rch (M := prog) (self := .e3) rfl X.stk).of_eq rfl rfl
            have hf : outerSem s t ius ivs irs [] [] [] [] = true := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono
              (B' := ((bitEncode ([] : List ℕ)).length + 1) * (40 * otot (delimit (e s) ++ sr)
                (delimit (e t) ++ tr) [] [] [] [] ius ivs irs + 64))
              (by simp [bitEncode_nil])
            exact ⟨X.stk, by rw [hf]; exact r, fun _ => rfl⟩
  | u :: us, vs, rs, rhs => by
      set X := oregs (delimit (e s) ++ sr) (delimit (e t) ++ tr) (u :: us) vs rs rhs ius ivs irs
      have hU : 1 ≤ (bitEncode (u :: us)).length := by rw [length_bitEncode_cons]; omega
      have h₁ : Rch prog 1 .o0 X.stk .o1 X.stk :=
        (peekB_rch (M := prog) (self := .o0) rfl X.stk).of_eq
          (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
      cases vs with
      | nil =>
        have h₂ : Rch prog 1 .o1 X.stk .no X.stk :=
          (peekB_rch (M := prog) (self := .o1) rfl X.stk).of_eq rfl rfl
        have hf : outerSem s t ius ivs irs (u :: us) [] rs rhs = false := rfl
        exact ⟨X.stk, by rw [hf]; exact (h₁.trans h₂).mono (by nlinarith),
          fun h => absurd h (by rw [hf]; decide)⟩
      | cons v vs =>
        have h₂ : Rch prog 1 .o1 X.stk .o2 X.stk :=
          (peekB_rch (M := prog) (self := .o1) rfl X.stk).of_eq
            (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
        cases rs with
        | nil =>
          have h₃ : Rch prog 1 .o2 X.stk .no X.stk :=
            (peekB_rch (M := prog) (self := .o2) rfl X.stk).of_eq rfl rfl
          have hf : outerSem s t ius ivs irs (u :: us) (v :: vs) [] rhs = false := rfl
          exact ⟨X.stk, by rw [hf]; exact ((h₁.trans h₂).trans h₃).mono (by nlinarith),
            fun h => absurd h (by rw [hf]; decide)⟩
        | cons r rs =>
          have h₃ : Rch prog 1 .o2 X.stk .o3 X.stk :=
            (peekB_rch (M := prog) (self := .o2) rfl X.stk).of_eq
              (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
          cases rhs with
          | nil =>
            have h₄ : Rch prog 1 .o3 X.stk .no X.stk :=
              (peekB_rch (M := prog) (self := .o3) rfl X.stk).of_eq rfl rfl
            have hf : outerSem s t ius ivs irs (u :: us) (v :: vs) (r :: rs) [] = false := rfl
            have r := (((h₁.trans h₂).trans h₃).trans h₄).mono
              (B' := ((bitEncode (u :: us)).length + 1) * (40 * otot (delimit (e s) ++ sr)
                (delimit (e t) ++ tr) (u :: us) (v :: vs) (r :: rs) [] ius ivs irs + 64))
              (by nlinarith)
            exact ⟨X.stk, by rw [hf]; exact r, fun h => absurd h (by rw [hf]; decide)⟩
          | cons rh rhs =>
            have hb := outer_body s t sr tr u v r rh us vs rs rhs ius ivs irs
            have hl := outer_loop s t sr tr ius ivs irs us vs rs rhs
            have ht : otot (delimit (e s) ++ sr) (delimit (e t) ++ tr) us vs rs rhs ius ivs irs ≤
                otot (delimit (e s) ++ sr) (delimit (e t) ++ tr) (u :: us) (v :: vs) (r :: rs)
                  (rh :: rhs) ius ivs irs := by
              simp only [otot, length_bitEncode_cons]; omega
            have hU' : (bitEncode us).length + 1 ≤ (bitEncode (u :: us)).length := by
              rw [length_bitEncode_cons]; omega
            refine (hb.trans fun _ => hl).of_eq rfl |>.mono ?_
            have m₁ := Nat.mul_le_mul_left ((bitEncode us).length + 1) ht
            nlinarith

/- The step bound of the arc phase, in the total length of its columns. -/
def bound (L : ℕ) : ℕ := (L + 1) * (40 * L + 64) + 2

/- **The arc phase.** From the canonical encodings of its columns, the arc phase reaches `yes`
exactly when `phaseSem` holds, and `no` otherwise. -/
theorem run (sC tC us vs rs rhs ius ivs irs : List ℕ) : ∃ S', Rch prog
    (bound (otot (bitEncode sC) (bitEncode tC) us vs rs rhs ius ivs irs)) .st0
    (oregs (bitEncode sC) (bitEncode tC) us vs rs rhs ius ivs irs).stk
    (if phaseSem sC tC us vs rs rhs ius ivs irs then .yes else .no) S' := by
  set X := oregs (bitEncode sC) (bitEncode tC) us vs rs rhs ius ivs irs
  cases sC with
  | nil =>
    exact ⟨X.stk, ((peekB_rch (M := prog) (self := .st0) rfl X.stk).of_eq rfl rfl).mono
      (by unfold bound; nlinarith)⟩
  | cons s sr =>
  cases tC with
  | nil =>
    have h₁ : Rch prog 1 .st0 X.stk .st1 X.stk := (peekB_rch (M := prog) (self := .st0) rfl
      X.stk).of_eq (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _)
      rfl
    exact ⟨X.stk, (h₁.trans ((peekB_rch (M := prog) (self := .st1) rfl X.stk).of_eq rfl
      rfl)).mono (by unfold bound; nlinarith)⟩
  | cons t tr =>
  have h₁ : Rch prog 1 .st0 X.stk .st1 X.stk := (peekB_rch (M := prog) (self := .st0) rfl
    X.stk).of_eq (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  have h₂ : Rch prog 1 .st1 X.stk .o0 X.stk := (peekB_rch (M := prog) (self := .st1) rfl
    X.stk).of_eq (by simp only [X, oregs, Regs.stk, bitEncode_cons]; exact peek_frame _ _ _ _) rfl
  obtain ⟨S', r, -⟩ := outer_loop s t (bitEncode sr) (bitEncode tr) ius ivs irs us vs rs rhs
  refine ⟨S', ((h₁.trans h₂).trans r).of_eq rfl rfl |>.mono ?_⟩
  have hU : (bitEncode us).length ≤ otot (bitEncode (s :: sr)) (bitEncode (t :: tr)) us vs rs rhs
      ius ivs irs := by simp only [otot]; omega
  unfold bound
  change 1 + 1 + ((bitEncode us).length + 1) * (40 * otot (bitEncode (s :: sr))
    (bitEncode (t :: tr)) us vs rs rhs ius ivs irs + 64) ≤ _
  nlinarith

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Arcs
