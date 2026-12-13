/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingDefs
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.FinCases

/-!
# `F2;R1|p_ij=p;t_j|C_max` belongs to NP

The instance `(p, (tⱼ), K)` is decided through FLOW-SHOP SCHEDULING on `toFlowShop`, so
membership follows from `FlowShopScheduling.flowShopScheduling_mem_NP` along a polynomial-time
map on bit strings (`mem_NP_of_polyManyOneRed`).

The map copies the raw payloads of the input. It writes the number of processors `3`, the jobs
`[p, tⱼ, p]` and the bound `K`, raised to `1` when `K = 0` and every task has length `0`: FLOW-SHOP
SCHEDULING requires a positive deadline, and with the bound `0` a schedule exists exactly when
every task has length `0`. On a bit string that is not an instance, the jobs field ends with an
unterminated frame, which the FLOW-SHOP SCHEDULING decoder rejects.

The jobs field repeats the payload of `p` twice for each job, so its length is not linear in the
input's. A five-stack machine (`Interleave`) stores the framed payload of `p` once and copies it
around each transport time; the other fields are finite-state scans (`StreamScan`).

Hurink and Knust (2001), Section 2 (p. 201), note that `F2;R1|tⱼ|C_max` is the three-machine flow
shop in which the second machine is the robot; membership in NP is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity
  Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

namespace Interleave

/-- Read the first frame, pushing its payload bits onto `qs`. -/
def readQ : List Bool → List Bool → List Bool × List Bool
  | [], qs => (qs, [])
  | false :: r, qs => (qs, r)
  | [true], qs => (false :: qs, [])
  | true :: b :: r, qs => readQ r (b :: qs)

/-- The output on the rest of the input: each frame `c` becomes `Q ++ c ++ Q ++ [false]`. The
flag is true at the start of a frame. -/
def loop (Q : List Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | s, [true] => (if s then Q else []) ++ [false]
  | s, true :: b :: r => (if s then Q else []) ++ b :: loop Q false r
  | s, false :: r => (if s then Q else []) ++ Q ++ false :: loop Q true r

/-- The interleaving map: the first frame's payload `Q` around each later frame. -/
def core (z : List Bool) : List Bool := loop (readQ z []).1.reverse true (readQ z []).2

inductive Lab | rq | rq2 | item | cq1 | cq2 | body | body2 | cq3 | cq4 | endItem | fin | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.rq, .rq2, .item, .cq1, .cq2, .body, .body2, .cq3, .cq4, .endItem, .fin, .done]
  (by intro l; cases l <;> simp)

/-- Stacks: `0` input, `1` reversed output, `2` output, `3` the payload `Q` reversed, `4`
scratch. -/
def prog : Lab → TM2.Stmt (fun _ : Fin 5 => Bool) Lab Bool
  | .rq => .pop 0 (fun _ o => o.getD false)
      (.branch id (.goto fun _ => .rq2) (.goto fun _ => .item))
  | .rq2 => .pop 0 (fun _ o => o.getD false) (.push 3 id (.goto fun _ => .rq))
  | .item => .peek 0 (fun _ o => o.isSome)
      (.branch id (.goto fun _ => .cq1) (.goto fun _ => .fin))
  | .cq1 => moveB 3 4 some id .cq1 .cq2
  | .cq2 => splitB 4 3 1 some id id .cq2 .body
  | .body => .peek 0 (fun _ o => o.isSome)
      (.branch id
        (.pop 0 (fun _ o => o.getD false)
          (.branch id (.goto fun _ => .body2) (.goto fun _ => .cq3)))
        (.goto fun _ => .fin))
  | .body2 => .pop 0 (fun _ o => o.getD false) (.push 1 id (.goto fun _ => .body))
  | .cq3 => moveB 3 4 some id .cq3 .cq4
  | .cq4 => splitB 4 3 1 some id id .cq4 .endItem
  | .endItem => .push 1 (fun _ => false) (.goto fun _ => .item)
  | .fin => moveB 1 2 some id .fin .done
  | .done => .halt

/-- Stack contents: input, reversed output, output, reversed `Q`, scratch. -/
def st (i a o q s : List Bool) : Fin 5 → List Bool
  | 0 => i
  | 1 => a
  | 2 => o
  | 3 => q
  | _ => s

theorem up0 (i a o q s l : List Bool) : update (st i a o q s) 0 l = st l a o q s := by
  funext k; fin_cases k <;> rfl
theorem up1 (i a o q s l : List Bool) : update (st i a o q s) 1 l = st i l o q s := by
  funext k; fin_cases k <;> rfl
theorem up3 (i a o q s l : List Bool) : update (st i a o q s) 3 l = st i a o l s := by
  funext k; fin_cases k <;> rfl

theorem readQ_run (z qs a o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (z.length + 2) ⟨some .rq, v, st z a o qs []⟩
      ⟨some .item, v', st (readQ z qs).2 a o (readQ z qs).1 []⟩ := by
  induction z, qs using readQ.induct generalizing v with
  | case1 qs =>
    exact ⟨false, (Run.single (by simp [prog, TM2.stepAux, st, up0, readQ])).le (by simp)⟩
  | case2 r qs =>
    exact ⟨false, (Run.single (by simp [prog, TM2.stepAux, st, up0, readQ])).le (by simp)⟩
  | case3 qs =>
    refine ⟨false, ⟨3, by simp, ?_⟩⟩
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0]; rfl) ?_
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0, up3]; rfl) ?_
    exact Run.single (by simp [prog, TM2.stepAux, st, up0, readQ])
  | case4 b r qs ih =>
    obtain ⟨v', n, hn, h⟩ := ih b
    refine ⟨v', n + 2, by simp; omega, ?_⟩
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0]; rfl) ?_
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0, up3]; rfl) ?_
    simpa [readQ] using h

theorem loop_true (Q : List Bool) : ∀ {r : List Bool}, r ≠ [] →
    loop Q true r = Q ++ loop Q false r
  | [true], _ => by simp [loop]
  | true :: b :: r, _ => by simp [loop]
  | false :: r, _ => by simp [loop]

theorem copy_run {first second next : Lab}
    (h₁ : prog first = moveB 3 4 some id first second)
    (h₂ : prog second = splitB 4 3 1 some id id second next)
    (Q r acc o : List Bool) (v : Bool) :
    Run prog (2 * Q.length + 2) ⟨some first, v, st r acc o Q.reverse []⟩
      ⟨some next, false, st r (Q.reverse ++ acc) o Q.reverse []⟩ := by
  obtain ⟨S', h, h3, h4, h1, hk⟩ := copyB_run (M := prog) (a := (3 : Fin 5)) (b := 1)
    (t := 4) (da := some) (dt := some) (ga := id) (gb := id) (gt := id) h₁ h₂
    (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) Q.reverse [] v
    (st r acc o Q.reverse []) (by simp [st]) rfl rfl
  have hS : S' = st r (Q.reverse ++ acc) o Q.reverse [] := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide) (by decide)
    · simpa [st] using h1
    · exact hk 2 (by decide) (by decide) (by decide)
    · simpa [st] using h3
    · simpa [st] using h4
  simpa [List.length_reverse, hS] using h

/-- From the frame-body label, the machine reaches `fin` with the frame bodies' output. -/
def BodyP (Q r : List Bool) : Prop := ∀ acc o v, ∃ v',
  RunLe prog ((r.length + 1) * (4 * Q.length + 12)) ⟨some .body, v, st r acc o Q.reverse []⟩
    ⟨some .fin, v', st [] ((loop Q false r).reverse ++ acc) o Q.reverse []⟩

/-- From the frame-start label, the machine reaches `fin` with the frames' output. -/
def ItemP (Q r : List Bool) : Prop := ∀ acc o v, ∃ v',
  RunLe prog ((r.length + 1) * (4 * Q.length + 12) + (2 * Q.length + 3))
    ⟨some .item, v, st r acc o Q.reverse []⟩
    ⟨some .fin, v', st [] ((loop Q true r).reverse ++ acc) o Q.reverse []⟩

theorem item_nil (Q : List Bool) : ItemP Q [] := fun acc o v =>
  ⟨false, (Run.single (by simp [prog, TM2.stepAux, st, loop])).le (by nlinarith)⟩

theorem item_of_body (Q r : List Bool) (hr : r ≠ []) (hb : BodyP Q r) : ItemP Q r := by
  intro acc o v
  obtain ⟨v', m, hm, h⟩ := hb (Q.reverse ++ acc) o false
  refine ⟨v', 1 + (2 * Q.length + 2) + m, by nlinarith, ?_⟩
  obtain ⟨c, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  have h₁ : Run prog 1 ⟨some .item, v, st (c :: r') acc o Q.reverse []⟩
      ⟨some .cq1, true, st (c :: r') acc o Q.reverse []⟩ :=
    Run.single (by simp [prog, TM2.stepAux, st])
  have h₂ := copy_run (first := .cq1) (second := .cq2) (next := .body) rfl rfl Q (c :: r') acc o
    true
  refine (h₁.trans h₂).trans ?_
  simpa [loop_true Q hr] using h

theorem body_run (Q : List Bool) : ∀ r, BodyP Q r
  | [] => fun acc o v =>
    ⟨false, (Run.single (by simp [prog, TM2.stepAux, st, loop])).le (by nlinarith)⟩
  | [true] => fun acc o v => by
    refine ⟨false, ⟨3, by nlinarith, ?_⟩⟩
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0]; rfl) ?_
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0, up1]; rfl) ?_
    exact Run.single (by simp [prog, TM2.stepAux, st, loop])
  | true :: b :: r' => fun acc o v => by
    obtain ⟨v', m, hm, h⟩ := body_run Q r' (b :: acc) o b
    refine ⟨v', m + 2, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0]; rfl) ?_
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0, up1]; rfl) ?_
    simpa [loop] using h
  | false :: r' => fun acc o v => by
    have hi : ItemP Q r' := match r' with
      | [] => item_nil Q
      | c :: r'' => item_of_body Q (c :: r'') (by simp) (body_run Q (c :: r''))
    obtain ⟨v', m, hm, h⟩ := hi (false :: (Q.reverse ++ acc)) o false
    refine ⟨v', 1 + (2 * Q.length + 2) + 1 + m, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    have h₁ : Run prog 1 ⟨some .body, v, st (false :: r') acc o Q.reverse []⟩
        ⟨some .cq3, false, st r' acc o Q.reverse []⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, up0])
    have h₂ := copy_run (first := .cq3) (second := .cq4) (next := .endItem) rfl rfl Q r' acc o
      false
    have h₃ : Run prog 1 ⟨some .endItem, false, st r' (Q.reverse ++ acc) o Q.reverse []⟩
        ⟨some .item, false, st r' (false :: (Q.reverse ++ acc)) o Q.reverse []⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, up1])
    refine ((h₁.trans h₂).trans h₃).trans ?_
    simpa [loop] using h

theorem item_run (Q r : List Bool) : ItemP Q r := by
  rcases r with _ | ⟨c, r⟩
  · exact item_nil Q
  · exact item_of_body Q _ (by simp) (body_run Q _)

theorem readQ_length : ∀ (z qs : List Bool),
    (readQ z qs).1.length ≤ qs.length + z.length ∧ (readQ z qs).2.length ≤ z.length
  | [], qs => by simp [readQ]
  | false :: r, qs => by simp [readQ]
  | [true], qs => by simp [readQ]
  | true :: b :: r, qs => by
    have := readQ_length r (b :: qs)
    simp only [readQ, List.length_cons] at this ⊢
    omega

theorem loop_length (Q : List Bool) : ∀ (s : Bool) (r : List Bool),
    (loop Q s r).length ≤ r.length * (2 * Q.length + 2)
  | _, [] => by simp [loop]
  | true, [true] => by simp [loop]; nlinarith
  | false, [true] => by simp [loop]
  | s, true :: b :: r => by
    have := loop_length Q false r
    cases s <;> simp [loop] <;> nlinarith
  | s, false :: r => by
    have := loop_length Q true r
    cases s <;> simp [loop] <;> nlinarith

/-- The interleaving machine as a component of the reduction host. -/
abbrev comp : Host.Comp where
  K := Fin 5
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [0, 1, 2, 3, 4]
  ks_nodup := by decide
  mem_ks := by decide

theorem isPolyTime_core : IsPolyTime core := by
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 2) (gX := id) (start := .rq)
    (done := .done) (Equiv.refl Bool) core (Polynomial.C 100 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hi : update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id) = st x [] [] [] [] := by
    funext k
    fin_cases k <;> simp [st]
  obtain ⟨v₁, h₁⟩ := readQ_run x [] [] [] false
  obtain ⟨v₂, h₂⟩ := item_run (readQ x []).1.reverse (readQ x []).2 [] [] v₁
  rw [List.reverse_reverse] at h₂
  obtain ⟨v₃, S, h₃, _, ho, _⟩ := moveB_run (M := prog) (self := Lab.fin) (next := .done)
    (a := (1 : Fin 5)) (b := 2) (d := some) (g := id) rfl (by decide)
    (core x).reverse (core x).reverse [] v₂
    (st [] ((core x).reverse ++ []) [] (readQ x []).1 []) (by simp [st]) rfl rfl
  refine ⟨v₃, S, ?_, ?_⟩
  · change RunLe prog _ ⟨_, _, update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id)⟩ _
    rw [hi]
    refine ((h₁.trans h₂).trans (h₃.le le_rfl)).mono ?_
    have l1 := (readQ_length x []).1
    have l2 := (readQ_length x []).2
    have l3 := loop_length (readQ x []).1.reverse true (readQ x []).2
    simp only [List.length_nil, List.length_reverse, zero_add, core] at l1 l2 l3 ⊢
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  · simpa [st] using ho

theorem readQ_delimit (Q r qs : List Bool) : readQ (delimit Q ++ r) qs = (Q.reverse ++ qs, r) := by
  induction Q generalizing qs with
  | nil => rfl
  | cons q Q ih => simp [delimit, readQ, ih]

theorem loop_body_frame (Q c rest : List Bool) :
    loop Q false (delimit c ++ rest) = c ++ Q ++ false :: loop Q true rest := by
  induction c with
  | nil => simp [delimit, loop]
  | cons b c ih => simp [delimit, loop, ih]

theorem loop_frame (Q c rest : List Bool) :
    loop Q true (delimit c ++ rest) = Q ++ c ++ Q ++ false :: loop Q true rest := by
  rw [loop_true Q (by cases c <;> simp [delimit]), loop_body_frame]
  simp

theorem core_frames (Q : List Bool) (cs : List (List Bool)) :
    core (delimit Q ++ (cs.map delimit).flatten) =
      (cs.map fun c => Q ++ c ++ Q ++ [false]).flatten := by
  have h : ∀ cs : List (List Bool), loop Q true (cs.map delimit).flatten =
      (cs.map fun c => Q ++ c ++ Q ++ [false]).flatten := by
    intro cs
    induction cs with
    | nil => simp [loop]
    | cons c cs ih => simp [loop_frame, ih]
  simp [core, readQ_delimit, h]

end Interleave


open StreamScan MetaMathlibExt.ComplexityTheory

/-- Frame each bit with a marker. -/
def dbl (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

theorem delimit_eq_dbl (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, dbl, ih]

theorem dbl_append (a b : List Bool) : dbl (a ++ b) = dbl a ++ dbl b := List.flatMap_append

/-- `dbl (delimit l)`, computed by a one-state scan. -/
def qOf : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [true, true, true, b])) (fun _ => [true, false]) ()

theorem qOf_eq (l : List Bool) : qOf l = dbl (delimit l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change [true, true, true, b] ++ qOf l = _
    rw [ih]
    simp [delimit, dbl]

/-- Each frame `delimit B` of the input becomes the frame `delimit (dbl (delimit B))`. -/
def itemsOf : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, true, true, true, true, b])
    (fun _ => [true, true, true, false, false])

theorem itemsOf_frames (bs : List (List Bool)) :
    itemsOf (bs.map delimit).flatten = ((bs.map fun B => dbl (delimit B)).map delimit).flatten := by
  induction bs with
  | nil => simp [itemsOf]
  | cons B bs ih =>
    rw [List.map_cons, List.flatten_cons, itemsOf, blocks_frame, ← itemsOf, ih]
    simp only [List.map_cons, List.flatten_cons, List.nil_append]
    have h : ∀ l : List Bool, dbl (dbl (dbl l)) =
        l.flatMap fun b => [true, true, true, true, true, true, true, b] := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => simp [dbl] at ih ⊢; simp [ih]
    rw [delimit_eq_dbl (dbl (delimit B)), delimit_eq_dbl B, dbl_append, dbl_append, h]
    simp [dbl]

/-- The payload of the first frame: the processing time `p`. -/
def pField (x : List Bool) : List Bool := field true false x
/-- The bits after the first frame. -/
def restOf (x : List Bool) : List Bool := field false true x
/-- The payload of the second frame: the transport times. -/
def tsField (x : List Bool) : List Bool := field true false (restOf x)
/-- The bits after the second frame: the bound `K`. -/
def kField (x : List Bool) : List Bool := field false true (restOf x)

theorem polyP : IsPolyTime pField := polyField true false
theorem polyTs : IsPolyTime tsField := (polyField false true).comp (polyField true false)
theorem polyK : IsPolyTime kField := (polyField false true).comp (polyField false true)

/-- The input of the interleaving machine: `dbl (delimit p)` framed, then the transformed
frames of the transport times. -/
def pre (x : List Bool) : List Bool := delimit (qOf (pField x)) ++ itemsOf (tsField x)

/-- The raw jobs field of the flow-shop instance. -/
def jobsRaw (x : List Bool) : List Bool := Interleave.core (pre x)

theorem polyJobs : IsPolyTime jobsRaw :=
  (polyAppend (polyP.comp ((polyScan _ _ _).comp polyDelimit))
    (polyTs.comp (polyBlocks _ _ _))).comp Interleave.isPolyTime_core

/-- The bound-free robot decoder succeeds. -/
def valid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (restOf x)).isSome && (undelimitBlocks (tsField x)).isSome

theorem polyValid : IsPolyTime valid :=
  IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·) polyUndelimitIsSome ((polyField false true).comp
      polyUndelimitIsSome))
    (polyTs.comp polyUndelimitBlocksIsSome)

theorem polyBoolList (g : Bool → List Bool) : IsPolyTime g := by
  have h : (scan (fun (_ : Unit) b => ((), g b)) (fun _ => []) ()) ∘ (fun b : Bool => [b]) = g := by
    funext b
    simp [scan]
  exact h ▸ isPolyTime_singleton.comp (polyScan _ _ _)

theorem polyConst (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

/-- Whether a bit string is nonempty. -/
def nonEmpty (l : List Bool) : Bool := !l.isEmpty

theorem polyNonEmpty : IsPolyTime nonEmpty := by
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  have h : (fun l : List Bool => l.headD false) ∘
      scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) () = nonEmpty := by
    funext l
    cases l <;> simp [scan, nonEmpty]
  exact h ▸ (polyScan _ _ _).comp head

/-- Whether a bit string has a set bit. -/
def hasTrue (l : List Bool) : Bool := l.contains true

theorem polyHasTrue : IsPolyTime hasTrue := by
  have head : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  have h : (fun l : List Bool => l.headD false) ∘
      scan (fun (_ : Unit) b => ((), if b then [true] else [])) (fun _ => []) () = hasTrue := by
    funext l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all [scan, hasTrue]
  exact h ▸ (polyScan _ _ _).comp head

/-- The bound is `0` and every task has length `0`. -/
def zeroFix (x : List Bool) : Bool :=
  (!nonEmpty (kField x) && !hasTrue (tsField x)) && (!nonEmpty (tsField x) || !nonEmpty (pField x))

theorem polyZeroFix : IsPolyTime zeroFix :=
  IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (fun a b => !a && !b) (polyK.comp polyNonEmpty)
      (polyTs.comp polyHasTrue))
    (IsPolyTime.combine (fun a b => !a || !b) (polyTs.comp polyNonEmpty)
      (polyP.comp polyNonEmpty))

/-- The map: processors `3`, the jobs `[p, tⱼ, p]` (a rejecting suffix on a malformed input),
and the bound, raised to `1` when it is `0` and every task has length `0`. -/
def reduce (x : List Bool) : List Bool :=
  delimit (Computability.encodeNat 3) ++
    (delimit (jobsRaw x ++ (if valid x then [] else [true])) ++
      (kField x ++ (if zeroFix x then [true] else [])))

theorem polyReduce : IsPolyTime reduce := by
  have h₁ : IsPolyTime fun x => delimit (jobsRaw x ++ (if valid x then [] else [true])) :=
    (polyAppend polyJobs (polyValid.comp (polyBoolList fun b => if b then [] else [true]))).comp
      polyDelimit
  have h₂ : IsPolyTime fun x => if zeroFix x then [true] else [] :=
    polyZeroFix.comp (polyBoolList fun b => if b then [true] else [])
  exact polyAppend (polyConst _) (polyAppend h₁ (polyAppend polyK h₂))


/-! ### Correctness on well-framed inputs -/

theorem decode_nat (e : List Bool) :
    bitDecode (α := ℕ) e = some (Computability.decodeNat e) := rfl

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) (h : ∀ a, f a = some (g a)) :
    ∀ l : List α, l.mapM f = some (l.map g)
  | [] => rfl
  | a :: l => by simp [h, mapM_some f g h l]

theorem decode_list {β : Type} [BitstringEncoding β] (cs : List (List Bool)) :
    bitDecode (α := List β) (cs.map delimit).flatten = cs.mapM bitDecode := by
  change (undelimitBlocks _).bind (·.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit]
  rfl

theorem decode_listNat (Bs : List (List Bool)) :
    bitDecode (α := List ℕ) (Bs.map delimit).flatten = some (Bs.map Computability.decodeNat) := by
  rw [decode_list]
  exact mapM_some _ _ decode_nat Bs

theorem decode_pair {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ] (x : List Bool) :
    bitDecode (α := β × γ) x =
      match undelimit x with
      | none => none
      | some (block, rest) =>
        match bitDecode block, bitDecode rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

theorem decode_pair_delimit {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    (a r : List Bool) :
    bitDecode (α := β × γ) (delimit a ++ r) =
      (bitDecode (α := β) a).bind fun u => (bitDecode (α := γ) r).map fun w => (u, w) := by
  rw [decode_pair, undelimit_delimit]
  dsimp only
  cases bitDecode (α := β) a <;> cases bitDecode (α := γ) r <;> simp

theorem robot_decode (B1 B3 : List Bool) (Bs : List (List Bool)) :
    bitDecode (α := RobotFlowShopEqualProcessingInstance)
      (delimit B1 ++ (delimit (Bs.map delimit).flatten ++ B3)) =
      some (Computability.decodeNat B1, Bs.map Computability.decodeNat,
        Computability.decodeNat B3) := by
  rw [decode_pair_delimit, decode_pair_delimit, decode_nat, decode_listNat, decode_nat]
  rfl

theorem flow_decode (B1 T : List Bool) (Bs : List (List Bool)) :
    bitDecode (α := FlowShopScheduling.FlowShopSchedulingInstance)
      (delimit (Computability.encodeNat 3) ++
        (delimit ((Bs.map fun B => delimit B1 ++ delimit B ++ delimit B1).map delimit).flatten ++
          T)) =
      some (3, Bs.map (fun B => [Computability.decodeNat B1, Computability.decodeNat B,
        Computability.decodeNat B1]), Computability.decodeNat T) := by
  have hjob (B : List Bool) : bitDecode (α := List ℕ) (delimit B1 ++ delimit B ++ delimit B1) =
      some [Computability.decodeNat B1, Computability.decodeNat B, Computability.decodeNat B1] := by
    have h := decode_listNat [B1, B, B1]
    simpa [List.append_assoc] using h
  have hjobs : bitDecode (α := List (List ℕ))
      ((Bs.map fun B => delimit B1 ++ delimit B ++ delimit B1).map delimit).flatten =
      some (Bs.map (fun B => [Computability.decodeNat B1, Computability.decodeNat B,
        Computability.decodeNat B1])) := by
    rw [decode_list, List.mapM_map]
    exact mapM_some _ _ hjob Bs
  rw [decode_pair_delimit, decode_pair_delimit, decode_nat, hjobs, decode_nat,
    Computability.decode_encodeNat]
  rfl


theorem decodeNat_eq_zero_iff (E : List Bool) : Computability.decodeNat E = 0 ↔ E = [] := by
  constructor
  · intro h
    by_contra hne
    have hdecode : Computability.decodeNum E = ↑(Computability.decodePosNum E) := by
      unfold Computability.decodeNum
      simp [hne]
    have hne0 : (Computability.decodeNum E : ℕ) ≠ 0 := by
      rw [hdecode]
      have hq := PosNum.to_nat_pos (Computability.decodePosNum E)
      have hcoe : (((Computability.decodePosNum E : PosNum) : Num) : ℕ) =
          ((Computability.decodePosNum E : PosNum) : ℕ) := by simp
      rw [hcoe]
      exact ne_of_gt hq
    simp only [Computability.decodeNat] at h
    exact hne0 h
  · rintro rfl
    rfl

theorem undelimitBlocks_append_true (y : List Bool) : undelimitBlocks (y ++ [true]) = none := by
  cases h : undelimitBlocks (y ++ [true]) with
  | none => rfl
  | some bs =>
    exfalso
    have he : y ++ [true] = (bs.map delimit).flatten := blocks_decode_sound h
    have hlast : ∀ bs : List (List Bool), (bs.map delimit).flatten.getLast? ≠ some true := by
      intro bs
      induction bs with
      | nil => simp
      | cons b bs ih =>
        rw [List.map_cons, List.flatten_cons, List.getLast?_append, delimit_eq_dbl,
          List.getLast?_append]
        cases hb : (bs.map delimit).flatten.getLast? <;> simp_all
    exact hlast bs (by rw [← he]; simp)

/-- The well-framed inputs: `delimit B₁ ++ delimit (frames Bs) ++ B₃`. -/
def framed (B1 B3 : List Bool) (Bs : List (List Bool)) : List Bool :=
  delimit B1 ++ (delimit (Bs.map delimit).flatten ++ B3)

theorem fields_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    pField (framed B1 B3 Bs) = B1 ∧
      restOf (framed B1 B3 Bs) = delimit (Bs.map delimit).flatten ++ B3 ∧
      tsField (framed B1 B3 Bs) = (Bs.map delimit).flatten ∧ kField (framed B1 B3 Bs) = B3 := by
  simp [framed, pField, restOf, tsField, kField, field_delimit]

theorem jobsRaw_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    jobsRaw (framed B1 B3 Bs) =
      ((Bs.map fun B => delimit B1 ++ delimit B ++ delimit B1).map delimit).flatten := by
  obtain ⟨h1, -, h3, -⟩ := fields_framed B1 B3 Bs
  rw [jobsRaw, pre, h1, h3, qOf_eq, itemsOf_frames, Interleave.core_frames]
  have he (B : List Bool) : delimit (delimit B1 ++ delimit B ++ delimit B1) =
      dbl (delimit B1) ++ dbl (delimit B) ++ dbl (delimit B1) ++ [false] := by
    rw [delimit_eq_dbl, dbl_append, dbl_append]
  simp only [List.map_map, Function.comp_def, he]

theorem valid_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    valid (framed B1 B3 Bs) = true := by
  obtain ⟨-, h2, h3, -⟩ := fields_framed B1 B3 Bs
  rw [valid, h2, h3]
  simp [framed, undelimitBlocks_flatten_delimit]

theorem nonEmpty_frames (Bs : List (List Bool)) :
    nonEmpty (Bs.map delimit).flatten = false ↔ Bs = [] := by
  cases Bs with
  | nil => simp [nonEmpty]
  | cons B Bs => cases B <;> simp [nonEmpty, delimit]

theorem hasTrue_frames (Bs : List (List Bool)) :
    hasTrue (Bs.map delimit).flatten = false ↔ ∀ B ∈ Bs, B = [] := by
  induction Bs with
  | nil => simp [hasTrue]
  | cons B Bs ih =>
    simp only [hasTrue, List.map_cons, List.flatten_cons, List.contains_append,
      Bool.or_eq_false_iff, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]
    cases B <;> simp [delimit]

theorem zeroFix_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    zeroFix (framed B1 B3 Bs) = true ↔ B3 = [] ∧ ∀ B ∈ Bs, B1 = [] ∧ B = [] := by
  obtain ⟨h1, -, h3, h4⟩ := fields_framed B1 B3 Bs
  have hne := nonEmpty_frames Bs
  have ht := hasTrue_frames Bs
  simp only [zeroFix, h1, h3, h4, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true]
  rw [hne, ht]
  simp only [nonEmpty, Bool.not_eq_false', List.isEmpty_iff]
  constructor
  · rintro ⟨⟨hk, hb⟩, hc⟩
    refine ⟨hk, fun B hB => ⟨?_, hb B hB⟩⟩
    rcases hc with hc | hc
    · simp [hc] at hB
    · exact hc
  · rintro ⟨hk, h⟩
    refine ⟨⟨hk, fun B hB => (h B hB).2⟩, ?_⟩
    cases Bs with
    | nil => exact Or.inl rfl
    | cons B Bs => exact Or.inr (h B (by simp)).1

/-! ### The flow-shop instance -/

theorem len_eq_zero {m D : ℕ} {jobs : List (List ℕ)} (h : ∀ job ∈ jobs, ∀ l ∈ job, l = 0)
    (p : Fin m) (j : Fin jobs.length) : FlowShopScheduling.len (m, jobs, D) p j = 0 := by
  unfold FlowShopScheduling.len
  simp only [List.getD_eq_getElem _ _ j.isLt]
  rw [List.getD_eq_getElem?_getD]
  cases hq : (jobs[j.1])[p.1]? with
  | none => rfl
  | some l => exact h _ (List.getElem_mem j.isLt) l (List.mem_of_getElem? hq)

theorem feasible_of_zero {m D : ℕ} {jobs : List (List ℕ)} (h : ∀ job ∈ jobs, ∀ l ∈ job, l = 0) :
    FlowShopScheduling.FlowShopSchedulingFeasible (m, jobs, D) := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro p j
    simp [len_eq_zero h]
  · intro p j k _
    simp [len_eq_zero h]
  · intro p hp j
    simp [len_eq_zero h]

theorem zero_of_feasible {p : ℕ} {ts : List ℕ}
    (h : FlowShopScheduling.FlowShopSchedulingFeasible (3, ts.map (fun t => [p, t, p]), 0)) :
    ∀ t ∈ ts, p = 0 ∧ t = 0 := by
  obtain ⟨σ, hend, -, -⟩ := h
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hj' : j < (ts.map (fun t => [p, t, p])).length := by simpa using hj
  have h0 := hend 0 ⟨j, hj'⟩
  have h1 := hend 1 ⟨j, hj'⟩
  simp [FlowShopScheduling.len, List.getElem?_eq_getElem hj] at h0 h1
  omega

theorem wellFormed_iff (p D : ℕ) (ts : List ℕ) :
    FlowShopScheduling.WellFormed (3, ts.map (fun t => [p, t, p]), D) ↔ 0 < D := by
  simp [FlowShopScheduling.WellFormed]


/-! ### Correctness on all bit strings -/

theorem framed_of_valid (x : List Bool) (hv : valid x = true) :
    ∃ B1 B3 Bs, x = framed B1 B3 Bs := by
  simp only [valid, Bool.and_eq_true, Option.isSome_iff_exists] at hv
  obtain ⟨⟨⟨⟨B1, R1⟩, h1⟩, ⟨⟨B2, B3⟩, h2⟩⟩, ⟨Bs, h3⟩⟩ := hv
  have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h1
  have hr : restOf x = R1 := by rw [hx]; simp [restOf, field_delimit]
  rw [hr] at h2
  have hR := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h2
  have ht : tsField x = B2 := by rw [tsField, hr, hR]; simp [field_delimit]
  rw [ht] at h3
  have hB : B2 = (Bs.map delimit).flatten := blocks_decode_sound h3
  exact ⟨B1, B3, Bs, by rw [hx, hR, hB]; rfl⟩

theorem robot_none_of_invalid (x : List Bool) (hv : valid x = false) :
    bitDecode (α := RobotFlowShopEqualProcessingInstance) x = none := by
  cases h1 : undelimit x with
  | none => rw [decode_pair, h1]
  | some pr =>
    obtain ⟨B1, R1⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h1
    have hr : restOf x = R1 := by rw [hx]; simp [restOf, field_delimit]
    rw [hx, decode_pair_delimit]
    cases h2 : undelimit R1 with
    | none =>
      have : bitDecode (α := List ℕ × ℕ) R1 = none := by rw [decode_pair, h2]
      simp [this]
    | some pr2 =>
      obtain ⟨B2, B3⟩ := pr2
      have hR := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h2
      have ht : tsField x = B2 := by rw [tsField, hr, hR]; simp [field_delimit]
      have h3 : undelimitBlocks B2 = none := by
        cases h3 : undelimitBlocks B2 with
        | none => rfl
        | some Bs =>
          exfalso
          rw [valid, h1, hr, h2, ht, h3] at hv
          simp at hv
      have hB : bitDecode (α := List ℕ) B2 = none := by
        change (undelimitBlocks B2).bind _ = none
        rw [h3]
        rfl
      rw [hR, decode_pair_delimit, hB]
      simp

theorem reduce_correct (x : List Bool) :
    robotFlowShopEqualProcessingDec x = FlowShopScheduling.flowShopSchedulingDec (reduce x) := by
  classical
  cases hv : valid x with
  | false =>
    have hr := robot_none_of_invalid x hv
    have hj : bitDecode (α := List (List ℕ)) (jobsRaw x ++ [true]) = none := by
      change (undelimitBlocks _).bind _ = none
      rw [undelimitBlocks_append_true]
      rfl
    have hf : bitDecode (α := FlowShopScheduling.FlowShopSchedulingInstance) (reduce x) = none := by
      rw [reduce, decode_pair_delimit, decode_pair_delimit]
      simp only [hv, Bool.false_eq_true, ↓reduceIte, hj]
      simp
    simp [robotFlowShopEqualProcessingDec, FlowShopScheduling.flowShopSchedulingDec, hr, hf]
  | true =>
    obtain ⟨B1, B3, Bs, rfl⟩ := framed_of_valid x hv
    have hmap : Bs.map (fun B => [Computability.decodeNat B1, Computability.decodeNat B,
        Computability.decodeNat B1]) =
        (Bs.map Computability.decodeNat).map
          (fun t => [Computability.decodeNat B1, t, Computability.decodeNat B1]) := by
      simp [List.map_map, Function.comp_def]
    have hR : robotFlowShopEqualProcessingDec (framed B1 B3 Bs) =
        decide (FlowShopScheduling.FlowShopSchedulingFeasible
          (3, (Bs.map Computability.decodeNat).map
            (fun t => [Computability.decodeNat B1, t, Computability.decodeNat B1]),
            Computability.decodeNat B3)) := by
      simp [robotFlowShopEqualProcessingDec, framed, robot_decode, WellFormed,
        RobotFlowShopEqualProcessingFeasible, toFlowShop]
    have hF (T : List Bool) (hT : reduce (framed B1 B3 Bs) = delimit (Computability.encodeNat 3) ++
        (delimit ((Bs.map fun B => delimit B1 ++ delimit B ++ delimit B1).map delimit).flatten ++
          T)) :
        FlowShopScheduling.flowShopSchedulingDec (reduce (framed B1 B3 Bs)) =
          decide (FlowShopScheduling.WellFormed (3, (Bs.map Computability.decodeNat).map
              (fun t => [Computability.decodeNat B1, t, Computability.decodeNat B1]),
              Computability.decodeNat T) ∧
            FlowShopScheduling.FlowShopSchedulingFeasible (3, (Bs.map Computability.decodeNat).map
              (fun t => [Computability.decodeNat B1, t, Computability.decodeNat B1]),
              Computability.decodeNat T)) := by
      rw [FlowShopScheduling.flowShopSchedulingDec, hT, flow_decode, hmap]
    rw [hR]
    obtain ⟨-, -, -, hk⟩ := fields_framed B1 B3 Bs
    cases hz : zeroFix (framed B1 B3 Bs) with
    | true =>
      obtain ⟨rfl, hzero⟩ := (zeroFix_framed B1 B3 Bs).1 hz
      have hall : ∀ job ∈ (Bs.map Computability.decodeNat).map
          (fun t => [Computability.decodeNat B1, t, Computability.decodeNat B1]),
          ∀ l ∈ job, l = 0 := by
        intro job hjob l hl
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hjob
        obtain ⟨B, hB, rfl⟩ := hjob
        obtain ⟨h1, h2⟩ := hzero B hB
        subst h1
        subst h2
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hl
        exact hl
      rw [hF [true] (by simp [reduce, jobsRaw_framed, hv, hk, hz])]
      simp only [decide_eq_decide]
      constructor
      · intro _
        exact ⟨(wellFormed_iff _ _ _).2 (by decide), feasible_of_zero hall⟩
      · intro _
        exact feasible_of_zero hall
    | false =>
      rw [hF B3 (by simp [reduce, jobsRaw_framed, hv, hk, hz])]
      simp only [decide_eq_decide, wellFormed_iff]
      rcases Nat.eq_zero_or_pos (Computability.decodeNat B3) with h0 | hpos
      · rw [h0]
        simp only [lt_self_iff_false, false_and, iff_false]
        intro hfeas
        have hz' := zero_of_feasible hfeas
        have hB3 : B3 = [] := (decodeNat_eq_zero_iff B3).1 h0
        have : zeroFix (framed B1 B3 Bs) = true := by
          rw [zeroFix_framed]
          refine ⟨hB3, fun B hB => ?_⟩
          obtain ⟨hp, ht⟩ := hz' (Computability.decodeNat B) (List.mem_map_of_mem hB)
          exact ⟨(decodeNat_eq_zero_iff B1).1 hp, (decodeNat_eq_zero_iff B).1 ht⟩
        rw [hz] at this
        exact Bool.false_ne_true this
      · simp [hpos]


/-- **F2;R1|p_ij=p;t_j|C_max belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopEqualProcessing_mem_NP :
    robotFlowShopEqualProcessingDec ∈ Cslib.Complexity.NP :=
  MetaMathlibExt.ComplexityTheory.mem_NP_of_polyManyOneRed
    FlowShopScheduling.flowShopScheduling_mem_NP ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopEqualProcessing
