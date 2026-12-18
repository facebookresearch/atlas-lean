/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopEqualProcessingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Hardness
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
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
input's. A five-stack machine (`Interleave`) stores the framed payload of `p` once and writes a copy
of it at every slot token of the rest of its input, copying the other tokens' bits; a finite-state
scan puts a slot before and after each transport time. The other fields are finite-state scans
(`StreamScan`).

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

-- The output on the rest of the input, read as tokens: `true, b` gives the bit `b`, and `false`
-- gives `Q`.
-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
@[expose, nolint docBlame] public def subst (Q : List Bool) : List Bool → List Bool
  | [] => []
  | [true] => [false]
  | true :: b :: r => b :: subst Q r
  | false :: r => Q ++ subst Q r

-- The substitution map: the first frame's payload `Q` at each slot token of the rest.
-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
@[nolint docBlame] public def core (z : List Bool) : List Bool :=
  subst (readQ z []).1.reverse (readQ z []).2

inductive Lab | rq | rq2 | tok | lit | cq1 | cq2 | fin | done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.rq, .rq2, .tok, .lit, .cq1, .cq2, .fin, .done]
  (by intro l; cases l <;> simp)

/-- Stacks: `0` input, `1` reversed output, `2` output, `3` the payload `Q` reversed, `4`
scratch. -/
def prog : Lab → TM2.Stmt (fun _ : Fin 5 => Bool) Lab Bool
  | .rq => .pop 0 (fun _ o => o.getD false)
      (.branch id (.goto fun _ => .rq2) (.goto fun _ => .tok))
  | .rq2 => .pop 0 (fun _ o => o.getD false) (.push 3 id (.goto fun _ => .rq))
  | .tok => .peek 0 (fun _ o => o.isSome)
      (.branch id
        (.pop 0 (fun _ o => o.getD false)
          (.branch id (.goto fun _ => .lit) (.goto fun _ => .cq1)))
        (.goto fun _ => .fin))
  | .lit => .pop 0 (fun _ o => o.getD false) (.push 1 id (.goto fun _ => .tok))
  | .cq1 => moveB 3 4 some id .cq1 .cq2
  | .cq2 => splitB 4 3 1 some id id .cq2 .tok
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
      ⟨some .tok, v', st (readQ z qs).2 a o (readQ z qs).1 []⟩ := by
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

/-- From the token label, the machine reaches `fin` with the substitution's output. -/
theorem subst_run (Q : List Bool) : ∀ (r acc o : List Bool) (v : Bool), ∃ v',
    RunLe prog ((r.length + 1) * (2 * Q.length + 4)) ⟨some .tok, v, st r acc o Q.reverse []⟩
      ⟨some .fin, v', st [] ((subst Q r).reverse ++ acc) o Q.reverse []⟩
  | [], acc, o, v => ⟨false, (Run.single (by simp [prog, TM2.stepAux, st, subst])).le
      (by nlinarith)⟩
  | [true], acc, o, v => by
    refine ⟨false, ⟨3, by nlinarith, ?_⟩⟩
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0]; rfl) ?_
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0, up1]; rfl) ?_
    exact Run.single (by simp [prog, TM2.stepAux, st, subst])
  | true :: b :: r, acc, o, v => by
    obtain ⟨v', m, hm, h⟩ := subst_run Q r (b :: acc) o b
    refine ⟨v', m + 2, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0]; rfl) ?_
    refine Run.head (by simp [TM2.step, prog, TM2.stepAux, st, up0, up1]; rfl) ?_
    simpa [subst] using h
  | false :: r, acc, o, v => by
    obtain ⟨v', m, hm, h⟩ := subst_run Q r (Q.reverse ++ acc) o false
    refine ⟨v', 1 + (2 * Q.length + 2) + m, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    have h₁ : Run prog 1 ⟨some .tok, v, st (false :: r) acc o Q.reverse []⟩
        ⟨some .cq1, false, st r acc o Q.reverse []⟩ :=
      Run.single (by simp [prog, TM2.stepAux, st, up0])
    have h₂ := copy_run (first := .cq1) (second := .cq2) (next := .tok) rfl rfl Q r acc o false
    refine (h₁.trans h₂).trans ?_
    simpa [subst] using h

theorem readQ_length : ∀ (z qs : List Bool),
    (readQ z qs).1.length ≤ qs.length + z.length ∧ (readQ z qs).2.length ≤ z.length
  | [], qs => by simp [readQ]
  | false :: r, qs => by simp [readQ]
  | [true], qs => by simp [readQ]
  | true :: b :: r, qs => by
    have := readQ_length r (b :: qs)
    simp only [readQ, List.length_cons] at this ⊢
    omega

theorem subst_length (Q : List Bool) : ∀ r : List Bool,
    (subst Q r).length ≤ r.length * (Q.length + 1)
  | [] => by simp [subst]
  | [true] => by simp [subst]
  | true :: b :: r => by
    have := subst_length Q r
    simp [subst]
    nlinarith
  | false :: r => by
    have := subst_length Q r
    simp [subst]
    nlinarith

/-- The substitution machine as a component of the reduction host. -/
abbrev comp : Host.Comp where
  K := Fin 5
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [0, 1, 2, 3, 4]
  ks_nodup := by decide
  mem_ks := by decide

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem isPolyTime_core : IsPolyTime core := by
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 2) (gX := id) (start := .rq)
    (done := .done) (Equiv.refl Bool) core (Polynomial.C 100 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hcore : core x = subst (readQ x []).1.reverse (readQ x []).2 := by simp [core]
  rw [hcore]
  have hi : update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id) = st x [] [] [] [] := by
    funext k
    fin_cases k <;> simp [st]
  obtain ⟨v₁, h₁⟩ := readQ_run x [] [] [] false
  obtain ⟨v₂, h₂⟩ := subst_run (readQ x []).1.reverse (readQ x []).2 [] [] v₁
  rw [List.reverse_reverse] at h₂
  obtain ⟨v₃, S, h₃, _, ho, _⟩ := moveB_run (M := prog) (self := Lab.fin) (next := .done)
    (a := (1 : Fin 5)) (b := 2) (d := some) (g := id) rfl (by decide)
    (subst (readQ x []).1.reverse (readQ x []).2).reverse
    (subst (readQ x []).1.reverse (readQ x []).2).reverse [] v₂
    (st [] ((subst (readQ x []).1.reverse (readQ x []).2).reverse ++ []) [] (readQ x []).1 [])
    (by simp [st]) rfl rfl
  refine ⟨v₃, S, ?_, ?_⟩
  · change RunLe prog _ ⟨_, _, update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id)⟩ _
    rw [hi]
    refine ((h₁.trans h₂).trans (h₃.le le_rfl)).mono ?_
    have l1 := (readQ_length x []).1
    have l2 := (readQ_length x []).2
    have l3 := subst_length (readQ x []).1.reverse (readQ x []).2
    simp only [List.length_nil, List.length_reverse, zero_add] at l1 l2 l3 ⊢
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    nlinarith
  · simpa [st] using ho

theorem readQ_delimit (Q r qs : List Bool) : readQ (delimit Q ++ r) qs = (Q.reverse ++ qs, r) := by
  induction Q generalizing qs with
  | nil => rfl
  | cons q Q ih => simp [delimit, readQ, ih]

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem subst_lit (Q c r : List Bool) :
    subst Q ((c.flatMap fun b => [true, b]) ++ r) = c ++ subst Q r := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [subst, ih]

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem core_eq (Q r : List Bool) : core (delimit Q ++ r) = subst Q r := by
  simp [core, readQ_delimit]

end Interleave

open StreamScan MetaMathlibExt.ComplexityTheory
open FlowShopScheduling (bitDecode_nat_eq bitDecode_pair_eq decodeNat_eq_zero_iff)
open Cslib.Complexity.Karp.VetoManipulation (decode_frameList decode_prod_delimit)

-- `delimit l` with each bit preceded by a marker, computed by a one-state scan.
-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
@[nolint docBlame] public def qOf : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), [true, true, true, b])) (fun _ => [true, false]) ()

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem polyQOf : IsPolyTime qOf := polyScan _ _ _

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem qOf_eq (l : List Bool) : qOf l = (delimit l).flatMap fun b => [true, b] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change [true, true, true, b] ++ qOf l = _
    rw [ih]
    simp [delimit]

-- Each frame `delimit B` of the input becomes the tokens of `Q`, of `delimit B` with each bit
-- preceded by a marker, of `Q` and of the bit `false`.
def itemsOf : List Bool → List Bool :=
  blocks [false] (fun b => [true, true, true, true, true, true, true, b])
    (fun _ => [true, true, true, false, false, true, false])

-- Seven markers before a bit: each bit of `B` preceded by three markers, then each bit of that
-- preceded by a marker.
-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem flatMap_seven (B : List Bool) :
    (B.flatMap fun b => [true, true, true, true, true, true, true, b]) =
      ((B.flatMap fun b => [true, true, true, b]).flatMap fun c => [true, c]) := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [ih]

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem flatMap_delimit (B : List Bool) :
    ((delimit B).flatMap fun b => [true, b]) =
      (B.flatMap fun b => [true, true, true, b]) ++ [true, false] := by
  rw [DenseSAT.Converter.delimit_eq, List.flatMap_append, List.flatMap_assoc]
  simp

theorem subst_itemsOf_frame (Q B r : List Bool) :
    Interleave.subst Q (itemsOf (delimit B ++ r)) =
      Q ++ ((delimit B).flatMap fun b => [true, b]) ++ Q ++ false ::
        Interleave.subst Q (itemsOf r) := by
  have ht : ([true, true, true, false, false, true, false] ++ itemsOf r) =
      ([true, false].flatMap fun c => [true, c]) ++
        (false :: (([false].flatMap fun c => [true, c]) ++ itemsOf r)) := rfl
  have hslot (t : List Bool) : Interleave.subst Q (false :: t) = Q ++ Interleave.subst Q t := rfl
  rw [itemsOf, blocks_frame, ← itemsOf, flatMap_seven, List.append_assoc, List.append_assoc,
    List.singleton_append, ht, hslot, Interleave.subst_lit, Interleave.subst_lit, hslot,
    Interleave.subst_lit, flatMap_delimit]
  simp

theorem itemsOf_frames (Q : List Bool) (bs : List (List Bool)) :
    Interleave.subst Q (itemsOf (bs.map delimit).flatten) =
      (bs.map fun B => Q ++ ((delimit B).flatMap fun b => [true, b]) ++ Q ++ [false]).flatten := by
  induction bs with
  | nil => simp [itemsOf, Interleave.subst]
  | cons B bs ih =>
    rw [List.map_cons, List.flatten_cons, subst_itemsOf_frame, ih]
    simp

/-- The bits after the first frame. -/
def restOf (x : List Bool) : List Bool := field false true x
/-- The payload of the second frame: the transport times. -/
def tsField (x : List Bool) : List Bool := field true false (restOf x)
/-- The bits after the second frame: the bound `K`. -/
def kField (x : List Bool) : List Bool := field false true (restOf x)

theorem polyTs : IsPolyTime tsField := (polyField false true).comp (polyField true false)
theorem polyK : IsPolyTime kField := (polyField false true).comp (polyField false true)

/-- The input of the interleaving machine: the framed payload of `p` with each bit preceded by a
marker, then the transformed frames of the transport times. -/
def pre (x : List Bool) : List Bool := delimit (qOf (field true false x)) ++ itemsOf (tsField x)

/-- The raw jobs field of the flow-shop instance. -/
def jobsRaw (x : List Bool) : List Bool := Interleave.core (pre x)

theorem polyJobs : IsPolyTime jobsRaw :=
  (polyAppend ((polyField true false).comp ((polyScan _ _ _).comp polyDelimit))
    (polyTs.comp (polyBlocks _ _ _))).comp Interleave.isPolyTime_core

/-- The bound-free robot decoder succeeds. -/
def valid (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (restOf x)).isSome && (undelimitBlocks (tsField x)).isSome

theorem polyValid : IsPolyTime valid :=
  IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (· && ·) polyUndelimitIsSome ((polyField false true).comp
      polyUndelimitIsSome))
    (polyTs.comp polyUndelimitBlocksIsSome)

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem polyBoolList (g : Bool → List Bool) : IsPolyTime g := by
  have h : (scan (fun (_ : Unit) b => ((), g b)) (fun _ => []) ()) ∘ (fun b : Bool => [b]) = g := by
    funext b
    simp [scan]
  exact h ▸ isPolyTime_singleton.comp (polyScan _ _ _)

-- Whether a bit string is nonempty.
-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
@[expose, nolint docBlame] public def nonEmpty (l : List Bool) : Bool := !l.isEmpty

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem polyNonEmpty : IsPolyTime nonEmpty := by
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
  (!nonEmpty (kField x) && !hasTrue (tsField x)) &&
    (!nonEmpty (tsField x) || !nonEmpty (field true false x))

theorem polyZeroFix : IsPolyTime zeroFix :=
  IsPolyTime.combine (· && ·)
    (IsPolyTime.combine (fun a b => !a && !b) (polyK.comp polyNonEmpty)
      (polyTs.comp polyHasTrue))
    (IsPolyTime.combine (fun a b => !a || !b) (polyTs.comp polyNonEmpty)
      ((polyField true false).comp polyNonEmpty))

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
  exact polyAppend (KeyTheorems.PHCollapse.polyConst _) (polyAppend h₁ (polyAppend polyK h₂))

/-! ### Correctness on well-framed inputs -/

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) (h : ∀ a, f a = some (g a))
    (l : List α) : l.mapM f = some (l.map g) := by
  rw [show f = fun a => pure (g a) from funext h]
  exact List.mapM_pure

theorem decode_listNat (Bs : List (List Bool)) :
    bitDecode (α := List ℕ) (Bs.map delimit).flatten = some (Bs.map Computability.decodeNat) := by
  rw [decode_list_nat, undelimitBlocks_flatten_delimit]
  rfl

theorem robot_decode (B1 B3 : List Bool) (Bs : List (List Bool)) :
    bitDecode (α := RobotFlowShopEqualProcessingInstance)
      (delimit B1 ++ (delimit (Bs.map delimit).flatten ++ B3)) =
      some (Computability.decodeNat B1, Bs.map Computability.decodeNat,
        Computability.decodeNat B3) := by
  rw [decode_prod_delimit, decode_prod_delimit, bitDecode_nat_eq, decode_listNat, bitDecode_nat_eq]
  rfl

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem flow_decode (js : List (List Bool × List Bool × List Bool)) (T : List Bool) :
    bitDecode (α := FlowShopScheduling.FlowShopSchedulingInstance)
      (delimit (Computability.encodeNat 3) ++
        (delimit ((js.map fun j => delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2).map
          delimit).flatten ++ T)) =
      some (3, js.map (fun j => [Computability.decodeNat j.1, Computability.decodeNat j.2.1,
        Computability.decodeNat j.2.2]), Computability.decodeNat T) := by
  have hjob (j : List Bool × List Bool × List Bool) :
      bitDecode (α := List ℕ) (delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2) =
        some [Computability.decodeNat j.1, Computability.decodeNat j.2.1,
          Computability.decodeNat j.2.2] := by
    have h := decode_listNat [j.1, j.2.1, j.2.2]
    simpa [List.append_assoc] using h
  have hjobs : bitDecode (α := List (List ℕ))
      ((js.map fun j => delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2).map delimit).flatten =
      some (js.map (fun j => [Computability.decodeNat j.1, Computability.decodeNat j.2.1,
        Computability.decodeNat j.2.2])) := by
    rw [decode_frameList, List.mapM_map]
    exact mapM_some _ _ hjob js
  rw [decode_prod_delimit, decode_prod_delimit, bitDecode_nat_eq, hjobs, bitDecode_nat_eq,
    Computability.decode_encodeNat]
  rfl

-- A sequence of complete frames is empty or ends with `false`, so a final `true` makes it fail to
-- parse; the private `decode_append_true` of `Karp/EqualCardinalityPartition.lean` uses the same
-- argument for decoding a `List ℕ`.
-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem undelimitBlocks_append_true (y : List Bool) :
    undelimitBlocks (y ++ [true]) = none := by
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
        rw [List.map_cons, List.flatten_cons, List.getLast?_append, DenseSAT.Converter.delimit_eq,
          List.getLast?_append]
        cases hb : (bs.map delimit).flatten.getLast? <;> simp_all
    exact hlast bs (by rw [← he]; simp)

/-- The well-framed inputs: `delimit B₁ ++ delimit (frames Bs) ++ B₃`. -/
def framed (B1 B3 : List Bool) (Bs : List (List Bool)) : List Bool :=
  delimit B1 ++ (delimit (Bs.map delimit).flatten ++ B3)

theorem fields_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    field true false (framed B1 B3 Bs) = B1 ∧
      restOf (framed B1 B3 Bs) = delimit (Bs.map delimit).flatten ++ B3 ∧
      tsField (framed B1 B3 Bs) = (Bs.map delimit).flatten ∧ kField (framed B1 B3 Bs) = B3 := by
  simp [framed, restOf, tsField, kField, field_delimit]

theorem jobsRaw_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    jobsRaw (framed B1 B3 Bs) =
      ((Bs.map fun B => delimit B1 ++ delimit B ++ delimit B1).map delimit).flatten := by
  obtain ⟨h1, -, h3, -⟩ := fields_framed B1 B3 Bs
  rw [jobsRaw, pre, h1, h3, qOf_eq, Interleave.core_eq, itemsOf_frames]
  have he (B : List Bool) : delimit (delimit B1 ++ delimit B ++ delimit B1) =
      ((delimit B1).flatMap fun b => [true, b]) ++ ((delimit B).flatMap fun b => [true, b]) ++
        ((delimit B1).flatMap fun b => [true, b]) ++ [false] := by
    rw [DenseSAT.Converter.delimit_eq, List.flatMap_append, List.flatMap_append]
  simp only [List.map_map, Function.comp_def, he]

theorem valid_framed (B1 B3 : List Bool) (Bs : List (List Bool)) :
    valid (framed B1 B3 Bs) = true := by
  obtain ⟨-, h2, h3, -⟩ := fields_framed B1 B3 Bs
  rw [valid, h2, h3]
  simp [framed, undelimitBlocks_flatten_delimit]

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem nonEmpty_frames (Bs : List (List Bool)) :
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

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem feasible_of_zero {m D : ℕ} {jobs : List (List ℕ)}
    (h : ∀ job ∈ jobs, ∀ l ∈ job, l = 0) :
    FlowShopScheduling.FlowShopSchedulingFeasible (m, jobs, D) := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
  · intro p j
    simp [len_eq_zero h]
  · intro p j k _
    simp [len_eq_zero h]
  · intro p hp j
    simp [len_eq_zero h]

-- Public, without a page, for `RobotFlowShopConstantTransport.Membership`.
public theorem zero_of_feasible {α : Type} (f : α → ℕ × ℕ × ℕ) {xs : List α}
    (h : FlowShopScheduling.FlowShopSchedulingFeasible
      (3, xs.map (fun x => [(f x).1, (f x).2.1, (f x).2.2]), 0)) :
    ∀ x ∈ xs, (f x).1 = 0 ∧ (f x).2.1 = 0 ∧ (f x).2.2 = 0 := by
  obtain ⟨σ, hend, -, -⟩ := h
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < (xs.map (fun x => [(f x).1, (f x).2.1, (f x).2.2])).length := by simpa using hj
  have h0 := hend 0 ⟨j, hj'⟩
  have h1 := hend 1 ⟨j, hj'⟩
  have h2 := hend 2 ⟨j, hj'⟩
  simp [FlowShopScheduling.len, List.getElem?_eq_getElem hj] at h0 h1 h2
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
  | none => rw [bitDecode_pair_eq, h1]
  | some pr =>
    obtain ⟨B1, R1⟩ := pr
    have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h1
    have hr : restOf x = R1 := by rw [hx]; simp [restOf, field_delimit]
    rw [hx, decode_prod_delimit]
    cases h2 : undelimit R1 with
    | none =>
      have : bitDecode (α := List ℕ × ℕ) R1 = none := by rw [bitDecode_pair_eq, h2]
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
      rw [hR, decode_prod_delimit, hB]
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
      rw [reduce, decode_prod_delimit, decode_prod_delimit]
      simp only [hv, Bool.false_eq_true, ↓reduceIte, hj]
      simp
    simp [robotFlowShopEqualProcessingDec, FlowShopScheduling.flowShopSchedulingDec, hr, hf]
  | true =>
    obtain ⟨B1, B3, Bs, rfl⟩ := framed_of_valid x hv
    have hmap : (Bs.map fun B => (B1, B, B1)).map (fun j => [Computability.decodeNat j.1,
        Computability.decodeNat j.2.1, Computability.decodeNat j.2.2]) =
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
        (delimit (((Bs.map fun B => (B1, B, B1)).map fun j =>
          delimit j.1 ++ delimit j.2.1 ++ delimit j.2.2).map delimit).flatten ++ T)) :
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
      rw [hF [true] (by simp [reduce, jobsRaw_framed, hv, hk, hz, Function.comp_def])]
      simp only [decide_eq_decide]
      constructor
      · intro _
        exact ⟨(wellFormed_iff _ _ _).2 (by decide), feasible_of_zero hall⟩
      · intro _
        exact feasible_of_zero hall
    | false =>
      rw [hF B3 (by simp [reduce, jobsRaw_framed, hv, hk, hz, Function.comp_def])]
      simp only [decide_eq_decide, wellFormed_iff]
      rcases Nat.eq_zero_or_pos (Computability.decodeNat B3) with h0 | hpos
      · rw [h0]
        simp only [lt_self_iff_false, false_and, iff_false]
        intro hfeas
        have hz' := zero_of_feasible
          (fun t => (Computability.decodeNat B1, t, Computability.decodeNat B1)) hfeas
        have hB3 : B3 = [] := (decodeNat_eq_zero_iff B3).1 h0
        have : zeroFix (framed B1 B3 Bs) = true := by
          rw [zeroFix_framed]
          refine ⟨hB3, fun B hB => ?_⟩
          obtain ⟨hp, ht, -⟩ := hz' (Computability.decodeNat B) (List.mem_map_of_mem hB)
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
