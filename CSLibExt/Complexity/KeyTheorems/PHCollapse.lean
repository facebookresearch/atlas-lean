/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Precompute
import Mathlib.Tactic.FinCases

/-!
# If P = NP then the polynomial hierarchy collapses to P

Bounded existential and universal quantifiers preserve polynomial-time decidability when
`P = NP`. Iterating this fact identifies the polynomial hierarchy with `P`.

Source:
S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009 (PH collapses to P if
P = NP); L. J. Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3
(1977), 1-22.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Turing Function TM2Program BitstringEncoding

private abbrev Bits := List Bool

private def scan {Q : Type} (step : Q → Bool → Q × Bits) (finish : Q → Bits)
    (q : Q) : Bits → Bits
  | [] => finish q
  | b :: x => (step q b).2 ++ scan step finish (step q b).1 x

private theorem polyScan {Q : Type} [Finite Q]
    (step : Q → Bool → Q × Bits) (finish : Q → Bits) (q₀ : Q) :
    IsPolyTime (scan step finish q₀) := by
  classical
  let := Fintype.ofFinite Q
  let prog : Q ⊕ Bool → TM2.Stmt (fun _ : Fin 3 => Bool) (Q ⊕ Bool) Bool
    | .inl q =>
      .peek 0 (fun _ o => o.isNone) <| .branch id
        (emit 1 (finish q) (.inr false))
        (.pop 0 (fun _ o => o.getD false) <| .branch id
          (emit 1 (step q true).2 (.inl (step q true).1))
          (emit 1 (step q false).2 (.inl (step q false).1)))
    | .inr false => moveB 1 2 some id (.inr false) (.inr true)
    | .inr true => .halt
  let comp : Host.Comp := {
    K := Fin 3, Γ := fun _ => Bool, L := Q ⊕ Bool, prog := prog,
    ks := [0, 1, 2], ks_nodup := by decide, mem_ks := by decide }
  let st (x r o : Bits) : Fin 3 → Bits := ![x, r, o]
  have up0 (x r o l : Bits) : update (st x r o) 0 l = st l r o := by
    funext k
    fin_cases k <;> rfl
  have up1 (x r o l : Bits) : update (st x r o) 1 l = st x l o := by
    funext k
    fin_cases k <;> rfl
  have hr (x : Bits) (q : Q) (v : Bool) (r : Bits) :
      Run prog (x.length + 1) ⟨some (.inl q), v, st x r []⟩
        ⟨some (.inr false), true, st [] ((scan step finish q x).reverse ++ r) []⟩ := by
    induction x generalizing q v r with
    | nil =>
      apply Run.single
      simp [prog, TM2.stepAux, emit, stepAux_pushList, scan, up1, st]
    | cons b x ih =>
      have h := ih (step q b).1 b ((step q b).2.reverse ++ r)
      simp only [scan, List.reverse_append, List.append_assoc]
      refine Run.head ?_ h
      cases b <;>
        simp [TM2.step, prog, TM2.stepAux, emit, stepAux_pushList, up0, up1, st]
  let B := Finset.univ.sup fun q : Q =>
    max (finish q).length (max (step q true).2.length (step q false).2.length)
  have bound (x : Bits) (q : Q) : (scan step finish q x).length ≤ (x.length + 1) * B := by
    have h (q : Q) : max (finish q).length
        (max (step q true).2.length (step q false).2.length) ≤ B :=
      Finset.le_sup (f := fun q : Q =>
        max (finish q).length (max (step q true).2.length (step q false).2.length))
        (Finset.mem_univ q)
    induction x generalizing q with
    | nil => simpa [scan] using (le_max_left _ _).trans (h q)
    | cons b x ih =>
      have hb : (step q b).2.length ≤ B := by cases b <;> have := h q <;> omega
      have hi := ih (step q b).1
      simp only [scan, List.length_append, List.length_cons, Nat.succ_mul] at hi ⊢
      omega
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 2)
    (gX := id) (start := .inl q₀) (done := .inr true) (Equiv.refl Bool) _
    ((Polynomial.X + 1) * (Polynomial.C B + 1) + 1) rfl
  intro x
  let y := scan step finish q₀ x
  have h₁ := hr x q₀ false []
  simp only [List.append_nil] at h₁
  obtain ⟨v, S, h₂, _, ho, _⟩ := moveB_run (M := prog)
    (self := Sum.inr false) (next := .inr true) (a := (1 : Fin 3)) (b := 2)
    (d := some) (g := id) rfl (by decide) y.reverse y.reverse [] true
    (st [] y.reverse []) (by simp [st]) rfl rfl
  have hi : update (fun _ : Fin 3 => ([] : Bits)) 0 x = st x [] [] := by
    funext k
    fin_cases k <;> rfl
  refine ⟨v, S, ?_, ?_⟩
  · change RunLe prog _ ⟨_, _, update _ 0 (x.map id)⟩ _
    rw [List.map_id, hi]
    apply (h₁.trans h₂).le
    have := bound x q₀
    simp [y, Nat.mul_add] at *
    omega
  · simpa [y, st, comp] using ho

private theorem polyConst (y : Bits) : IsPolyTime (fun _ : Bits => y) := by
  let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [])
  have he : scan step (fun _ => y) () = fun _ => y := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step] using ih
  rw [← he]
  exact polyScan _ _ _

private theorem polyPair {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

private theorem polyEncoded {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → Bits} (hf : IsPolyTime f) {g : α → β}
    (he : ∀ a, f (bitEncode a) = bitEncode (g a)) : IsPolyTime g := by
  obtain ⟨m⟩ := Preimage.raw_computable hf
  refine ⟨{ m with outputsFun := fun a => ?_ }⟩
  have h := m.outputsFun (bitEncode a)
  simp only [he] at h
  exact h

private def splitStep (left right : Bool) : Option Bool → Bool → Option Bool × Bits
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

private def field (left right : Bool) := scan (splitStep left right) (fun _ => []) (some false)

private theorem polyField (left right : Bool) : IsPolyTime (field left right) :=
  polyScan _ _ _

private theorem field_delimit (left right : Bool) (p r : Bits) :
    field left right (delimit p ++ r) = (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (splitStep left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, splitStep]
  induction p with
  | nil => simpa [field, delimit, scan, splitStep] using tail
  | cons b p ih =>
    cases left <;> simp_all [field, delimit, scan, splitStep]

private theorem polyAppend {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x ++ g x) := by
  apply (polyPair hf hg).comp (g := fun p : Bits × Bits => p.1 ++ p.2)
  apply polyEncoded (polyField true true)
  rintro ⟨x, y⟩
  change field _ _ (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
  simp [field_delimit, DenseSAT.Converter.bitEncode_list, DenseSAT.Converter.encSnd]

private theorem polyDelimit : IsPolyTime delimit := by
  let step (_ : Unit) (b : Bool) : Unit × Bits := ((), [true, b])
  have h : scan step (fun _ => [false]) () = delimit := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, delimit, ih]
  exact h ▸ polyScan step (fun _ => [false]) ()

private def unframeBits := scan
  (fun (payload b : Bool) => if payload then (false, [b]) else (b, [])) (fun _ => []) false

private theorem unframeBits_encode (x : Bits) : unframeBits (bitEncode x) = x := by
  rw [DenseSAT.Converter.bitEncode_list]
  induction x with
  | nil => rfl
  | cons b x ih => simpa [unframeBits, DenseSAT.Converter.encSnd, scan] using ih

private theorem polyFromRaw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : Bits → β} (hf : IsPolyTime f) {g : α → β}
    (he : ∀ a, f (bitEncode a) = g a) : IsPolyTime g := by
  obtain ⟨m⟩ := hf
  obtain ⟨mach⟩ := tm2ComputableInPolyTime_comp DenseSAT.EncodeBits.computable m
  refine ⟨({ mach with outputsFun := fun a => ?_ } :
    TM2ComputableInPolyTime bitEncode bitEncode g)⟩
  have ht := mach.outputsFun (bitEncode a)
  simp only [Function.comp_apply, id_eq, he] at ht
  exact ht

private theorem polyDecode {α : Type} [BitstringEncoding α] {f : Bits → α}
    (hf : IsPolyTime (fun s => bitEncode (f s))) : IsPolyTime f := by
  obtain ⟨m⟩ := Preimage.raw_computable hf
  let n : TM2ComputableInPolyTime id bitEncode f := { m with outputsFun := m.outputsFun }
  exact tm2ComputableInPolyTime_comp DenseSAT.DecodeBits.computable n

private theorem polyEncode {α : Type} [BitstringEncoding α] :
    IsPolyTime (bitEncode (α := α)) := by
  let m := DenseSAT.EncodeBits.computable
  exact ⟨{ m with outputsFun := fun a => m.outputsFun (bitEncode a) }⟩

private def readList : ℕ → Bits → List Bits
  | 0, _ => []
  | i + 1, s => field true false s :: readList i (field false true s)

private theorem readList_length (i : ℕ) (s : Bits) : (readList i s).length = i := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => simp [readList, ih]

private theorem readList_encoded (ws : List Bits) (r : Bits) :
    readList ws.length (((ws.map delimit).flatten) ++ r) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [readList, field_delimit, List.append_assoc] using congrArg (w :: ·) ih

private theorem polyReadList (i : ℕ) : IsPolyTime (readList i) := by
  apply polyDecode
  induction i with
  | zero => exact polyConst []
  | succ i ih =>
    change IsPolyTime (fun s => delimit (bitEncode (field true false s)) ++
      bitEncode (readList i (field false true s)))
    exact polyAppend (((polyField _ _).comp polyEncode).comp polyDelimit)
      ((polyField _ _).comp ih)

private def pack (b x : Bits) (ws : List Bits) : Bits :=
  delimit b ++ delimit x ++ (ws.map delimit).flatten

private def boundWord (s : Bits) : Bits := field true false s

private def inputWord (s : Bits) : Bits := field true false (field false true s)

private def history (i : ℕ) (s : Bits) : List Bits :=
  readList i (field false true (field false true s))

private theorem unpack_pack (b x : Bits) (ws : List Bits) :
    boundWord (pack b x ws) = b ∧ inputWord (pack b x ws) = x ∧
      history ws.length (pack b x ws) = ws := by
  simp only [boundWord, inputWord, history, pack, List.append_assoc, field_delimit,
    ite_true, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append]
  exact ⟨True.intro, True.intro, by simpa using readList_encoded ws []⟩

private def extend (i : ℕ) (q : Bits × Bits) : Bits :=
  pack (boundWord q.1) (inputWord q.1) (history i q.1 ++ [q.2])

private theorem extend_fields (i : ℕ) (s w : Bits) :
    boundWord (extend i (s, w)) = boundWord s ∧
      inputWord (extend i (s, w)) = inputWord s ∧
      history (i + 1) (extend i (s, w)) = history i s ++ [w] := by
  have h := unpack_pack (boundWord s) (inputWord s) (history i s ++ [w])
  simpa [extend, history, readList_length] using h

private theorem polyHistory (i : ℕ) : IsPolyTime (history i) :=
  ((polyField false true).comp (polyField false true)).comp (polyReadList i)

private theorem polyInput : IsPolyTime inputWord :=
  (polyField false true).comp (polyField true false)

private theorem polyBound : IsPolyTime boundWord := polyField true false

private theorem polyFrames (i : ℕ) :
    IsPolyTime (fun s => ((readList i s).map delimit).flatten) := by
  induction i with
  | zero => exact polyConst []
  | succ i ih =>
    exact polyAppend ((polyField true false).comp polyDelimit)
      ((polyField false true).comp ih)

private theorem polyExtend (i : ℕ) : IsPolyTime (extend i) := by
  let a (s : Bits) := unframeBits (field true false s)
  let w (s : Bits) := unframeBits (field false true s)
  have ha : IsPolyTime a := (polyField _ _).comp (polyScan _ _ _)
  have hw : IsPolyTime w := (polyField _ _).comp (polyScan _ _ _)
  have hhist : IsPolyTime (fun s => ((history i (a s)).map delimit).flatten) :=
    ((ha.comp (polyField false true)).comp (polyField false true)).comp (polyFrames i)
  have hp : IsPolyTime (fun s => pack (boundWord (a s)) (inputWord (a s))
      (history i (a s) ++ [w s])) :=
    by simpa only [pack, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, Function.comp_def] using
      polyAppend (polyAppend ((ha.comp polyBound).comp polyDelimit)
        ((ha.comp polyInput).comp polyDelimit)) (polyAppend hhist (hw.comp polyDelimit))
  apply polyFromRaw hp
  rintro ⟨x, y⟩
  change pack (boundWord (unframeBits (field _ _ (bitEncode (x, y)))))
    (inputWord (unframeBits (field _ _ (bitEncode (x, y)))))
    (history i (unframeBits (field _ _ (bitEncode (x, y)))) ++
      [unframeBits (field _ _ (bitEncode (x, y)))]) = _
  change pack (boundWord (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))))
    (inputWord (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))))
    (history i (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))) ++
      [unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y))]) = _
  simp only [field_delimit, ite_true, Bool.false_eq_true, ite_false, List.append_nil,
    List.nil_append, unframeBits_encode]
  rfl

private inductive Counter | base | acc | prod | index | scratch
  deriving DecidableEq

private instance : Fintype Counter where
  elems := ⟨↑[Counter.base, .acc, .prod, .index, .scratch], by decide⟩
  complete k := by cases k <;> decide

open Cslib.Complexity.CookLevin.CounterView Cslib.Complexity.CookLevin.Precompute

private abbrev Round (cs : List ℕ) := Option (Fin cs.length × HW)

private def roundAt (cs : List ℕ) (i : ℕ) (s : HW) : Round cs :=
  if h : i < cs.length then some (⟨i, h⟩, s) else none

private def sizeProg (cs : List ℕ) : Round cs ⊕ Fin 3 →
    TM2.Stmt (SΓ Counter) (Round cs ⊕ Fin 3) Bool
  | .inr 0 => .pop .out (fun _ o => o.isSome) <| .branch id
      (.push (.c .base) (fun _ => ()) (.goto fun _ => .inr 0))
      (.goto fun _ => .inl (roundAt cs 0 (.mul .head)))
  | .inl (some (i, s)) => hornS .base .acc .prod .index .scratch cs[i]
      (fun h => .inl (roundAt cs i h))
      (.inl (roundAt cs (i + 1) (.mul .head))) s
  | .inl none => moveB (.c .acc) .out (fun _ => some false) id (.inl none) (.inr 1)
  | .inr 1 => cleanS [.c .base] (.inr 1) (.inr 2)
  | .inr _ => .load (fun _ => false) .halt

private abbrev sizeTM (cs : List ℕ) : FinTM2 where
  K := SK Counter
  k₀ := .out
  k₁ := .out
  Γ := SΓ Counter
  Λ := Round cs ⊕ Fin 3
  main := .inr 0
  σ := Bool
  initialState := false
  m := sizeProg cs

private def counters (n m : ℕ) : Counter → ℕ
  | .base => n
  | .acc => m
  | _ => 0

private theorem sizeRead (cs : List ℕ) (x : Bits) (n : ℕ) (v : Bool) :
    Run (sizeProg cs) (x.length + 1)
      ⟨some (.inr 0), v, st (counters n 0) x⟩
      ⟨some (.inl (roundAt cs 0 (.mul .head))), false,
        st (counters (n + x.length) 0) []⟩ := by
  induction x generalizing n v with
  | nil =>
    simp only [List.length_nil, Nat.add_zero]
    apply Run.single
    apply congrArg (TM2.Cfg.mk _ false)
    funext k
    cases k with
    | out => rfl
    | c k => cases k <;> rfl
  | cons b x ih =>
    have step : TM2.step (sizeProg cs) ⟨some (.inr 0), v, st (counters n 0) (b :: x)⟩ =
        some ⟨some (.inr 0), true, st (counters (n + 1) 0) x⟩ := by
      apply congrArg some
      apply congrArg (TM2.Cfg.mk _ true)
      funext k
      cases k with
      | out => rfl
      | c k => cases k <;> rfl
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (ih (n + 1) true).head step

private theorem sizeEval (p : Polynomial ℕ) (n : ℕ) :
    ∃ v, Run (sizeProg (coeffs p)) (hornT (coeffs p) n 0)
      ⟨some (.inl (roundAt (coeffs p) 0 (.mul .head))), false, st (counters n 0) []⟩
      ⟨some (.inl none), v, st (counters n (p.eval n)) []⟩ := by
  let cs := coeffs p
  let mk (j : ℕ) (s : HW) : Round cs ⊕ Fin 3 := Sum.inl (roundAt cs j s)
  have hat (j : ℕ) : (if j < cs.length then mk j (.mul .head) else .inl none) =
      mk j (.mul .head) := by
    by_cases h : j < cs.length <;> simp [mk, roundAt, h]
  obtain ⟨v, hr⟩ := horner_run (M := sizeProg cs)
    (b := .base) (acc := .acc) (q := .prod) (ad := .index) (t := .scratch)
    cs (mk := mk) (exit := .inl none)
    (fun j hj s => by
      rw [hat]
      simp only [mk, sizeProg, roundAt, dite_eq_left hj, Fin.getElem_fin]) (by decide)
    cs.length 0 (by simp) (counters n 0) rfl rfl rfl false []
  rw [hat, List.drop_zero] at hr
  change Run _ (hornT cs n 0) _ ⟨_, v, st (update (counters n 0) .acc (hornVal cs n 0)) []⟩ at hr
  rw [hornVal_coeffs] at hr
  have hF : update (counters n 0) .acc (p.eval n) = counters n (p.eval n) := by
    funext k
    cases k <;> rfl
  exact ⟨v, hF ▸ hr⟩

private theorem sizeFinish (cs : List ℕ) (n m : ℕ) (v : Bool) :
    RunLe (sizeProg cs) (m + n + 3)
      ⟨some (.inl none), v, st (counters n m) []⟩
      (haltList (sizeTM cs) (List.replicate m false)) := by
  obtain ⟨v', S, hr, ha, ho, hk⟩ := moveB_run (M := sizeProg cs)
    (self := Sum.inl none) (next := .inr 1) (a := .c Counter.acc) (b := .out)
    (d := fun _ => some false) (g := id) rfl (by decide)
    (List.replicate m false) (cnt () m) [] v (st (counters n m) []) (by simp [st, counters])
    (by simp [IsBitBlock, cnt, List.map_replicate]) rfl
  have hS : S = st (counters n 0) (List.replicate m false) := by
    funext k
    cases k with
    | out => simpa using ho
    | c k => cases k with
      | acc => exact ha
      | _ => exact hk _ (by decide) (by decide)
  rw [hS] at hr
  have hc := clean_run (M := sizeProg cs) (ks := [.c Counter.base])
    (self := .inr 1) (next := .inr 2) rfl (by decide) n v'
    (st (counters n 0) (List.replicate m false)) (by
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      simp [st, counters, cnt])
  have hclean : (fun k => if k ∈ [SK.c Counter.base] then [] else
      st (counters n 0) (List.replicate m false) k) =
      st (counters 0 0) (List.replicate m false) := by
    funext k
    cases k with
    | out => rfl
    | c k => cases k <;> rfl
  rw [hclean] at hc
  have hf : Run (sizeProg cs) 1
      ⟨some (.inr 2), false, st (counters 0 0) (List.replicate m false)⟩
      (haltList (sizeTM cs) (List.replicate m false)) := by
    apply Run.single
    apply congrArg (TM2.Cfg.mk none false)
    funext k
    cases k with
    | out => rfl
    | c k => cases k <;> rfl
  exact ((hr.le le_rfl).trans (hc.trans (hf.le le_rfl))).mono (by simp; omega)

private theorem polySize (p : Polynomial ℕ) :
    IsPolyTime (fun x : Bits => List.replicate (p.eval x.length) false) := by
  obtain ⟨q, hq⟩ := IsPoly.hornT (coeffs p) (IsPoly.const 0)
  let machine : TM2ComputableInPolyTime id id
      (fun x : Bits => List.replicate (p.eval x.length) false) := {
    tm := sizeTM (coeffs p)
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := q + p + Polynomial.C 2 * Polynomial.X + Polynomial.C 4
    outputsFun x := Classical.choice <| by
      obtain ⟨v, he⟩ := sizeEval p x.length
      have hi : initList (sizeTM (coeffs p)) x =
          ⟨some (.inr 0), false, st (counters 0 0) x⟩ := by
        apply congrArg (TM2.Cfg.mk _ false)
        funext k
        cases k with
        | out => rfl
        | c k => cases k <;> rfl
      have hread := sizeRead (coeffs p) x 0 false
      simp only [Nat.zero_add] at hread
      obtain ⟨t, ht, hr⟩ := ((hread.trans he).le le_rfl).trans
        (sizeFinish (coeffs p) x.length (p.eval x.length) v)
      refine ⟨⟨⟨t, ?_⟩, ?_⟩⟩
      · simp only [id_eq, Equiv.refl, List.map_id, Option.map_some]
        change Run (sizeProg (coeffs p)) t (initList (sizeTM (coeffs p)) x)
          (haltList (sizeTM (coeffs p)) (List.replicate (p.eval x.length) false))
        rw [hi]
        exact hr
      · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, id_eq]
        rw [← hq]
        dsimp only
        omega }
  obtain ⟨h⟩ := tm2ComputableInPolyTime_comp DenseSAT.DecodeBits.computable machine
  exact tm2ComputableInPolyTime_comp h DenseSAT.EncodeBits.computable

private theorem field_length (left right : Bool) (s : Bits) :
    (field left right s).length ≤ s.length := by
  have h (q : Option Bool) : (scan (splitStep left right) (fun _ => []) q s).length ≤
      s.length := by
    induction s generalizing q with
    | nil => rfl
    | cons b s ih =>
      have hb : ((splitStep left right) q b).2.length ≤ 1 := by
        cases q with
        | none => cases right <;> simp [splitStep]
        | some q => cases q <;> cases left <;> simp [splitStep]
      have hi := ih (splitStep left right q b).1
      simp only [scan, List.length_append, List.length_cons]
      omega
  exact h _

private def pairRead (s : Bits) : Bits × Bits :=
  (unframeBits (field true false s), unframeBits (field false true s))

private theorem pairRead_encode (q : Bits × Bits) : pairRead (bitEncode q) = q := by
  rcases q with ⟨x, w⟩
  change (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode w))) = _
  simp [field_delimit, unframeBits_encode]

private theorem polyPairRead : IsPolyTime pairRead :=
  polyPair ((polyField _ _).comp (polyScan _ _ _)) ((polyField _ _).comp (polyScan _ _ _))

private theorem polyBoolCombine (op : Bool → Bool → Bool) {f g : Bits × Bits → Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun q => op (f q) (g q)) :=
  polyFromRaw (IsPolyTime.combine op (polyPairRead.comp hf) (polyPairRead.comp hg))
    (fun q => by simp only [Function.comp_apply, pairRead_encode])

private abbrev lengthComp : Host.Comp where
  K := Bool
  Γ _ := Bool
  L := Fin 3
  prog
    | 0 => .pop true (fun _ o => o.isSome) <| .branch id
        (.pop false (fun _ o => o.isSome) <| .branch id
          (.goto fun _ => 0) (.goto fun _ => 2))
        (.goto fun _ => 1)
    | _ => .halt
  ks := [false, true]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private def lengthStacks (b w : Bits) : Bool → Bits
  | false => b
  | true => w

private theorem lengthRun (b w : Bits) (v : Bool) :
    ∃ v' S, RunLe lengthComp.prog (w.length + 1)
      ⟨some 0, v, lengthStacks b w⟩
      ⟨some (if w.length ≤ b.length then 1 else 2), v', S⟩ := by
  induction w generalizing b v with
  | nil =>
    refine ⟨false, lengthStacks b [], 1, by simp, ?_⟩
    simp only [List.length_nil, Nat.zero_le, ite_true]
    apply Run.single
    apply congrArg (TM2.Cfg.mk _ false)
    funext k
    cases k <;> rfl
  | cons c w ih =>
    cases b with
    | nil =>
      refine ⟨false, lengthStacks [] w, 1, by simp, Run.single ?_⟩
      apply congrArg (TM2.Cfg.mk _ false)
      funext k
      cases k <;> rfl
    | cons d b =>
      obtain ⟨v', S, ht⟩ := ih b true
      have step : Run lengthComp.prog 1
          ⟨some 0, v, lengthStacks (d :: b) (c :: w)⟩
          ⟨some 0, true, lengthStacks b w⟩ := by
        apply Run.single
        apply congrArg (TM2.Cfg.mk _ true)
        funext k
        cases k <;> rfl
      refine ⟨v', S, ?_⟩
      simpa only [List.length_cons, Nat.succ_le_succ_iff, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using (step.le le_rfl).trans ht

private theorem polyLengthLe :
    IsPolyTime (fun q : Bits × Bits => decide (q.2.length ≤ q.1.length)) := by
  apply Host.isPolyTime_verifier (c := lengthComp) (cX := false) (cW := true)
    (gX := id) (gW := id) (start := 0) (yes := 1) (no := 2)
    (fun b w => decide (w.length ≤ b.length)) (Polynomial.X + 1)
    (by decide) (by decide) rfl rfl
  intro b w
  obtain ⟨v, S, hr⟩ := lengthRun b w false
  have hi : update (update (fun _ : Bool => ([] : Bits)) false b) true w =
      lengthStacks b w := by
    funext k
    cases k <;> rfl
  refine ⟨v, S, ?_⟩
  simpa [hi] using hr.mono (show w.length + 1 ≤ b.length + w.length + 1 by omega)

open Classical in
private theorem polyBoundedExists (h : P = NP) (i : ℕ) {f : Bits → Bool}
    (hf : IsPolyTime f) :
    IsPolyTime (fun s => decide (∃ w, w.length ≤ (boundWord s).length ∧
      f (extend i (s, w)) = true)) := by
  classical
  let V (q : Bits × Bits) := decide (q.2.length ≤ (boundWord q.1).length) && f (extend i q)
  have hV : IsPolyTime V := polyBoolCombine Bool.and
    (polyBound.map_fst.comp polyLengthLe) ((polyExtend i).comp hf)
  have hNP : (fun s => decide (∃ w, w.length ≤ (boundWord s).length ∧
      f (extend i (s, w)) = true)) ∈ NP := by
    refine ⟨Polynomial.X, V, hV, fun s => ?_⟩
    simp only [decide_eq_true_eq, Polynomial.eval_X, V, Bool.and_eq_true]
    constructor
    · rintro ⟨w, hw, hfw⟩
      exact ⟨w, hw.trans (field_length true false s), hw, hfw⟩
    · rintro ⟨w, -, hw, hfw⟩
      exact ⟨w, hw, hfw⟩
  rwa [← h] at hNP

private def quantified (R : Bits × List Bits → Bool) (i k : ℕ) (ex : Bool) (s : Bits) : Prop :=
  AltQuant (fun _ => (boundWord s).length) k ex
    (fun p => R (p.1, history i s ++ p.2)) (inputWord s)

private theorem quantified_exists (R : Bits × List Bits → Bool) (i k : ℕ) (s : Bits) :
    quantified R i (k + 1) true s ↔
      ∃ w, w.length ≤ (boundWord s).length ∧
        quantified R (i + 1) k false (extend i (s, w)) := by
  unfold quantified
  rw [AltQuant]
  apply exists_congr
  intro w
  rw [(extend_fields i s w).1, (extend_fields i s w).2.1, (extend_fields i s w).2.2]
  simp only [List.append_assoc, List.singleton_append]

private theorem quantified_forall (R : Bits × List Bits → Bool) (i k : ℕ) (s : Bits) :
    quantified R i (k + 1) false s ↔
      ∀ w, w.length ≤ (boundWord s).length →
        quantified R (i + 1) k true (extend i (s, w)) := by
  unfold quantified
  rw [AltQuant]
  apply forall_congr'
  intro w
  rw [(extend_fields i s w).1, (extend_fields i s w).2.1, (extend_fields i s w).2.2]
  simp only [List.append_assoc, List.singleton_append]

open Classical in
private theorem polyQuantified (h : P = NP) (R : Bits × List Bits → Bool)
    (hR : IsPolyTime R) (k i : ℕ) (ex : Bool) :
    IsPolyTime (fun s => decide (quantified R i k ex s)) := by
  induction k generalizing i ex with
  | zero =>
    have hp : IsPolyTime (fun s => (inputWord s, history i s)) := by
      apply polyDecode
      change IsPolyTime (fun s => delimit (bitEncode (inputWord s)) ++
        bitEncode (history i s))
      exact polyAppend ((polyInput.comp polyEncode).comp polyDelimit)
        ((polyHistory i).comp polyEncode)
    simpa [quantified, AltQuant, Function.comp_def] using hp.comp hR
  | succ k ih =>
    cases ex with
    | true =>
      simpa only [quantified_exists, decide_eq_true_eq] using
        polyBoundedExists h i (ih (i + 1) false)
    | false =>
      have hf := compl_mem_P (L := fun s => decide (quantified R (i + 1) k true s))
        (ih (i + 1) true)
      have hp := compl_mem_P (polyBoundedExists h i hf)
      change IsPolyTime _ at hp
      convert hp using 1
      funext s
      apply Bool.eq_iff_iff.mpr
      simp [quantified_forall, not_exists]

private theorem polyFst {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun q : Bits × β => q.1) := by
  have hu : IsPolyTime unframeBits := polyScan _ _ _
  apply polyFromRaw ((polyField true false).comp hu)
  rintro ⟨x, y⟩
  change unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode y)) = x
  simp [field_delimit, unframeBits_encode]

private theorem altQuant_bound (b c : ℕ → ℕ) (x : Bits) (hb : b x.length = c x.length)
    (k : ℕ) (ex : Bool) (R : Bits × List Bits → Bool) :
    AltQuant b k ex R x ↔ AltQuant c k ex R x := by
  induction k generalizing ex R with
  | zero => rfl
  | succ k ih => cases ex <;> simp only [AltQuant, hb, ih]

private theorem sigma_subset_P (h : P = NP) (k : ℕ) : SigmaK k ⊆ P := by
  classical
  rintro L ⟨p, R, hR, hL⟩
  let initial (x : Bits) := pack (List.replicate (p.eval x.length) false) x []
  have hi : IsPolyTime initial := by
    simpa only [initial, pack, List.map_nil, List.flatten_nil, List.append_nil,
      Function.comp_def] using
      polyAppend ((polySize p).comp polyDelimit) polyDelimit
  have hp := hi.comp (polyQuantified h R hR k 0 true)
  have he : (fun x => decide (quantified R 0 k true (initial x))) = L := by
    funext x
    apply Bool.eq_iff_iff.mpr
    have hu := unpack_pack (List.replicate (p.eval x.length) false) x []
    simp only [decide_eq_true_eq]
    unfold quantified initial
    rw [hu.1, hu.2.1]
    simp only [history, readList, List.nil_append, List.length_replicate]
    exact (altQuant_bound (fun _ => p.eval x.length) (fun n => p.eval n) x rfl
      k true R).trans (hL x).symm
  change IsPolyTime (fun x => decide (quantified R 0 k true (initial x))) at hp
  rwa [he] at hp

/-- **If P = NP then the polynomial hierarchy collapses to P.** If the complexity classes P and NP
are equal, then the polynomial hierarchy PH, the union of the classes $\Sigma_k^p$ over all
natural numbers $k$, is equal to P.

Source: S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009 (PH collapses to P if P = NP); L. J.
Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3 (1977), 1-22. -/
public theorem ph_collapses :
    MetaMathlibExt.ComplexityTheory.P = MetaMathlibExt.ComplexityTheory.NP →
      PH = MetaMathlibExt.ComplexityTheory.P
    := by
  intro h
  apply Set.Subset.antisymm
  · intro L hL
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
    exact sigma_subset_P h k hk
  · intro L hL
    apply Set.mem_iUnion.mpr
    exact ⟨0, 0, fun q => L q.1, polyFst.comp hL, fun _ => Iff.rfl⟩

end MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
