/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.CanonicalIndexedReplace
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestChildFrame
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestPrefixFrames
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.BinaryOrder
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestTypedWorklist

/-! # Assignment Children -/

@[expose] public section

namespace Cslib.Complexity.AssignmentChildren

open Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Embedding PolynomialEncoding ClosestValidityTools
open DensestKSubgraph.Internal

set_option autoImplicit false

/- The three preserved words copied into disposable scan or comparison tapes. -/
inductive Copy | slots | marker | labels
  deriving DecidableEq

instance : Fintype Copy := Fintype.ofList [.slots, .marker, .labels] (by intro c; cases c <;>
  decide)

/- Physical scratch plus the three reused workspaces for replacement, framing and prefixing. -/
inductive K | rep (k : CanonicalIndexedReplace.K) | frame (k : ClosestChildFrame.K)
  | pref (k : ClosestPrefixFrames.K) | cmp (k : BinaryOrder.K)
  | labels | marker | slotScan | choiceScan | tmp
  deriving DecidableEq, Fintype

/- Read slots left to right and, for each marker, read labels left to right. -/
inductive Lab | copy (c : Copy) | back (c : Copy) | slotLoop | choiceLoop
  | split (slot : Bool) (l : PairSplit.Lab) | cmp (l : BinaryOrder.Lab)
  | rep (l : CanonicalIndexedReplace.Lab) | frame (l : ClosestChildFrame.Lab)
  | pref (l : ClosestPrefixFrames.Lab) | clearValue | bump | finish | clearIndex | done | bad
  deriving DecidableEq, Fintype

abbrev rowStack : K := .rep .row
abbrev indexStack : K := .rep .index
abbrev valueStack : K := .rep .value
abbrev budgetStack : K := .frame .budget
abbrev contextStack : K := .pref .context
abbrev outputStack : K := .pref .output
abbrev start : Lab := .copy .slots

def copySrc : Copy → K
  | .slots => rowStack
  | .marker => .marker
  | .labels => .labels

def copyDst : Copy → K
  | .slots => .slotScan
  | .marker => .cmp .b
  | .labels => .choiceScan

def copyNext : Copy → Lab
  | .slots => .slotLoop
  | .marker => .cmp (.scan .eq)
  | .labels => .choiceLoop

def splitSrc : Bool → K := fun slot => if slot then .slotScan else .choiceScan
def splitDst : Bool → K := fun slot => if slot then .cmp .a else valueStack
def splitNext : Bool → Lab := fun slot => if slot then .copy .marker else .rep .copyRow

def keys (b : Bool) : SplitKeys K :=
  ⟨splitSrc b, splitDst b, .tmp, by cases b <;> decide, by cases b <;> decide, by cases b <;>
    decide⟩

def splitLabel (b : Bool) : PairSplit.Lab → Lab
  | .good => splitNext b
  | .bad => .bad
  | l => .split b l

def cmpEmb : SEmb (fun _ : BinaryOrder.K => Bool) (fun _ : K => Bool) where
  e := K.cmp
  inj _ _ h := K.cmp.inj h
  ι _ := Equiv.refl Bool

def cmpLabel : BinaryOrder.Lab → Lab
  | .done o => if o = .eq then .copy .labels else .bump
  | l => .cmp l

def repEmb : SEmb (fun _ : CanonicalIndexedReplace.K => Bool) (fun _ : K => Bool) where
  e := K.rep
  inj _ _ h := K.rep.inj h
  ι _ := Equiv.refl Bool

def repLabel : CanonicalIndexedReplace.Lab → Lab
  | .done true => .frame .copy
  | .done false => .bad
  | l => .rep l

def frameEmb : SEmb (fun _ : ClosestChildFrame.K => Bool) (fun _ : K => Bool) where
  e := fun k => if k = .moved then .rep .output else .frame k
  inj a b h := by by_cases ha : a = .moved <;> by_cases hb : b = .moved <;> simp_all
  ι _ := Equiv.refl Bool

def frameLabel : ClosestChildFrame.Lab → Lab
  | .done => .clearValue
  | l => .frame l

def prefEmb : SEmb (fun _ : ClosestPrefixFrames.K => Bool) (fun _ : K => Bool) where
  e := K.pref
  inj _ _ h := K.pref.inj h
  ι _ := Equiv.refl Bool

def prefLabel : ClosestPrefixFrames.Lab → Lab
  | .good => .done
  | .bad => .bad
  | l => .pref l

/- Finite program; no decoded label is used as a counter. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy c => moveB (copySrc c) .tmp some id (.copy c) (.back c)
  | .back c => splitB .tmp (copySrc c) (copyDst c) some id id (.back c) (copyNext c)
  | .slotLoop => .peek .slotScan (fun _ b => b.isSome) <|
      .branch id (.goto fun _ => .split true .read) (.goto fun _ => .finish)
  | .choiceLoop => .peek .choiceScan (fun _ b => b.isSome) <|
      .branch id (.goto fun _ => .split false .read) (.goto fun _ => .bump)
  | .split b l => mapS (keys b).emb (splitLabel b) (PairSplit.prog l)
  | .cmp l => mapS cmpEmb cmpLabel (BinaryOrder.prog l)
  | .rep l => mapS repEmb repLabel (CanonicalIndexedReplace.prog l)
  | .frame l => mapS frameEmb frameLabel (ClosestChildFrame.prog l)
  | .pref l => mapS prefEmb prefLabel (ClosestPrefixFrames.prog l)
  | .clearValue => cleanS [valueStack] .clearValue .choiceLoop
  | .bump => .push indexStack (fun _ => true) (.goto fun _ => .slotLoop)
  | .finish => moveB (.frame .acc) (.pref .input) some id .finish .clearIndex
  | .clearIndex => cleanS [indexStack] .clearIndex (.pref .loop)
  | .done | .bad => .halt

private lemma embeds_split (b : Bool) : Embeds (keys b).emb (splitLabel b) PairSplit.prog prog := by
  intro l
  cases l with | good | bad => exact Or.inr rfl | _ => exact Or.inl rfl

private lemma embeds_cmp : Embeds cmpEmb cmpLabel BinaryOrder.prog prog := by
  intro l
  cases l with | done => exact Or.inr rfl | _ => exact Or.inl rfl

private lemma embeds_rep : Embeds repEmb repLabel CanonicalIndexedReplace.prog prog := by
  intro l
  cases l with | done b => cases b <;> exact Or.inr rfl | _ => exact Or.inl rfl

private lemma embeds_frame : Embeds frameEmb frameLabel ClosestChildFrame.prog prog := by
  intro l
  cases l with | done => exact Or.inr rfl | _ => exact Or.inl rfl

private lemma embeds_pref : Embeds prefEmb prefLabel ClosestPrefixFrames.prog prog := by
  intro l
  cases l with | good | bad => exact Or.inr rfl | _ => exact Or.inl rfl

/- Contents kept unchanged on every call. The marker is a canonical binary natural. -/
structure Input where
  slots : List Bool
  labels : List Bool
  marker : List Bool
  context : List Bool
  fuel : ℕ

/- Boundary state. All buffer tapes not listed here are empty. -/
structure State where
  slotScan : List Bool := []
  choiceScan : List Bool := []
  left : List Bool := []
  right : List Bool := []
  index : ℕ := 0
  value : List Bool := []
  moved : List Bool := []
  acc : List Bool := []
  unprefixed : List Bool := []
  out : List Bool := []

/- Exact five-input and suffix-safe output layout. -/
def st (I : Input) (s : State) : K → List Bool
  | .rep k => CanonicalIndexedReplace.initial I.slots s.value s.index s.moved k
  | .frame k => ClosestChildFrame.initial [] I.fuel s.acc k
  | .pref k => ClosestPrefixFrames.initial s.unprefixed I.context s.out k
  | .cmp k => BinaryOrder.st s.left s.right k
  | .labels => I.labels
  | .marker => I.marker
  | .slotScan => s.slotScan
  | .choiceScan => s.choiceScan
  | .tmp => []

abbrev initial (I : Input) (suffix : List Bool) : K → List Bool := st I {out := suffix}

/- In one slot, choices preserve the exact input list order and multiplicity. -/
def atSlot (orig : List ℕ) (i : ℕ) (vs : List ℕ) : List (List ℕ) :=
  vs.map (fun v => orig.set i v)

/- The complete ascending scan. `tail` is the suffix starting at unary cursor `i`. -/
def rowsFrom (orig : List ℕ) (marker : ℕ) (vs : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | i, a :: as => (if a = marker then atSlot orig i vs else []) ++ rowsFrom orig marker vs (i+1) as

/- Unprefixed child payloads, with the canonical row frame and unary remaining fuel. -/
def payloads (rows : List (List ℕ)) (r : ℕ) : List (List Bool) :=
  rows.map (ClosestShortChildren.payload r)

/- Exact ordered contextual child payloads, before the outer worklist delimiter. -/
def children (slots : List ℕ) (marker : ℕ) (vs : List ℕ) (ctx : List Bool) (r : ℕ) : List (List
  Bool) :=
  (payloads (rowsFrom slots marker vs 0 slots) r).map (ctx ++ ·)

private lemma code_cons (v : ℕ) (vs : List ℕ) : bitEncode (v :: vs) = delimit (bitEncode v) ++
  bitEncode vs := rfl

lemma encode_set_le (row : List ℕ) (i v : ℕ) :
    (bitEncode (row.set i v)).length ≤ (bitEncode row).length + (delimit (bitEncode v)).length := by
  induction row generalizing i with
  | nil => exact Nat.le_add_right ..
  | cons a row ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, code_cons, List.length_append]; omega
    | succ i =>
      have h := ih i
      simp only [List.set_cons_succ, code_cons, List.length_append]
      omega

def copied (c : Copy) (I : Input) (s : State) : State :=
  match c with
  | .slots => {s with slotScan := I.slots}
  | .marker => {s with right := I.marker}
  | .labels => {s with choiceScan := I.labels}

private lemma copy_phase (c : Copy) (I : Input) (s : State) (v : Bool)
    (h : st I s (copyDst c) = []) :
    RunLe prog (2 * (st I s (copySrc c)).length + 2) ⟨some (.copy c), v, st I s⟩
      ⟨some (copyNext c), false, st I (copied c I s)⟩ := by
  have hr := copy_run (M := prog) (a := copySrc c) (b := copyDst c) (t := K.tmp)
    (first := .copy c) (second := .back c) (next := copyNext c) rfl rfl
    (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide) (st I s) v rfl
  rw [h, List.append_nil] at hr
  have he : update (st I s) (copyDst c) (st I s (copySrc c)) = st I (copied c I s) := by
    funext k
    cases c <;> cases k with
    | cmp j => cases j <;> rfl
    | _ => rfl
  exact he ▸ hr

def splitResult (slot : Bool) (s : State) (v rest : List Bool) : State :=
  if slot then {s with slotScan := rest, left := v} else {s with choiceScan := rest, value := v}

private lemma split_phase (b : Bool) (I : Input) (s : State) (v r : List Bool) (x : Bool)
    (hs : st I s (splitSrc b) = delimit v ++ r) (hd : st I s (splitDst b) = []) :
    ∃ x', RunLe prog (2 * v.length + 2) ⟨some (.split b .read), x, st I s⟩
      ⟨some (splitNext b), x', st I (splitResult b s v r)⟩ := by
  obtain ⟨x', h⟩ := split_run (keys b) (splitLabel b) (embeds_split b) v r (st I s) x hs rfl
  change RunLe prog _ _ ⟨some (splitNext b), x',
    update (update (st I s) (splitSrc b) r) (splitDst b) (v ++ st I s (splitDst b))⟩ at h
  rw [hd, List.append_nil] at h
  have he : update (update (st I s) (splitSrc b) r) (splitDst b) v = st I (splitResult b s v r) :=
    by
    funext k
    cases b <;> cases k with
    | cmp j => cases j <;> rfl
    | rep j => cases j <;> rfl
    | _ => rfl
  exact ⟨x', he ▸ h⟩

private lemma compare_phase (I : Input) (s : State) (a b : ℕ) (x : Bool)
    (ha : s.left = bitEncode a) (hb : s.right = bitEncode b) :
    ∃ x', RunLe prog ((bitEncode a).length + (bitEncode b).length + 1)
      ⟨some (.cmp (.scan .eq)), x, st I s⟩
      ⟨some (if a = b then .copy .labels else .bump), x', st I {s with left := [], right :=
        []}⟩ := by
  obtain ⟨x', hr⟩ := BinaryOrder.run_encodeNat a b x
  have h := embed_to embeds_cmp hr
    (s := st I s) (q := st I {s with left := [], right := []})
    (by intro j; cases j <;> simp [cmpEmb, st, BinaryOrder.st, ha, hb])
    (by intro j; cases j <;> rfl)
    (by intro k hk; cases k with | cmp j => exact (hk j rfl).elim | _ => rfl)
  refine ⟨x', ?_⟩
  simpa only [cmpLabel, Nat.compare_eq_eq, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    using h

private lemma replacement_phase (I : Input) (s : State) (orig : List ℕ) (v : ℕ) (x : Bool)
    (hrow : I.slots = bitEncode orig) (hv : s.value = bitEncode v) (hm : s.moved = [])
    (hi : s.index < orig.length) :
    ∃ x', RunLe prog (13 * (bitEncode orig).length + 6 * (bitEncode v).length + 18)
      ⟨some (.rep .copyRow), x, st I s⟩
      ⟨some (.frame .copy), x', st I {s with moved := bitEncode (orig.set s.index v)}⟩ := by
  obtain ⟨x', hr⟩ := CanonicalIndexedReplace.run_in_bounds orig s.index v [] x hi
  refine ⟨x', embed_to embeds_rep hr
    (by intro j; simp [repEmb, st, hrow, hv, hm])
    (by intro j; simp [repEmb, st, hrow, hv])
    (by intro k hk; cases k with | rep j => exact (hk j rfl).elim | _ => rfl)⟩

private lemma frame_phase (I : Input) (s : State) (v : Bool) :
    ∃ v', RunLe prog (5 * s.moved.length + 3 * I.fuel + 7)
      ⟨some (.frame .copy), v, st I s⟩
      ⟨some .clearValue, v', st I {s with
        moved := []
        acc := (delimit (delimit s.moved ++ List.replicate I.fuel true)).reverse ++ s.acc}⟩ := by
  obtain ⟨v', hr⟩ := ClosestChildFrame.run s.moved I.fuel s.acc v
  refine ⟨v', embed_to embeds_frame hr
    (by intro j; cases j <;> simp [frameEmb, st, ClosestChildFrame.st, CanonicalIndexedReplace.st])
    (by intro j; cases j <;> simp [frameEmb, st, ClosestChildFrame.st,
      CanonicalIndexedReplace.st]) ?_⟩
  intro k hk
  cases k with
  | rep j => cases j <;> first | rfl | exact (hk .moved rfl).elim
  | frame j => cases j <;> first | rfl | exact (hk .acc rfl).elim
  | _ => rfl

private lemma clear_value (I : Input) (s : State) (v : Bool) :
    RunLe prog (s.value.length + 1) ⟨some .clearValue, v, st I s⟩
      ⟨some .choiceLoop, false, st I {s with value := []}⟩ := by
  have h := clear_run (M := prog) (a := valueStack) (self := .clearValue)
    (next := .choiceLoop) rfl (st I s) v
  have he : update (st I s) valueStack [] = st I {s with value := []} := by
    funext k
    cases k with | rep j => cases j <;> rfl | _ => rfl
  exact he ▸ h

/- A full one-slot scan, in input label order, maintaining the reverse frame accumulator. -/
lemma choice_loop (orig vs : List ℕ) (I : Input) (s : State) (x : Bool) (W : ℕ)
    (hpos : s.index < orig.length) (hrow : I.slots = bitEncode orig)
    (hs : s.choiceScan = bitEncode vs) (hv : s.value = []) (hm : s.moved = [])
    (hW : 1 ≤ W) (hslot : I.slots.length ≤ W) (hvs : (bitEncode vs).length ≤ W) (hf : I.fuel ≤ W) :
    RunLe prog (100 * W * vs.length + 1) ⟨some .choiceLoop, x, st I s⟩
      ⟨some .bump, false, st I {s with
        choiceScan := []
        acc := (DepthFirst.frames (payloads (atSlot orig s.index vs) I.fuel)).reverse ++
          s.acc}⟩ := by
  induction vs generalizing s x with
  | nil =>
    have hnil : s.choiceScan = [] := hs
    have he : s = {s with choiceScan := []} := by cases s; simp_all
    have h : RunLe prog 1 ⟨some .choiceLoop, x, st I s⟩ ⟨some .bump, false, st I s⟩ := by
      apply (Run.single ?_).le le_rfl
      have hh : st I s .choiceScan = [] := hnil
      simp [prog, TM2.stepAux, hh]
    simpa [atSlot, payloads, ← he] using h
  | cons v vs ih =>
    let w := bitEncode v
    let rem := bitEncode vs
    let t := {s with choiceScan := rem, value := w}
    let z := bitEncode (orig.set s.index v)
    let a := (delimit (delimit z ++ cnt true I.fuel)).reverse ++ s.acc
    let u := {s with
      choiceScan := rem
      value := []
      moved := []
      acc := a}
    have hcost : 2 * w.length + 1 + rem.length ≤ W := by
      simpa only [code_cons, List.length_append, length_delimit, w, rem] using hvs
    have hw : w.length ≤ W := by omega
    have hz : z.length ≤ 4 * W := by
      have h := encode_set_le orig s.index v
      rw [length_delimit, ← hrow] at h
      change z.length ≤ I.slots.length + (2 * w.length + 1) at h
      omega
    have hscan : st I s .choiceScan = delimit w ++ rem := by
      change s.choiceScan = _
      exact hs.trans (code_cons v vs)
    have first : RunLe prog 1 ⟨some .choiceLoop, x, st I s⟩
        ⟨some (.split false .read), true, st I s⟩ := by
      apply (Run.single ?_).le le_rfl
      simp only [prog, TM2.stepAux, hscan]
      cases w <;> rfl
    obtain ⟨x₁, h₁⟩ := split_phase false I s w rem true hscan hv
    obtain ⟨x₂, h₂⟩ := replacement_phase I t orig v x₁ hrow rfl hm hpos
    obtain ⟨x₃, h₃⟩ := frame_phase I {t with moved := z} x₂
    have h₄ := clear_value I {t with moved := [], acc := a} x₃
    have ht : RunLe prog (100 * W) ⟨some .choiceLoop, x, st I s⟩
        ⟨some .choiceLoop, false, st I u⟩ := by
      have h := ((((first.trans h₁).trans h₂).trans h₃).trans h₄)
      apply h.mono
      simp only [t, z, w]
      change 1 + (2 * w.length + 2) + (13 * (bitEncode orig).length + 6 * w.length + 18) +
        (5 * z.length + 3 * I.fuel + 7) + (w.length + 1) ≤ _
      rw [← hrow]
      omega
    have hrest := ih u false hpos rfl rfl rfl (by change rem.length ≤ W; omega)
    have h := (ht.trans hrest).mono (B' := 100 * W * (v :: vs).length + 1)
      (by rw [List.length_cons, Nat.mul_succ]; omega)
    simpa [atSlot, payloads, DepthFirst.frames, ClosestShortChildren.payload, u, a, z, hv, hm,
      List.reverse_append, List.append_assoc] using h

def scanning (tail : List ℕ) (i : ℕ) (a o : List Bool) : State :=
  {slotScan := bitEncode tail, index := i, acc := a, out := o}

private lemma bump_phase (I : Input) (s : State) (v : Bool) :
    RunLe prog 1 ⟨some .bump, v, st I s⟩ ⟨some .slotLoop, v, st I {s with index := s.index+1}⟩ := by
  apply (Run.single ?_).le le_rfl
  apply congrArg (fun S => (⟨some Lab.slotLoop, v, S⟩ : TM2.Cfg _ Lab Bool))
  funext k
  cases k with | rep j => cases j <;> rfl | _ => rfl

/- The slot loop emits exactly the children of its unprocessed suffix in slot-major order. -/
lemma slot_loop (orig vs : List ℕ) (marker : ℕ) (I : Input) (tail : List ℕ) (i : ℕ)
    (a o : List Bool) (v : Bool) (W : ℕ) (hpos : i + tail.length = orig.length)
    (hrow : I.slots = bitEncode orig) (hvs : I.labels = bitEncode vs) (hm : I.marker =
      bitEncode marker)
    (hW : 1 ≤ W) (hslot : I.slots.length ≤ W) (hchoices : I.labels.length ≤ W)
    (hmark : I.marker.length ≤ W) (hf : I.fuel ≤ W) (htail : (bitEncode tail).length ≤ W) :
    RunLe prog (120 * W * (vs.length+1) * tail.length + 1)
      ⟨some .slotLoop, v, st I (scanning tail i a o)⟩
      ⟨some .finish, false, st I (scanning [] (i+tail.length)
        ((DepthFirst.frames (payloads (rowsFrom orig marker vs i tail) I.fuel)).reverse ++
          a) o)⟩ := by
  induction tail generalizing i a v with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_zero, rowsFrom, payloads,
      List.map_nil, DepthFirst.frames_nil, List.reverse_nil, List.nil_append]
    exact (Run.single rfl).le le_rfl
  | cons b tail ih =>
    let z := bitEncode b
    let w := bitEncode tail
    let s := scanning (b :: tail) i a o
    let t := {scanning tail i a o with left := z}
    let u := {scanning tail i a o with left := z, right := I.marker}
    have hlen : 2 * z.length + 1 + w.length ≤ W := by
      simpa only [code_cons, List.length_append, length_delimit, z, w] using htail
    have hs : st I s .slotScan = delimit z ++ w := code_cons b tail
    have h₁ : RunLe prog 1 ⟨some .slotLoop, v, st I s⟩
        ⟨some (.split true .read), true, st I s⟩ := by
      apply (Run.single ?_).le le_rfl
      simp only [prog, TM2.stepAux, hs]
      cases z <;> rfl
    obtain ⟨x₁, h₂⟩ := split_phase true I s z w true hs rfl
    have h₃ : RunLe prog (2 * I.marker.length + 2) ⟨some (.copy .marker), x₁, st I t⟩
        ⟨some (.cmp (.scan .eq)), false, st I u⟩ := copy_phase .marker I t x₁ rfl
    obtain ⟨x₂, h₄⟩ := compare_phase I u b marker false rfl hm
    have hpre := (((h₁.trans h₂).trans h₃).trans h₄)
    have hrestpos : i + 1 + tail.length = orig.length := by
      simp only [List.length_cons] at hpos
      omega
    have hidx : i < orig.length := by omega
    have htail' : (bitEncode tail).length ≤ W := by change w.length ≤ W; omega
    have hprefix (hEq : b = marker) :
        RunLe prog (120 * W * (vs.length+1))
          ⟨some .slotLoop, v, st I s⟩
          ⟨some .slotLoop, false, st I (scanning tail (i+1)
            ((DepthFirst.frames (payloads (atSlot orig i vs) I.fuel)).reverse ++ a) o)⟩ := by
      simp only [hEq, ite_true] at hpre
      let ready := {scanning tail i a o with choiceScan := I.labels}
      have hc : RunLe prog (2 * I.labels.length + 2) ⟨some (.copy .labels), x₂, st I (scanning
        tail i a o)⟩
          ⟨some .choiceLoop, false, st I ready⟩ := copy_phase .labels I (scanning tail i a o) x₂ rfl
      have hvs' : (bitEncode vs).length ≤ W := hvs ▸ hchoices
      have hg := choice_loop orig vs I ready false W hidx hrow hvs rfl rfl hW hslot hvs' hf
      have hstep := bump_phase I (scanning tail i
        ((DepthFirst.frames (payloads (atSlot orig i vs) I.fuel)).reverse ++ a) o) false
      apply (((hpre.trans hc).trans hg).trans hstep).mono
      rw [← hm, Nat.mul_succ]
      have hmul := Nat.mul_le_mul_right vs.length (show 100 * W ≤ 120 * W by omega)
      omega
    by_cases hEq : b = marker
    · have hfirst := hprefix hEq
      have hnext := ih (i+1) ((DepthFirst.frames (payloads (atSlot orig i vs) I.fuel)).reverse ++ a)
        false hrestpos htail'
      have wall := (hfirst.trans hnext).mono (B' := 120 * W * (vs.length+1) * (b :: tail).length +
        1)
        (by rw [List.length_cons, Nat.mul_succ (120 * W * (vs.length + 1)) tail.length]; omega)
      simpa only [s, List.length_cons, Nat.add_assoc, Nat.add_comm 1 tail.length,
        rowsFrom, hEq, ite_true, payloads, List.map_append, DepthFirst.frames_append,
        List.reverse_append, List.append_assoc] using wall
    · simp only [hEq, ite_false] at hpre
      have hstep := bump_phase I (scanning tail i a o) x₂
      have hfirst : RunLe prog (120 * W * (vs.length+1)) ⟨some .slotLoop, v, st I s⟩
          ⟨some .slotLoop, x₂, st I (scanning tail (i+1) a o)⟩ := by
        apply (hpre.trans hstep).mono
        rw [← hm, Nat.mul_succ]
        have hl : (bitEncode b).length = z.length := rfl
        omega
      have hnext := ih (i+1) a x₂ hrestpos htail'
      have wall := (hfirst.trans hnext).mono (B' := 120 * W * (vs.length+1) * (b :: tail).length +
        1)
        (by rw [List.length_cons, Nat.mul_succ (120 * W * (vs.length + 1)) tail.length]; omega)
      simpa only [s, List.length_cons, Nat.add_assoc, Nat.add_comm 1 tail.length,
        rowsFrom, hEq, ite_false, List.nil_append] using wall

private lemma finish_phase (I : Input) (i : ℕ) (a o : List Bool) (v : Bool) :
    RunLe prog (a.length + i + 2) ⟨some .finish, v, st I (scanning [] i a o)⟩
      ⟨some (.pref .loop), false, st I {unprefixed := a.reverse, out := o}⟩ := by
  let s := scanning [] i a o
  let t : State := {unprefixed := a.reverse, index := i, out := o}
  obtain ⟨v₁, h₁⟩ := move_run (M := prog) (a := K.frame .acc) (b := K.pref .input)
    (self := .finish) (next := .clearIndex) rfl (by decide) (st I s) v
  have he : update (update (st I s) (.frame .acc) []) (.pref .input) (a.reverse ++ []) = st I t :=
    by
    funext k
    cases k with
    | frame j => cases j <;> rfl
    | pref j => cases j <;> simp [st, t, s, scanning, ClosestPrefixFrames.st]
    | _ => rfl
  change RunLe prog (a.length + 1) _ ⟨some .clearIndex, v₁,
    update (update (st I s) (.frame .acc) []) (.pref .input) (a.reverse ++ [])⟩ at h₁
  rw [he] at h₁
  have h₂ := clear_run (M := prog) (a := indexStack) (self := .clearIndex)
    (next := .pref .loop) rfl (st I t) v₁
  have hq : update (st I t) indexStack [] = st I {unprefixed := a.reverse, out := o} := by
    funext k
    cases k with | rep j => cases j <;> rfl | _ => rfl
  change RunLe prog ((List.replicate i true).length + 1) _
      ⟨some (.pref .loop), false, update (st I t) indexStack []⟩ at h₂
  rw [hq, List.length_replicate] at h₂
  exact (h₁.trans h₂).mono (by omega)

private lemma prefix_phase (I : Input) (ps : List (List Bool)) (o : List Bool) :
    ∃ v', RunLe prog (4 * (DepthFirst.frames ps).length + (5 * I.context.length + 3) * ps.length +
      2)
      ⟨some (.pref .loop), false, st I {unprefixed := DepthFirst.frames ps, out := o}⟩
      ⟨some .done, v', initial I (DepthFirst.frames (ps.map (I.context ++ ·)) ++ o)⟩ := by
  obtain ⟨v', hr⟩ := ClosestPrefixFrames.run ps I.context o false
  exact ⟨v', embed_to embeds_pref hr (by intro k; simp [prefEmb, st]) (by intro k; simp [prefEmb,
    st])
    (by intro k h; cases k with | pref j => exact (h j rfl).elim | _ => rfl)⟩

lemma rowsFrom_length_le (orig vs tail : List ℕ) (marker i : ℕ) :
    (rowsFrom orig marker vs i tail).length ≤ tail.length * vs.length := by
  induction tail generalizing i with
  | nil => simp [rowsFrom]
  | cons b tail ih =>
    have h := ih (i+1)
    by_cases hb : b = marker <;>
      simp [rowsFrom, hb, atSlot, Nat.succ_mul] <;> omega

lemma mem_rowsFrom_set {orig vs tail z : List ℕ} {marker i : ℕ}
    (h : z ∈ rowsFrom orig marker vs i tail) : ∃ j v, v ∈ vs ∧ z = orig.set j v := by
  induction tail generalizing i with
  | nil => simp [rowsFrom] at h
  | cons b tail ih =>
    rw [rowsFrom, List.mem_append] at h
    rcases h with h | h
    · by_cases hb : b = marker
      · obtain ⟨v, hv, he⟩ := List.mem_map.mp (by simpa only [hb, ite_true, atSlot] using h)
        exact ⟨i, v, hv, he.symm⟩
      · simp [hb] at h
    · exact ih h

private lemma encoded_mem_len {vs : List ℕ} {v : ℕ} (h : v ∈ vs) :
    (bitEncode v).length ≤ (bitEncode vs).length := by
  induction vs with
  | nil => simp at h
  | cons a vs ih =>
    rw [code_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | hv
    · omega
    · have h := ih hv
      omega

private lemma raw_length_le (orig vs tail : List ℕ) (marker i r W : ℕ)
    (hW : 1 ≤ W) (hx : (bitEncode orig).length ≤ W) (hv : (bitEncode vs).length ≤ W) (hr : r ≤ W) :
    (DepthFirst.frames (payloads (rowsFrom orig marker vs i tail) r)).length ≤
      24 * W * (tail.length * vs.length) := by
  let rows := rowsFrom orig marker vs i tail
  let ps := payloads rows r
  have hp (p) (h : p ∈ ps) : p.length ≤ 11 * W := by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, v, hmem, rfl⟩ := mem_rowsFrom_set hz
    have hset := encode_set_le orig j v
    rw [length_delimit] at hset
    have hv₁ := (encoded_mem_len hmem).trans hv
    simp only [ClosestShortChildren.payload, List.length_append, length_delimit,
      List.length_replicate]
    omega
  have h := DepthFirst.Typed.frames_length_le ps (11 * W) hp
  have hcount : ps.length ≤ tail.length * vs.length := by
    simpa only [ps, payloads, List.length_map, rows] using rowsFrom_length_le orig vs tail marker i
  exact h.trans ((Nat.mul_le_mul hcount (show 2 * (11*W) + 1 ≤ 24 * W by omega)).trans (by rw
    [Nat.mul_comm]))

/- Input bit envelope; the unary budget is counted as physically present input. -/
def wireSize (I : Input) : ℕ :=
  I.slots.length + I.labels.length + I.marker.length + I.context.length + I.fuel + 1

/- Polynomial machine clock. It is cubic in wire size since each list length is at most its code
  size. -/
def clock (W k l : ℕ) : ℕ := 120 * W * (l+1) * k + 130 * W * (k*l) + 10 * W + 10

/- The complete exact generator. The context and all caller inputs are preserved, contents are
prepended to the existing output, and all private tapes are empty at exit. -/
theorem run (slots vs : List ℕ) (marker r : ℕ) (ctx o : List Bool) (v : Bool) :
    let I : Input := ⟨bitEncode slots, bitEncode vs, bitEncode marker, ctx, r⟩
    ∃ v', RunLe prog (clock (wireSize I) slots.length vs.length)
      ⟨some start, v, initial I o⟩
      ⟨some .done, v', initial I (DepthFirst.frames (children slots marker vs ctx r) ++ o)⟩ := by
  let I : Input := ⟨bitEncode slots, bitEncode vs, bitEncode marker, ctx, r⟩
  let W := wireSize I
  let ps := payloads (rowsFrom slots marker vs 0 slots) r
  let L := (DepthFirst.frames ps).length
  have hW : 1 ≤ W := by dsimp [W, wireSize]; omega
  have hx : I.slots.length ≤ W := by dsimp [W, wireSize]; omega
  have hv : I.labels.length ≤ W := by dsimp [W, wireSize]; omega
  have hm : I.marker.length ≤ W := by dsimp [W, wireSize]; omega
  have hc : ctx.length ≤ W := by dsimp [W, wireSize, I]; omega
  have hf : r ≤ W := by dsimp [W, wireSize, I]; omega
  have h₁ : RunLe prog (2 * I.slots.length + 2) ⟨some start, v, initial I o⟩
      ⟨some .slotLoop, false, st I (scanning slots 0 [] o)⟩ := copy_phase .slots I {out := o} v rfl
  have h₂ := slot_loop slots vs marker I slots 0 [] o false W (by simp) rfl rfl rfl hW hx hv hm hf
    hx
  have h₃ := finish_phase I slots.length (DepthFirst.frames ps).reverse o false
  have h₂' : RunLe prog (120 * W * (vs.length+1) * slots.length + 1)
      ⟨some .slotLoop, false, st I (scanning slots 0 [] o)⟩
      ⟨some .finish, false, st I (scanning [] slots.length (DepthFirst.frames ps).reverse o)⟩ := by
    simpa only [Nat.zero_add, List.append_nil, ps] using h₂
  rw [List.reverse_reverse, List.length_reverse] at h₃
  obtain ⟨v', h₄⟩ := prefix_phase I ps o
  refine ⟨v', (((h₁.trans h₂').trans h₃).trans h₄).mono ?_⟩
  have hL : L ≤ 24 * W * (slots.length * vs.length) := raw_length_le slots vs slots marker 0 r W
    hW hx hv hf
  have hP : ps.length ≤ slots.length * vs.length := by
    simpa only [ps, payloads, List.length_map] using rowsFrom_length_le slots vs slots marker 0
  have hi : slots.length ≤ W := (decoded_list_length_le (bitDecode_bitEncode slots)).trans hx
  have he : (5 * I.context.length + 3) * ps.length ≤ 8 * W * (slots.length * vs.length) :=
    Nat.mul_le_mul (by change 5 * ctx.length + 3 ≤ _; omega) hP
  change 2 * I.slots.length + 2 + (120 * W * (vs.length+1) * slots.length + 1) +
    (L + slots.length + 2) + (4 * L + (5 * I.context.length + 3) * ps.length + 2) ≤
      clock W slots.length vs.length
  unfold clock
  have heq : 130 * W * (slots.length * vs.length) =
      5 * (24 * W * (slots.length * vs.length)) + 8 * W * (slots.length * vs.length) +
        2 * W * (slots.length * vs.length) := by ring
  rw [heq]
  omega

/- Callable generator in any agreeing embedding; unrelated host tapes are preserved. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (slots vs : List ℕ) (marker r : ℕ) (ctx o : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j))
    (hs : Agree E (initial ⟨bitEncode slots, bitEncode vs, bitEncode marker, ctx, r⟩ o) S) :
    let I : Input := ⟨bitEncode slots, bitEncode vs, bitEncode marker, ctx, r⟩
    ∃ v' T, RunLe M (clock (wireSize I) slots.length vs.length) ⟨some (φ start), v, S⟩
      ⟨some (φ .done), v', T⟩ ∧ Frame E S T ∧
      Agree E (initial I (DepthFirst.frames (children slots marker vs ctx r) ++ o)) T := by
  obtain ⟨v', hr⟩ := run slots vs marker r ctx o v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ he hr hs
  exact ⟨v', T, ht, hf, ha⟩

end Cslib.Complexity.AssignmentChildren
