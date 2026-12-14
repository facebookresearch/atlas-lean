/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Frames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatMachine
public import CSLibExt.Computability.CookLevin
public import Mathlib.Tactic.FinCases
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Normalize the three-row instance

Reject bad framing or arity, and decode the three rows and the budget using the standard
decoders. Keep canonical encodings for the downstream comparisons.
-/

@[expose] public section

section

/- Raw instance decoder for exactly three List Nat rows and one binary Nat.
It checks framing and arity only. Numeric fields are normalized according to
`decodeNat`, not restricted to the encoder's image. -/

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.InstanceNormalize

open Turing Function Computability MetaMathlibExt
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF

abbrev Bits := List Bool
abbrev Slots := Fin 3 → Bits
abbrev InstanceData := List (List Nat) × Nat
abbrev ThreeRows := List Nat × List Nat × List Nat
abbrev Decoded := List Nat × List Nat × List Nat × Nat

abbrev vacant : Slots := fun _ => []

def slots (p q r : Bits) (i : Fin 3) : Bits := if i = 0 then p else if i = 1 then q else r

def fields (fs : List Bits) (i : Fin 3) : Bits := fs[i.val]?.getD []

private theorem fields_three (a b c : Bits) : fields [a, b, c] = slots a b c := by
  funext i; fin_cases i <;> rfl

private theorem update_zero (a b c p : Bits) : update (slots a b c) 0 p = slots p b c := by
  funext i; fin_cases i <;> rfl

private theorem update_one (a b c p : Bits) : update (slots a b c) 1 p = slots a p c := by
  funext i; fin_cases i <;> rfl

private theorem update_two (a b c p : Bits) : update (slots a b c) 2 p = slots a b p := by
  funext i; fin_cases i <;> rfl

private theorem slots_vacant : slots [] [] [] = vacant := by
  funext i; fin_cases i <;> rfl

def rowsDecode (f : Slots) : Option ThreeRows :=
  (bitDecode (f 0) : Option (List Nat)).bind fun a =>
    (bitDecode (f 1) : Option (List Nat)).bind fun b =>
      (bitDecode (f 2) : Option (List Nat)).map fun c => (a, b, c)

/- The machine's raw parser expressed in terms of the same stock framing
and numeric decoding functions. `decode_eq_some_iff` relates it to `bitDecode`. -/
def decode (x : Bits) : Option Decoded :=
  (undelimit x).bind fun pq =>
    (FixedFrames.decode 3 pq.1).bind fun fs =>
      (rowsDecode (fields fs)).map fun (a, b, c) => (a, b, c, decodeNat pq.2)

private theorem length_three {α : Type} (fs : List α) (h : fs.length = 3) :
    ∃ a b c, fs = [a, b, c] := by
  rcases fs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;> simp_all

private theorem mapM_length {α β : Type} (f : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map List.length) h.symm
  | cons a xs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hb : xs.mapM f with
      | none => simp [ha, hb] at h
      | some bs =>
        have he : b :: bs = ys := by simpa [ha, hb] using h
        subst ys
        simp [ih hb]

private theorem rowsDecode_map (p q r : Bits) (a b c : List Nat) :
    rowsDecode (fields [p, q, r]) = some (a, b, c) ↔
      [p, q, r].mapM (bitDecode (α := List Nat)) = some [a, b, c] := by
  rw [fields_three]
  change ((bitDecode p : Option (List Nat)).bind fun u =>
    (bitDecode q : Option (List Nat)).bind fun v => (bitDecode (α := List Nat) r).map fun w =>
      (u, v, w)) = some (a, b, c) ↔ _
  cases hp : bitDecode (α := List Nat) p <;> cases hq : bitDecode (α := List Nat) q <;>
    cases hr : bitDecode (α := List Nat) r <;> simp [List.mapM_cons, bind, Option.bind, hp, hq, hr]

private theorem decode_pair_of_fields {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x p q : Bits} {a : α} {b : β} (h : undelimit x = some (p, q))
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) : bitDecode x = some (a, b) := by
  change (match undelimit x with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some a, some b => some (a, b)
      | _, _ => none) = some (a, b)
  simp [h, hp, hq]

/- Success agrees with the canonical instance decoder on every raw word. -/
theorem decode_eq_some_iff (x : Bits) (a b c : List Nat) (t : Nat) :
    decode x = some (a, b, c, t) ↔ bitDecode (α := InstanceData) x = some ([a, b, c], t) := by
  constructor
  · intro h
    unfold decode at h
    obtain ⟨⟨p, q⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨fs, hf, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨aa, bb, cc⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
    have ht : aa = a ∧ bb = b ∧ cc = c ∧ decodeNat q = t := by
      simpa only [Prod.mk.injEq] using h
    obtain ⟨ha, hb, hc, ht⟩ := ht
    subst a; subst b; subst c; subst t
    have hf' : FixedFrames.decode 3 p = some fs := hf
    have hlen := (FixedFrames.decode_iff.mp hf').1
    obtain ⟨pp, qq, rr, rfl⟩ := length_three fs hlen
    have hrows : bitDecode p = some [aa, bb, cc] := by
      rw [FixedFrames.bitDecode_of_frames hf']
      exact (rowsDecode_map _ _ _ _ _ _).mp hr
    have hq : bitDecode (α := Nat) q = some (decodeNat q) := rfl
    exact decode_pair_of_fields hu hrows hq
  · intro h
    obtain ⟨p, q, hx, hp, hq⟩ := decoded_pair_parts h
    change some (decodeNat q) = some t at hq
    have ht := Option.some.inj hq
    change (undelimitBlocks p).bind (List.mapM bitDecode) = _ at hp
    obtain ⟨fs, hblocks, hm⟩ := Option.bind_eq_some_iff.mp hp
    have hlen : fs.length = 3 := (mapM_length bitDecode hm).symm
    have hf : FixedFrames.decode 3 p = some fs :=
      FixedFrames.decode_iff.mpr ⟨hlen, blocks_decode_sound hblocks⟩
    obtain ⟨pp, qq, rr, rfl⟩ := length_three fs hlen
    have hr := (rowsDecode_map pp qq rr a b c).mpr hm
    simp [decode, hx, hf, hr, ht]

inductive K
  | outer (k : PairSplit.K) | thresholdBuffer | thresholdOut
  | row (i : Fin 3) (k : ListNatMachine.K)
  deriving DecidableEq

inductive Lab
  | outer (l : PairSplit.Lab) | frames (l : FixedFrames.Lab 3)
  | threshold (l : NormalizeMachine.Lab) | row (i : Fin 3) (l : ListNatMachine.Lab) | yes | no
  deriving DecidableEq

instance : Fintype K where
  elems := {K.thresholdBuffer, .thresholdOut} ∪ Finset.univ.image K.outer ∪
    Finset.univ.image (fun p : Fin 3 × ListNatMachine.K => K.row p.1 p.2)
  complete k := by cases k <;> simp

instance : Fintype Lab where
  elems := {Lab.yes, .no} ∪ Finset.univ.image Lab.outer ∪ Finset.univ.image Lab.frames ∪
    Finset.univ.image Lab.threshold ∪
    Finset.univ.image (fun p : Fin 3 × ListNatMachine.Lab => Lab.row p.1 p.2)
  complete l := by cases l <;> simp

abbrev Γ : K → Type := fun _ => Bool

def outerEmb : SEmb (fun _ : PairSplit.K => Bool) Γ :=
  ⟨K.outer, fun _ _ h => K.outer.inj h, fun _ => Equiv.refl _⟩

def framesPort : FixedFrames.K 3 → K
  | .input => .outer .left
  | .work => .outer .scratch
  | .slot i => .row i .input

def framesEmb : SEmb (fun _ : FixedFrames.K 3 => Bool) Γ where
  e := framesPort
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι _ := Equiv.refl _

def thresholdPort : NormalizeMachine.K → K
  | .input => .outer .input
  | .buffer => .thresholdBuffer
  | .output => .thresholdOut

def thresholdEmb : SEmb (fun _ : NormalizeMachine.K => Bool) Γ where
  e := thresholdPort
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι _ := Equiv.refl _

def rowEmb (i : Fin 3) : SEmb (fun _ : ListNatMachine.K => Bool) Γ :=
  ⟨K.row i, fun _ _ h => (K.row.inj h).2, fun _ => Equiv.refl _⟩

def outerLabel : PairSplit.Lab → Lab
  | .good => .frames (FixedFrames.entry 3 0)
  | .bad => .no
  | l => .outer l

def framesLabel : FixedFrames.Lab 3 → Lab
  | .yes => .threshold (.read none)
  | .no => .no
  | l => .frames l

def thresholdLabel : NormalizeMachine.Lab → Lab
  | .done => .row 0 .loop
  | l => .threshold l

def nextRow (i : Fin 3) : Lab :=
  if h : i.val + 1 < 3 then .row ⟨i.val + 1, h⟩ .loop else .yes

def rowLabel (i : Fin 3) : ListNatMachine.Lab → Lab
  | .good => nextRow i
  | .bad => .no
  | l => .row i l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .outer l => mapS outerEmb outerLabel (PairSplit.prog l)
  | .frames l => mapS framesEmb framesLabel (FixedFrames.prog l)
  | .threshold l => mapS thresholdEmb thresholdLabel (NormalizeMachine.prog l)
  | .row i l => mapS (rowEmb i) (rowLabel i) (ListNatMachine.prog l)
  | .yes | .no => .halt

private theorem embeds_outer : Embeds outerEmb outerLabel PairSplit.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_frames : Embeds framesEmb framesLabel FixedFrames.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_threshold : Embeds thresholdEmb thresholdLabel NormalizeMachine.prog prog
  := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_row (i : Fin 3) : Embeds (rowEmb i) (rowLabel i) ListNatMachine.prog prog
  := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

noncomputable abbrev component : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

def layout (threshold rawRows : Bits) (raw normalized : Slots) (out : Bits) : K → Bits
  | .outer k => PairSplit.st threshold rawRows [] k
  | .thresholdBuffer => []
  | .thresholdOut => out
  | .row i k => ListNatMachine.st (raw i) [] (normalized i) (NormalizeMachine.st [] [] []) k

abbrev init (x : Bits) : K → Bits := layout x [] vacant vacant []

/- Canonical output, with all non-output stacks empty. Row `i` is at
`.row i .output` and the threshold is at `.thresholdOut`. -/
def output (a b c : List Nat) (t : Nat) : K → Bits :=
  layout [] [] vacant (slots (bitEncode a) (bitEncode b) (bitEncode c)) (encodeNat t)

private theorem split_run (x : Bits) (v : Bool) :
    ∃ w S, RunLe prog (x.length + 1) ⟨some (.outer .read), v, init x⟩
      ⟨some (if (undelimit x).isSome then .frames (FixedFrames.entry 3 0) else .no), w, S⟩ ∧
      ∀ p q, undelimit x = some (p, q) → S = layout q p vacant vacant [] := by
  obtain ⟨w, S, h, hframe, h₁⟩ := PairSplit.run_embedded outerEmb outerLabel embeds_outer x v
    (init x) (by intro k; exact (List.map_id _).symm)
  refine ⟨w, S, ?_, ?_⟩
  · cases hu : undelimit x <;> simpa [hu, outerLabel] using h
  · intro p q hpq
    have ha := h₁ p q hpq
    funext k
    cases k with
    | outer j => exact (ha j).trans (List.map_id _)
    | _ => exact hframe _ (by intro j e; cases e)

def frameSt (p : Bits) : FixedFrames.K 3 → Bits
  | .input => p
  | _ => []

private theorem frames_run (p q : Bits) (v : Bool) :
    ∃ w S, RunLe prog (3 * (p.length + 1) + 1)
      ⟨some (.frames (FixedFrames.entry 3 0)), v, layout q p vacant vacant []⟩
      ⟨some (if (FixedFrames.decode 3 p).isSome then .threshold (.read none) else .no), w, S⟩ ∧
      ∀ fs, FixedFrames.decode 3 p = some fs → S = layout q [] (fields fs) vacant [] := by
  obtain ⟨w, T, h, hout⟩ := FixedFrames.run 3 p v (frameSt p) rfl rfl (fun _ => rfl)
  obtain ⟨S, h', ha, hf⟩ := runLe_embed framesLabel embeds_frames h
    (S' := layout q p vacant vacant []) (by intro k; cases k <;> exact (List.map_id _).symm)
  have hstart : framesLabel (FixedFrames.entry 3 0) = .frames (FixedFrames.entry 3 0) := rfl
  rw [hstart] at h'
  refine ⟨w, S, ?_, ?_⟩
  · cases hd : FixedFrames.decode 3 p <;> simpa [hd, framesLabel] using h'
  · intro fs hfs
    obtain ⟨hin, hw, hs⟩ := hout fs hfs
    funext k
    cases k with
    | outer j =>
      cases j with
      | input => exact hf _ (by intro r e; cases r <;> cases e)
      | left => exact ((ha .input).trans (List.map_id _)).trans hin
      | scratch => exact ((ha .work).trans (List.map_id _)).trans hw
    | row i j =>
      cases j with
      | input =>
        have hh := (ha (.slot i)).trans (List.map_id _)
        change S (.row i .input) = T (.slot i) at hh
        change S (.row i .input) = fields fs i
        rw [hh, fields, hs i]
        rfl
      | _ => exact hf _ (by intro r e; cases r <;> cases e)
    | _ => exact hf _ (by intro r e; cases r <;> cases e)

private theorem threshold_run (q : Bits) (raw : Slots) (v : Bool) :
    ∃ w, RunLe prog (2 * q.length + 3)
      ⟨some (.threshold (.read none)), v, layout q [] raw vacant []⟩
      ⟨some (.row 0 .loop), w, layout [] [] raw vacant (encodeNat (decodeNat q))⟩ := by
  obtain ⟨w, h⟩ := normalizeNat_run_frame q [] v
  simp only [List.append_nil, normalizeNat_eq_encode_decode] at h
  obtain ⟨S, hr, ha, hf⟩ := runLe_embed thresholdLabel embeds_threshold h
    (S' := layout q [] raw vacant []) (by intro k; cases k <;> exact (List.map_id _).symm)
  have he : S = layout [] [] raw vacant (encodeNat (decodeNat q)) := by
    funext k
    cases k with
    | outer j =>
      cases j with
      | input => exact (ha .input).trans (List.map_id _)
      | _ => exact hf _ (by intro r e; cases r <;> cases e)
    | thresholdBuffer => exact (ha .buffer).trans (List.map_id _)
    | thresholdOut => exact (ha .output).trans (List.map_id _)
    | row i j => exact hf _ (by intro r e; cases r <;> cases e)
  exact ⟨w, he ▸ hr⟩

private theorem row_run (i : Fin 3) (raw normalized : Slots) (t : Bits) (v : Bool)
    (hz : normalized i = []) :
    ∃ w S, RunLe prog (11 * (raw i).length + 2)
      ⟨some (.row i .loop), v, layout [] [] raw normalized t⟩
      ⟨some (if (bitDecode (α := List Nat) (raw i)).isSome then nextRow i else .no), w, S⟩ ∧
      ∀ a : List Nat, bitDecode (raw i) = some a →
        S = layout [] [] (update raw i []) (update normalized i (bitEncode a)) t := by
  obtain ⟨w, S, h, hf, hout⟩ := ListNatMachine.run_embedded (rowEmb i) (rowLabel i)
    (embeds_row i) (raw i) v (layout [] [] raw normalized t)
    (by intro k; cases k <;> simp [rowEmb, layout, ListNatMachine.st, hz])
  refine ⟨w, S, ?_, ?_⟩
  · cases hd : bitDecode (α := List Nat) (raw i) <;> simpa [rowLabel, hd] using h
  · intro a ha
    have ho := hout a ha
    funext k
    cases k with
    | row j k =>
      by_cases he : j = i
      · subst j
        simpa [layout, rowEmb] using (ho k).trans (List.map_id _)
      · have hkeep := hf (.row j k) (by intro r e; exact he (K.row.inj e).1.symm)
        simpa [layout, update_of_ne he] using hkeep
    | _ => exact hf _ (by intro r e; cases e)

private theorem rows_run (p q r t : Bits) (v : Bool) :
    ∃ w S, RunLe prog (11 * (p.length + q.length + r.length) + 6)
      ⟨some (.row 0 .loop), v, layout [] [] (slots p q r) vacant t⟩
      ⟨some (if (rowsDecode (slots p q r)).isSome then .yes else .no), w, S⟩ ∧
      ∀ a b c, rowsDecode (slots p q r) = some (a, b, c) →
        S = layout [] [] vacant (slots (bitEncode a) (bitEncode b) (bitEncode c)) t := by
  have h0 : ∀ p q r, slots p q r 0 = p := fun _ _ _ => rfl
  have h1 : ∀ p q r, slots p q r 1 = q := fun _ _ _ => rfl
  have h2 : ∀ p q r, slots p q r 2 = r := fun _ _ _ => rfl
  have n0 : nextRow 0 = .row 1 .loop := rfl
  have n1 : nextRow 1 = .row 2 .loop := rfl
  have n2 : nextRow 2 = .yes := rfl
  obtain ⟨v₁, S₁, hA, hSA⟩ := row_run 0 (slots p q r) (slots [] [] []) t v rfl
  cases ha : bitDecode (α := List Nat) p with
  | none =>
    refine ⟨v₁, S₁, ?_, ?_⟩
    · have hb : 11 * (slots p q r 0).length + 2 ≤ 11 * (p.length + q.length + r.length) + 6 := by
        rw [h0]
        omega
      simpa [rowsDecode, h0, ha, slots_vacant] using hA.mono hb
    · intro a b c h; simp [rowsDecode, h0, ha] at h
  | some a =>
    have hSA' := hSA a (by simpa only [h0] using ha)
    simp only [h0, ha, Option.isSome_some, ite_true, n0, hSA', update_zero] at hA
    obtain ⟨v₂, S₂, hB, hSB⟩ := row_run 1 (slots [] q r) (slots (bitEncode a) [] []) t v₁ rfl
    cases hb : bitDecode (α := List Nat) q with
    | none =>
      simp only [h1, hb, Option.isSome_none, Bool.false_eq_true, ite_false] at hB
      refine ⟨v₂, S₂, ?_, ?_⟩
      · have hcost : (11 * p.length + 2) + (11 * q.length + 2) ≤
            11 * (p.length + q.length + r.length) + 6 := by omega
        have h := (hA.trans hB).mono hcost
        simpa [rowsDecode, h0, h1, ha, hb, slots_vacant] using h
      · intro a' b c h; simp [rowsDecode, h0, h1, ha, hb] at h
    | some b =>
      have hSB' := hSB b (by simpa only [h1] using hb)
      simp only [h1, hb, Option.isSome_some, ite_true, n1, hSB', update_one] at hB
      obtain ⟨v₃, S₃, hC, hSC⟩ :=
        row_run 2 (slots [] [] r) (slots (bitEncode a) (bitEncode b) []) t v₂ rfl
      have hABC := ((hA.trans hB).trans hC).mono
        (show (11 * p.length + 2) + (11 * q.length + 2) + (11 * (slots [] [] r 2).length + 2) ≤
           11 * (p.length + q.length + r.length) + 6 by rw [h2]; omega)
      refine ⟨v₃, S₃, ?_, ?_⟩
      · cases hc : bitDecode (α := List Nat) r <;>
          simpa [rowsDecode, h0, h1, h2, ha, hb, hc, n2, slots_vacant] using hABC
      · intro a' b' c hd
        have h : (bitDecode (α := List Nat) r).map (fun z => (a, b, z)) = some (a', b', c) := by
          simpa [rowsDecode, h0, h1, h2, ha, hb] using hd
        obtain ⟨z, hz, he⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id Prod.mk.inj
        have hh := hSC z (by simpa only [h2] using hz)
        simpa [update_two, slots_vacant] using hh

/- Total, linear bounded execution on arbitrary bytes. The decode comparison
with the canonical input type is `decode_eq_some_iff`. On success the exact
layout is `output`; after rejection no local stack contents are promised. -/
theorem run (x : Bits) (v : Bool) :
    ∃ w S, RunLe prog (17 * x.length + 14) ⟨some (.outer .read), v, init x⟩
      ⟨some (if (decode x).isSome then .yes else .no), w, S⟩ ∧
      ∀ a b c t, decode x = some (a, b, c, t) → S = output a b c t := by
  obtain ⟨v₁, S₁, hA, hSA⟩ := split_run x v
  cases hu : undelimit x with
  | none =>
    refine ⟨v₁, S₁, ?_, ?_⟩
    · simpa [hu, decode] using hA.mono (show x.length + 1 ≤ 17 * x.length + 14 by omega)
    · intro a b c t h; simp [decode, hu] at h
  | some pair =>
    obtain ⟨p, q⟩ := pair
    have hsplit := hSA p q hu
    simp only [hu, Option.isSome_some, ite_true, hsplit] at hA
    have hlen := congrArg List.length ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu)
    simp only [List.length_append, length_delimit] at hlen
    obtain ⟨v₂, S₂, hB, hSB⟩ := frames_run p q v₁
    cases hf : FixedFrames.decode 3 p with
    | none =>
      simp only [hf, Option.isSome_none, Bool.false_eq_true, ite_false] at hB
      refine ⟨v₂, S₂, ?_, ?_⟩
      · simpa [decode, hu, hf] using (hA.trans hB).mono (by omega :
          x.length + 1 + (3 * (p.length + 1) + 1) ≤ 17 * x.length + 14)
      · intro a b c t h; simp [decode, hu, hf] at h
    | some fs =>
      obtain ⟨hraw, hn⟩ := (FixedFrames.decode_iff.mp hf).symm
      obtain ⟨pp, qq, rr, rfl⟩ := length_three fs hn
      have hfields := hSB _ hf
      simp only [hf, Option.isSome_some, ite_true, hfields, fields_three] at hB
      have hsum : pp.length + qq.length + rr.length ≤ p.length := by
        have hh := congrArg List.length hraw
        simp [length_delimit] at hh
        omega
      obtain ⟨v₃, hC⟩ := threshold_run q (slots pp qq rr) v₂
      obtain ⟨v₄, S₄, hD, hout⟩ := rows_run pp qq rr (encodeNat (decodeNat q)) v₃
      have h := (((hA.trans hB).trans hC).trans hD).mono (by omega :
        x.length + 1 + (3 * (p.length + 1) + 1) + (2 * q.length + 3) +
          (11 * (pp.length + qq.length + rr.length) + 6) ≤ 17 * x.length + 14)
      refine ⟨v₄, S₄, ?_, ?_⟩
      · cases hr : rowsDecode (slots pp qq rr) with
        | none => simpa [decode, hu, hf, fields_three, hr] using h
        | some r => obtain ⟨u, v, w⟩ := r; simpa [decode, hu, hf, fields_three, hr] using h
      · intro a b c t hd
        have hh : (rowsDecode (slots pp qq rr)).map (fun (u, v, w) => (u, v, w, decodeNat q)) =
            some (a, b, c, t) := by simpa [decode, hu, hf, fields_three] using hd
        obtain ⟨⟨u, v, w⟩, hr, he⟩ := Option.map_eq_some_iff.mp hh
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp id (fun h =>
          Prod.mk.inj h |>.imp id Prod.mk.inj)
        exact hout _ _ _ hr

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.InstanceNormalize

end
