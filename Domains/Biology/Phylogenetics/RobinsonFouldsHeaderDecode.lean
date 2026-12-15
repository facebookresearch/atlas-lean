/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackHeaders
public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnpackLayout
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Relate the actual raw header layout to the original nested codecs

The fixed header program extracts raw payloads without first determining
whether their internal lists are valid. This module ties its layout to the
original raw products, so the later exact decoders see the same fields.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords

/-- **The fixed raw header fields in the actual verifier layout.** No field's payload has
been normalized or validated here.

Source: derived here. -/
structure RFHeaderPayloads where
  magnitude : List Bool
  leafRows : List Bool
  leftEdges : List Bool
  rightEdges : List Bool
  sign : List Bool
  leftLabels : List Bool
  rightLabels : List Bool
  leftMasks : List Bool
  rightMasks : List Bool
  leftRoot : List Bool
  leftRanks : List Bool
  leftParents : List Bool
  rightRoot : List Bool
  rightRanks : List Bool
  rightParents : List Bool

-- Raw record types keep the product payloads separate from their typed interpretations.
abbrev RFWord := List Bool
abbrev RFTreeFields := RFWord × RFWord
abbrev RFInstanceFields := RFTreeFields × RFTreeFields × RFWord × RFWord
abbrev RFAuditFields := RFWord × RFWord × RFWord × RFWord
abbrev RFWitnessFields := RFAuditFields × RFAuditFields × RFWord

-- Parse only the fixed nested product frames, leaving opaque raw fields.
def parseRFInstanceFields (x : RFWord) : Option RFInstanceFields :=
  (undelimit x).bind fun (t, x₁) =>
  (undelimit x₁).bind fun (s, x₂) =>
  (undelimit x₂).bind fun (sign, magnitude) =>
  (undelimit t).bind fun l => (undelimit s).map fun r => (l, r, sign, magnitude)

def parseRFAuditFields (x : RFWord) : Option RFAuditFields :=
  (undelimit x).bind fun (root, x₁) =>
  (undelimit x₁).bind fun (ranks, x₂) =>
  (undelimit x₂).map fun (parents, masks) => (root, ranks, parents, masks)

def parseRFWitnessFields (w : RFWord) : Option RFWitnessFields :=
  (undelimit w).bind fun (l, w₁) =>
  (undelimit w₁).bind fun (r, rows) =>
  (parseRFAuditFields l).bind fun a => (parseRFAuditFields r).map fun b => (a, b, rows)

def makeRFHeaderPayloads (i : RFInstanceFields) (w : RFWitnessFields) : RFHeaderPayloads :=
  ⟨i.2.2.2, w.2.2, i.1.2, i.2.1.2, i.2.2.1, i.1.1, i.2.1.1, w.1.2.2.2, w.2.1.2.2.2,
    w.1.1, w.1.2.1, w.1.2.2.1, w.2.1.1, w.2.1.2.1, w.2.1.2.2.1⟩

/-- **Extract exactly the leading raw frames of the original nested products.**

Source: derived here. -/
def parseRFHeaderPayloads (x w : List Bool) : Option RFHeaderPayloads :=
  (parseRFInstanceFields x).bind fun i =>
    (parseRFWitnessFields w).map (makeRFHeaderPayloads i)

-- The exact local store after the successful header extraction.
def RFHeaderPayloads.localStore (a : RFHeaderPayloads) : Store (Fin 16) :=
  ![a.magnitude, a.leafRows, a.leftEdges, a.rightEdges, a.sign, a.leftLabels, a.rightLabels,
    a.leftMasks, a.rightMasks, a.leftRoot, a.leftRanks, a.leftParents, a.rightRoot,
    a.rightRanks, a.rightParents, []]

-- The unprocessed instance and witness in the two initial header slots.
def rfLocalInput (x w : List Bool) : Store (Fin 16) :=
  update (update (fun _ => []) 0 x) 1 w

private theorem opt_bind_assoc {α β γ : Type} (a : Option α) (f : α → Option β)
    (g : β → Option γ) : (a.bind f).bind g = a.bind (fun i => (f i).bind g) := by
  cases a <;> rfl

private theorem opt_map_bind {α β γ : Type} (a : Option α) (f : α → Option β)
    (g : β → γ) : (a.bind f).map g = a.bind (fun i => (f i).map g) := by
  cases a <;> rfl

private theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

private theorem opt_bind_congr {α β : Type} (a : Option α) {f g : α → Option β}
    (h : ∀ a, f a = g a) : a.bind f = a.bind g := congrArg (a.bind ·) (funext h)

macro "rfUnpackSimp" : tactic =>
  `(tactic| simp [rfHeaderLayout, rfLocalInput, unpackFieldsSpec, splitFieldsSpec,
    parseRFHeaderPayloads, parseRFInstanceFields, parseRFWitnessFields, parseRFAuditFields,
    makeRFHeaderPayloads, Option.bind, Option.map, setTwo, Function.update_apply, *])

/-- **The local field schedule extracts exactly those raw products.**

Source: derived here. -/
theorem rfLocalHeader_eq (x w : List Bool) :
    unpackFieldsSpec rfHeaderLayout (rfLocalInput x w) =
      (parseRFHeaderPayloads x w).map RFHeaderPayloads.localStore := by
  rcases h₀ : undelimit x with _ | ⟨t, x₁⟩
  · rfUnpackSimp
  rcases h₁ : undelimit x₁ with _ | ⟨s, x₂⟩
  · rfUnpackSimp
  rcases h₂ : undelimit x₂ with _ | ⟨sign, magnitude⟩
  · rfUnpackSimp
  rcases h₃ : undelimit t with _ | ⟨tl, te⟩
  · rfUnpackSimp
  rcases h₄ : undelimit s with _ | ⟨sl, se⟩
  · rfUnpackSimp
  rcases h₅ : undelimit w with _ | ⟨a, w₁⟩
  · rfUnpackSimp
  rcases h₆ : undelimit w₁ with _ | ⟨b, rows⟩
  · rfUnpackSimp
  rcases h₇ : undelimit a with _ | ⟨a₀, a₁⟩
  · rfUnpackSimp
  rcases h₈ : undelimit a₁ with _ | ⟨a₂, a₃⟩
  · rfUnpackSimp
  rcases h₉ : undelimit a₃ with _ | ⟨a₄, a₅⟩
  · rfUnpackSimp
  rcases h₁₀ : undelimit b with _ | ⟨b₀, b₁⟩
  · rfUnpackSimp
  rcases h₁₁ : undelimit b₁ with _ | ⟨b₂, b₃⟩
  · rfUnpackSimp
  rcases h₁₂ : undelimit b₃ with _ | ⟨b₄, b₅⟩
  · rfUnpackSimp
  rfUnpackSimp
  funext i
  fin_cases i <;> rfl

def decodeRFTreeFields (p : RFTreeFields) : Option TreeCode :=
  (bitDecode (α := List ℕ) p.1).bind fun labels =>
    (bitDecode (α := List (ℕ × ℕ)) p.2).map fun edges => (labels, edges)

def decodeRFInstanceFields (p : RFInstanceFields) : Option Instance :=
  (decodeRFTreeFields p.1).bind fun t =>
    (decodeRFTreeFields p.2.1).bind fun s =>
      (bitDecode (α := Bool) p.2.2.1).map fun b => (t, s, b, decodeNat p.2.2.2)

def decodeRFAuditFields (p : RFAuditFields) : Option RawTreeAudit :=
  (bitDecode (α := List ℕ) p.2.1).bind fun ranks =>
    (bitDecode (α := List ℕ) p.2.2.1).bind fun parents =>
      (bitDecode (α := List ℕ) p.2.2.2).map fun masks => (decodeNat p.1, ranks, parents, masks)

def decodeRFWitnessFields (p : RFWitnessFields) : Option RawDistanceAudit :=
  (decodeRFAuditFields p.1).bind fun a =>
    (decodeRFAuditFields p.2.1).bind fun b =>
      (bitDecode (α := List ℕ) p.2.2).map fun rows => (a, b, rows)

-- The exact original typed decoders applied to the raw fields.
def RFHeaderPayloads.decode (p : RFHeaderPayloads) : Option (Instance × RawDistanceAudit) :=
  (decodeRFInstanceFields ((p.leftLabels, p.leftEdges), (p.rightLabels, p.rightEdges),
    p.sign, p.magnitude)).bind fun i =>
    (decodeRFWitnessFields ((p.leftRoot, p.leftRanks, p.leftParents, p.leftMasks),
      (p.rightRoot, p.rightRanks, p.rightParents, p.rightMasks), p.leafRows)).map fun w => (i, w)

private theorem bitDecode_pair_fields {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) : bitDecode (α := α × β) x =
      (undelimit x).bind (fun (l, r) => (bitDecode (α := α) l).bind fun a =>
        (bitDecode (α := β) r).map (fun b => (a, b))) := by
  change (match undelimit x with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  cases h : undelimit x with
  | none => rfl
  | some pr =>
    obtain ⟨p, r⟩ := pr
    cases h₁ : bitDecode (α := α) p <;> cases h₂ : bitDecode (α := β) r <;>
      simp only [h₁, h₂, Option.bind, Option.map]

private theorem opt_bind_const_none {α β : Type} (a : Option α) :
    a.bind (fun _ => (none : Option β)) = none := by cases a <;> rfl

private theorem bitDecode_raw_nat (x : List Bool) :
    bitDecode (α := ℕ) x = some (decodeNat x) := rfl

private theorem opt_map_as_bind {α β : Type} (a : Option α) (f : α → β) :
    a.map f = a.bind (fun x => some (f x)) := by cases a <;> rfl

private theorem bitDecode_tree_fields (x : List Bool) :
    bitDecode (α := TreeCode) x = (undelimit x).bind fun (l, e) =>
      (bitDecode (α := List ℕ) l).bind fun a =>
      (bitDecode (α := List (ℕ × ℕ)) e).map fun b => (a, b) :=
  bitDecode_pair_fields x

private theorem bitDecode_instance_fields (x : List Bool) :
    bitDecode (α := Instance) x = (undelimit x).bind fun (l, r) =>
      (bitDecode (α := TreeCode) l).bind fun t =>
      (undelimit r).bind fun (s, r) =>
      (bitDecode (α := TreeCode) s).bind fun u =>
      (undelimit r).bind fun (sgn, mag) =>
      (bitDecode (α := Bool) sgn).map fun b => (t, u, b, decodeNat mag) := by
  rw [show bitDecode (α := Instance) x = _ from
    bitDecode_pair_fields (α := TreeCode) (β := TreeCode × Bool × ℕ) x]
  apply opt_bind_congr
  rintro ⟨p, r⟩
  apply opt_bind_congr
  intro t
  rw [bitDecode_pair_fields (α := TreeCode) (β := Bool × ℕ) r, opt_map_bind]
  apply opt_bind_congr
  rintro ⟨q, r⟩
  rw [opt_map_bind]
  apply opt_bind_congr
  intro u
  rw [bitDecode_pair_fields (α := Bool) (β := ℕ) r, opt_map_bind, opt_map_bind]
  apply opt_bind_congr
  rintro ⟨sgn, mag⟩
  dsimp only
  rw [opt_map_bind, opt_map_bind, bitDecode_raw_nat]
  cases bitDecode (α := Bool) sgn <;> rfl

private theorem bitDecode_audit_fields (x : List Bool) :
    bitDecode (α := RawTreeAudit) x = (undelimit x).bind fun (root, r) =>
      (undelimit r).bind fun (ranks, s) =>
      (bitDecode (α := List ℕ) ranks).bind fun a =>
      (undelimit s).bind fun (parents, masks) =>
      (bitDecode (α := List ℕ) parents).bind fun b =>
      (bitDecode (α := List ℕ) masks).map fun c => (decodeNat root, a, b, c) := by
  rw [show bitDecode (α := RawTreeAudit) x = _ from
    bitDecode_pair_fields (α := ℕ) (β := List ℕ × List ℕ × List ℕ) x]
  apply opt_bind_congr
  rintro ⟨root, r⟩
  dsimp only
  rw [bitDecode_raw_nat, opt_bind_some]
  rw [bitDecode_pair_fields (α := List ℕ) (β := List ℕ × List ℕ) r, opt_map_bind]
  apply opt_bind_congr
  rintro ⟨ranks, s⟩
  rw [opt_map_bind]
  apply opt_bind_congr
  intro a
  rw [bitDecode_pair_fields (α := List ℕ) (β := List ℕ) s, opt_map_bind, opt_map_bind]
  apply opt_bind_congr
  rintro ⟨parents, masks⟩
  rw [opt_map_bind, opt_map_bind]
  apply opt_bind_congr
  intro b
  cases bitDecode (α := List ℕ) masks <;> rfl

private theorem bitDecode_witness_fields (w : List Bool) :
    bitDecode (α := RawDistanceAudit) w = (undelimit w).bind fun (a, r) =>
      (bitDecode (α := RawTreeAudit) a).bind fun t =>
      (undelimit r).bind fun (b, rows) =>
      (bitDecode (α := RawTreeAudit) b).bind fun s =>
      (bitDecode (α := List ℕ) rows).map fun l => (t, s, l) := by
  rw [show bitDecode (α := RawDistanceAudit) w = _ from
    bitDecode_pair_fields (α := RawTreeAudit) (β := RawTreeAudit × List ℕ) w]
  apply opt_bind_congr
  rintro ⟨a, r⟩
  apply opt_bind_congr
  intro t
  rw [bitDecode_pair_fields (α := RawTreeAudit) (β := List ℕ) r, opt_map_bind]
  apply opt_bind_congr
  rintro ⟨b, rows⟩
  rw [opt_map_bind]
  apply opt_bind_congr
  intro s
  cases bitDecode (α := List ℕ) rows <;> rfl

private theorem opt_bind_flip {α β γ : Type} (a : Option α) (b : Option β)
    (f : α → β → Option γ) :
    (a.bind fun x => b.bind (f x)) = (b.bind fun y => a.bind fun x => f x y) := by
  cases a <;> cases b <;> rfl

private theorem opt_bind_two_before {α β γ δ : Type} (a : Option α) (b : Option β)
    (c : Option γ) (f : α → β → γ → Option δ) :
    (a.bind fun x => b.bind fun y => c.bind (f x y)) =
      (c.bind fun z => a.bind fun x => b.bind fun y => f x y z) := by
  cases a <;> cases b <;> cases c <;> rfl

-- Independent failures can be checked before decoding either result.
private theorem opt_join {α β γ δ ε ζ : Type} (a : Option α) (b : Option β)
    (pack : α → β → γ) (f : γ → Option ζ) (l : α → Option δ) (r : β → Option ε)
    (finish : δ → ε → Option ζ)
    (h : ∀ x y, f (pack x y) = (l x).bind fun u => (r y).bind (finish u)) :
    ((a.bind fun x => b.map (pack x)).bind f) =
      ((a.bind l).bind fun u => (b.bind r).bind (finish u)) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none =>
      change none = (l x).bind (fun _ => none)
      exact (opt_bind_const_none (l x)).symm
    | some y => exact h x y

private theorem parseRFInstanceFields_decode (x : RFWord) :
    (parseRFInstanceFields x).bind decodeRFInstanceFields = bitDecode (α := Instance) x := by
  rw [parseRFInstanceFields, bitDecode_instance_fields, opt_bind_assoc]
  apply opt_bind_congr
  rintro ⟨t, x₁⟩
  dsimp only
  rw [opt_bind_assoc, opt_bind_flip (bitDecode (α := TreeCode) t) (undelimit x₁)]
  apply opt_bind_congr
  rintro ⟨s, x₂⟩
  dsimp only
  rw [opt_bind_assoc, opt_bind_two_before (bitDecode (α := TreeCode) t)
    (bitDecode (α := TreeCode) s) (undelimit x₂)]
  apply opt_bind_congr
  rintro ⟨sign, mag⟩
  dsimp only
  rw [bitDecode_tree_fields t, bitDecode_tree_fields s]
  exact opt_join _ _ (fun l r => (l, r, sign, mag)) decodeRFInstanceFields
    decodeRFTreeFields decodeRFTreeFields
    (fun t s => (bitDecode (α := Bool) sign).map fun b => (t, s, b, decodeNat mag))
    (fun _ _ => rfl)

private theorem parseRFAuditFields_decode (x : RFWord) :
    (parseRFAuditFields x).bind decodeRFAuditFields = bitDecode (α := RawTreeAudit) x := by
  rw [parseRFAuditFields, bitDecode_audit_fields, opt_bind_assoc]
  apply opt_bind_congr
  rintro ⟨root, x₁⟩
  dsimp only
  rw [opt_bind_assoc]
  apply opt_bind_congr
  rintro ⟨ranks, x₂⟩
  dsimp only
  rw [opt_bind_flip (bitDecode (α := List ℕ) ranks) (undelimit x₂)]
  cases undelimit x₂ with
  | none => rfl
  | some fr => cases fr; rfl

private theorem parseRFWitnessFields_decode (w : RFWord) :
    (parseRFWitnessFields w).bind decodeRFWitnessFields = bitDecode (α := RawDistanceAudit) w := by
  rw [parseRFWitnessFields, bitDecode_witness_fields, opt_bind_assoc]
  apply opt_bind_congr
  rintro ⟨a, w₁⟩
  dsimp only
  rw [opt_bind_assoc, opt_bind_flip (bitDecode (α := RawTreeAudit) a) (undelimit w₁)]
  apply opt_bind_congr
  rintro ⟨b, rows⟩
  dsimp only
  rw [← parseRFAuditFields_decode a, ← parseRFAuditFields_decode b]
  exact opt_join _ _ (fun l r => (l, r, rows)) decodeRFWitnessFields
    decodeRFAuditFields decodeRFAuditFields
    (fun a b => (bitDecode (α := List ℕ) rows).map fun l => (a, b, l)) (fun _ _ => rfl)

/-- **Unpacking and then decoding all fields is exactly the two original decoders.**

Source: derived here. -/
theorem parseRFHeaderPayloads_decode (x w : List Bool) :
    (parseRFHeaderPayloads x w).bind RFHeaderPayloads.decode =
      (bitDecode (α := Instance) x).bind (fun i =>
        (bitDecode (α := RawDistanceAudit) w).map (fun a => (i, a))) := by
  rw [← parseRFInstanceFields_decode x, ← parseRFWitnessFields_decode w]
  simp only [opt_map_as_bind]
  exact opt_join _ _ makeRFHeaderPayloads RFHeaderPayloads.decode
    decodeRFInstanceFields decodeRFWitnessFields (fun i w => some (i, w)) (fun _ _ => by
      simp only [RFHeaderPayloads.decode, makeRFHeaderPayloads, opt_map_as_bind])

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
