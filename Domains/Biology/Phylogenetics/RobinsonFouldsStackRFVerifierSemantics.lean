/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackHeaderRun
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRFLocalVerifier
public import Domains.Biology.Phylogenetics.RobinsonFouldsRawChecker

/-!
# Identify the full stack layout with the original raw certificate checker

The machine decodes one tree and its own audit at a time, while the original
codec decodes the whole instance and the whole witness separately. The
option identities below justify this reordering without changing any
successful field or the rejection of any malformed word.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords

variable {K : Type}

-- The outer products occupy the same initial sixteen slots of the full verifier.
def rfHeaderPhaseSlots (k : Fin 171 ↪ K) : Fin 16 ↪ K where
  toFun i := k (Fin.castLE (by decide : 16 ≤ 171) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 171 => j.val) (k.injective h))

private theorem opt_map_bind_rf {α β γ : Type} (o : Option α) (f : α → Option β)
    (g : β → γ) : (o.bind f).map g = o.bind (fun x => (f x).map g) := by
  cases o <;> rfl

-- The per-tree raw decoder groups the exact stock labels/edges and exact stock audit.
private theorem decodeOneTreeHeader_grouped (k : Fin 50 ↪ K) (S : Store K) :
    decodeOneTreeHeader k S =
      (decodeRFTreeFields (S (k 0), S (k 1))).bind fun t =>
        (decodeRFAuditFields (S (k 2), S (k 3), S (k 4), S (k 5))).map (fun a => (t, a)) := by
  unfold decodeOneTreeHeader decodeRFTreeFields decodeRFAuditFields
  cases hL : bitDecode (α := List ℕ) (S (k 0)) with
  | none => rfl
  | some ls =>
    cases hE : bitDecode (α := List (ℕ × ℕ)) (S (k 1)) with
    | none => rfl
    | some es =>
      let A := bitDecode (α := List ℕ) (S (k 3))
      let B := bitDecode (α := List ℕ) (S (k 4))
      let C := bitDecode (α := List ℕ) (S (k 5))
      let n := decodeNat (S (k 2))
      change (A.bind fun a => B.bind fun b => C.map fun c => ((ls, es), n, a, b, c)) =
        (A.bind fun a => B.bind fun b => C.map fun c => (n, a, b, c)).map (fun a => ((ls, es), a))
      simp only [opt_map_bind_rf, Option.map_map, Function.comp_def]

private theorem regroupDecodedRF (t s : Option TreeCode) (a b : Option RawTreeAudit)
    (sgn : Option Bool) (mag : ℕ) (rows : Option (List ℕ)) :
    ((t.bind fun l => s.bind fun r => sgn.map (fun sign => ((l, r, sign, mag) : Instance))).bind
      fun i => (a.bind fun l => b.bind fun r =>
        rows.map (fun v => ((l, r, v) : RawDistanceAudit))).map
        (fun d => (i, d))) =
      ((t.bind fun t' => a.map (fun a' => (t', a'))).bind fun (t', a') =>
        (s.bind fun s' => b.map (fun b' => (s', b'))).bind fun (s', b') =>
          sgn.bind fun sign => rows.map fun v => ((t', s', sign, mag), (a', b', v))) := by
  cases t <;> cases s <;> cases a <;> cases b <;> cases sgn <;> cases rows <;> rfl

-- The split machine layout decodes exactly the stock combined typed payload.
theorem rfUnpackedStore_decode (k : Fin 171 ↪ K) (p : RFHeaderPayloads) :
    let S := rfUnpackedStore (rfHeaderPhaseSlots k) p
    let q := rfTreePhaseSlots (rfLeafPhaseSlots k)
    p.decode =
      (decodeOneTreeHeader (rfLeftTreeSlots.trans q) S).bind fun (t, a) =>
        (decodeOneTreeHeader (rfRightTreeSlots.trans q) S).bind fun (s, b) =>
          (bitDecode (α := Bool) (S (k 4))).bind fun sign =>
            (bitDecode (α := List ℕ) (S (k 1))).map fun rows =>
              ((t, s, sign, decodeNat (S (k 0))), (a, b, rows)) := by
  let h := rfHeaderPhaseSlots k
  let q := rfTreePhaseSlots (rfLeafPhaseSlots k)
  let S := rfUnpackedStore h p
  let L := rfLeftTreeSlots.trans q
  let R := rfRightTreeSlots.trans q
  have atSlot (i : Fin 16) : S (h i) = p.localStore i := rfUnpackedStore_at h p i
  have hL : decodeOneTreeHeader L S =
      (decodeRFTreeFields (p.leftLabels, p.leftEdges)).bind fun t =>
        (decodeRFAuditFields (p.leftRoot, p.leftRanks, p.leftParents, p.leftMasks)).map
          (fun a => (t, a)) := by
    rw [decodeOneTreeHeader_grouped]
    change ((decodeRFTreeFields (S (h 5), S (h 2))).bind fun t =>
      (decodeRFAuditFields (S (h 9), S (h 10), S (h 11), S (h 7))).map (fun a => (t, a))) = _
    rw [atSlot 5, atSlot 2, atSlot 9, atSlot 10, atSlot 11, atSlot 7]
    rfl
  have hR : decodeOneTreeHeader R S =
      (decodeRFTreeFields (p.rightLabels, p.rightEdges)).bind fun t =>
        (decodeRFAuditFields (p.rightRoot, p.rightRanks, p.rightParents, p.rightMasks)).map
          (fun a => (t, a)) := by
    rw [decodeOneTreeHeader_grouped]
    change ((decodeRFTreeFields (S (h 6), S (h 3))).bind fun t =>
      (decodeRFAuditFields (S (h 12), S (h 13), S (h 14), S (h 8))).map (fun a => (t, a))) = _
    rw [atSlot 6, atSlot 3, atSlot 12, atSlot 13, atSlot 14, atSlot 8]
    rfl
  change p.decode = (decodeOneTreeHeader L S).bind fun (t, a) =>
      (decodeOneTreeHeader R S).bind fun (s, b) =>
        (bitDecode (α := Bool) (S (h 4))).bind fun sign =>
          (bitDecode (α := List ℕ) (S (h 1))).map fun rows =>
            ((t, s, sign, decodeNat (S (h 0))), (a, b, rows))
  rw [hL, hR, atSlot 4, atSlot 1, atSlot 0]
  exact regroupDecodedRF _ _ _ _ _ _ _

-- Interpret a fully decoded instance and witness exactly as the original raw checker.
def rfDecodedAuditCheck (z : Option (Instance × RawDistanceAudit)) : Bool :=
  match z with
  | none => false
  | some (i, d, e, rows) =>
    match decodeTreeAudit i.1 d, decodeTreeAudit i.2.1 e with
    | some a, some b => distanceAuditCheck (⟨a, b, rows⟩ : DistanceAudit i.1 i.2.1) (threshold i)
    | _, _ => false

private theorem rfValid_iff {t s : TreeCode} (a : TreeAudit t) (b : TreeAudit s)
    (rows : List ℕ) (sign : Bool) (mag : ℕ) :
    (⟨a, b, rows⟩ : DistanceAudit t s).Valid (threshold (t, s, sign, mag)) ↔
      (SimpleEdgeList t ∧ a.Valid) ∧ (SimpleEdgeList s ∧ b.Valid) ∧ IsLeafMatch t s rows ∧
        (maskDistance a b rows : ℤ) ≤ (if sign then -(mag : ℤ) else (mag : ℤ)) := by
  unfold DistanceAudit.Valid threshold
  tauto

/-- **The local verifier output on exact product payloads is the stock decoded checker.**

Source: derived here. -/
theorem rfLocalAuditResult_eq_decoded (k : Fin 171 ↪ K) (p : RFHeaderPayloads) :
    (rfLocalAuditResult k (rfUnpackedStore (rfHeaderPhaseSlots k) p)).getD false =
      rfDecodedAuditCheck p.decode := by
  classical
  let h := rfHeaderPhaseSlots k
  let S := rfUnpackedStore h p
  let q := rfTreePhaseSlots (rfLeafPhaseSlots k)
  let L := rfLeftTreeSlots.trans q
  let R := rfRightTreeSlots.trans q
  have hDecode := rfUnpackedStore_decode k p
  change p.decode = (decodeOneTreeHeader L S).bind fun (t, a) =>
      (decodeOneTreeHeader R S).bind fun (s, b) =>
        (bitDecode (α := Bool) (S (k 4))).bind fun sign =>
          (bitDecode (α := List ℕ) (S (k 1))).map fun rows =>
            ((t, s, sign, decodeNat (S (k 0))), (a, b, rows)) at hDecode
  rw [hDecode]
  change ((rfAcceptedTreeRecord L S).bind fun t => (rfAcceptedTreeRecord R S).bind fun s =>
    (bitDecode (α := List ℕ) (S (k 1))).bind fun rows =>
      if IsLeafMatch t.1 s.1 rows then
        (bitDecode (α := Bool) (S (k 4))).map fun sign =>
          decide ((maskDistance t.2.2 s.2.2 rows : ℤ) ≤
            if sign then -(decodeNat (S (k 0)) : ℤ) else (decodeNat (S (k 0)) : ℤ))
      else none).getD false = _
  unfold rfAcceptedTreeRecord
  cases hL : decodeOneTreeHeader L S with
  | none => rfl
  | some td =>
    obtain ⟨t, d⟩ := td
    cases hR : decodeOneTreeHeader R S with
    | none =>
      cases hA : decodeTreeAudit t d with
      | none => simp [*, rfDecodedAuditCheck, Option.bind, Option.getD]
      | some a =>
        by_cases ht : SimpleEdgeList t ∧ a.Valid <;>
          simp [*, rfDecodedAuditCheck, Option.bind, Option.getD]
    | some se =>
      obtain ⟨s, e⟩ := se
      cases hA : decodeTreeAudit t d with
      | none =>
        cases bitDecode (α := Bool) (S (k 4)) <;>
          cases bitDecode (α := List ℕ) (S (k 1)) <;>
          simp [*, rfDecodedAuditCheck, Option.bind, Option.map, Option.getD]
      | some a =>
        cases hB : decodeTreeAudit s e with
        | none =>
          by_cases ht : SimpleEdgeList t ∧ a.Valid <;>
            cases bitDecode (α := Bool) (S (k 4)) <;>
            cases bitDecode (α := List ℕ) (S (k 1)) <;>
            simp [*, rfDecodedAuditCheck, Option.bind, Option.map, Option.getD]
        | some b =>
          by_cases ht : SimpleEdgeList t ∧ a.Valid <;>
            by_cases hs : SimpleEdgeList s ∧ b.Valid <;>
            cases bitDecode (α := Bool) (S (k 4)) <;>
            cases bitDecode (α := List ℕ) (S (k 1)) <;>
            apply Bool.eq_iff_iff.mpr <;>
            simp [*, rfDecodedAuditCheck, Option.bind, Option.map, Option.getD, rfValid_iff]
          split_ifs <;> simp_all

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
