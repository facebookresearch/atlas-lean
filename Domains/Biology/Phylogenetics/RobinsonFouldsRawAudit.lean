/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsAuditSpec
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Encoding an RF distance certificate

The rank and parent tables each have one entry per vertex; the Boolean edge
masks have one entry per ordered triple of vertices. The raw, framed witness
uses at most cubically many bits in the input length, and its decoded local
checks characterize acceptance. This file does not assert a verifier runtime.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

/-- **A flat record for a tree audit.**
Root index, rank word, parent word, and a flat table of mask bits encoded as 0 or 1.

Source: introduced here. -/
abbrev RawTreeAudit := ℕ × List ℕ × List ℕ × List ℕ

/-- **A flat witness record for two trees.**
The raw witness consists of two tree records and the leaf-matching table.

Source: introduced here. -/
abbrev RawDistanceAudit := RawTreeAudit × RawTreeAudit × List ℕ

-- Row-major indices of ordered triples in an `n × n × n` word.
def auditMaskIndex (n : ℕ) : (Fin n × Fin n) × Fin n ≃ Fin (n * n * n) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finProdFinEquiv

/-- **Serialize the verified tree audit.**
Serialize the tree audit in vertex order, and the masks in triple-index order.

Source: introduced here. -/
def encodeTreeAudit {t : TreeCode} (a : TreeAudit t) : RawTreeAudit :=
  (a.root.val, List.ofFn a.depth, List.ofFn fun v => (a.parent v).val,
    List.ofFn fun k =>
      let p := (auditMaskIndex t.1.length).symm k
      if a.mask p.1 p.2 then 1 else 0)

-- Read a parent vertex index, using the root if the supplied word is invalid.
def audParent {n : Nat} (root : Fin n) (parents : List Nat) (v : Fin n) : Fin n :=
  if h : parents.getD v.val 0 < n then ⟨parents.getD v.val 0, h⟩ else root

-- Read a bit in the flattened edge-mask table. A missing entry is read as false.
def audMask {n : Nat} (masks : List Nat) (e : Fin n × Fin n) (v : Fin n) : Bool :=
  masks.getD ((auditMaskIndex n) (e, v)).val 0 == 1

/-- **Decode the audit with the exact original defaults.**
Interpret a raw record. An invalid root rejects the record; the local checks decide
whether the decoded data constitute valid parent ranks and edge cuts.

Source: introduced here. -/
def decodeTreeAudit (t : TreeCode) (d : RawTreeAudit) : Option (TreeAudit t) :=
  if h : d.1 < t.1.length then
    let root : Fin t.1.length := ⟨d.1, h⟩
    some ⟨root, fun v => d.2.1.getD v.val 0, audParent root d.2.2.1, audMask d.2.2.2⟩
  else none

private theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (v : Fin n) (fallback : α) :
    (List.ofFn f).getD v.val fallback = f v := by
  simp [List.getD, v.isLt]

/-- **Serializing and decoding preserves the tree audit.**
A serialized audit decodes to its original data.

Source: derived here. -/
@[simp] theorem decodeTreeAudit_encodeTreeAudit {t : TreeCode} (a : TreeAudit t) :
    decodeTreeAudit t (encodeTreeAudit a) = some a := by
  have hp : audParent a.root (List.ofFn fun v => (a.parent v).val) = a.parent := by
    funext v
    unfold audParent
    have hv := getD_ofFn (fun u => (a.parent u).val) v 0
    have hbound : (List.ofFn fun u => (a.parent u).val).getD v.val 0 < t.1.length := by
      rw [hv]
      exact (a.parent v).isLt
    rw [dite_eq_left hbound]
    exact Fin.ext hv
  have hm : audMask (List.ofFn fun k =>
      let p := (auditMaskIndex t.1.length).symm k
      if a.mask p.1 p.2 then (1 : ℕ) else 0) = a.mask := by
    funext e v
    unfold audMask
    rw [getD_ofFn]
    simp only [Equiv.symm_apply_apply]
    cases a.mask e v <;> rfl
  have hd : (fun v => (List.ofFn a.depth).getD v.val 0) = a.depth :=
    funext fun v => getD_ofFn a.depth v 0
  unfold decodeTreeAudit encodeTreeAudit
  simp only [dite_eq_left a.root.isLt]
  change some (TreeAudit.mk a.root _ _ _) = some a
  rw [hd, hp, hm]

private theorem length_bitEncode_pair {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + (bitEncode b).length + 1 := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]
  omega

private theorem natEncode_length_le {v B : ℕ} (h : v < B) : (bitEncode v).length ≤ B := by
  have hb : B < 2 ^ B := by
    clear h
    induction B with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact h.trans hb

private theorem mono_square_cube {B : ℕ} (hB : 1 ≤ B) :
    B ≤ B ^ 3 ∧ B ^ 2 ≤ B ^ 3 := by
  have h₁ := Nat.pow_le_pow_right hB (show 1 ≤ 3 from by decide)
  have h₂ := Nat.pow_le_pow_right hB (show 2 ≤ 3 from by decide)
  exact ⟨by simpa only [pow_one] using h₁, h₂⟩

private theorem small_word_length_bound {B : ℕ} (hB : 1 ≤ B) : B * (2 * B + 1) ≤ 3 * B ^ 3 := by
  calc
    B * (2 * B + 1) ≤ B * (3 * B) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * B ^ 2 := by ring
    _ ≤ 3 * B ^ 3 := Nat.mul_le_mul_left _ (mono_square_cube hB).2

private theorem encodeTreeAudit_bound {t : TreeCode} (a : TreeAudit t) (ha : a.Valid)
    {B : ℕ} (hB : 1 ≤ B) (ht : t.1.length ≤ B) :
    (bitEncode (encodeTreeAudit a)).length ≤ 20 * B ^ 3 := by
  let masks : List Nat := List.ofFn fun k =>
    let p := (auditMaskIndex t.1.length).symm k
    if a.mask p.1 p.2 then 1 else 0
  have hr := natEncode_length_le (a.root.isLt.trans_le ht)
  have hd : (bitEncode (List.ofFn a.depth)).length ≤ 3 * B ^ 3 := by
    refine (bounded_nat_list_encode_length_le _ B (by simpa using ht) ?_).trans
      (small_word_length_bound hB)
    intro v hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact (ha.1.depth_bound k).trans_le ht
  have hp : (bitEncode (List.ofFn fun k => (a.parent k).val)).length ≤ 3 * B ^ 3 := by
    refine (bounded_nat_list_encode_length_le _ B (by simpa using ht) ?_).trans
      (small_word_length_bound hB)
    intro v hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    exact (a.parent k).isLt.trans_le ht
  have hm : (bitEncode masks).length ≤ 3 * B ^ 3 := by
    have h : ∀ v ∈ masks, v.size ≤ 1 := by
      intro v hv
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
      dsimp only
      split <;> decide
    have hm := list_nat_encode_length_le masks 1 h
    have hcount : masks.length ≤ B ^ 3 := by
      simp only [masks, List.length_ofFn, pow_succ, pow_zero, one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul ht ht) ht
    exact hm.trans (by omega)
  have hB' := (mono_square_cube hB).1
  change (bitEncode (a.root.val, List.ofFn a.depth,
    List.ofFn fun k => (a.parent k).val, masks)).length ≤ _
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair]
  omega

/-- **Decide a raw certificate by its exact specification.**
Decode both the input and the raw witness and evaluate the certificate specification.
The implementation of these checks with a polynomial-time machine is separate.

Source: introduced here. -/
noncomputable def auditCertificateCheck (x w : List Bool) : Bool := by
  classical
  exact match bitDecode (α := Instance) x, bitDecode (α := RawDistanceAudit) w with
  | some i, some (ra, rb, rows) =>
    match decodeTreeAudit i.1 ra, decodeTreeAudit i.2.1 rb with
    | some a, some b => decide ((⟨a, b, rows⟩ : DistanceAudit i.1 i.2.1).Valid (threshold i))
    | _, _ => false
  | _, _ => false

/-- **A successful raw audit implies RF acceptance.**
A true certificate test implies acceptance of the original bitstring input.

Source: derived here. -/
theorem auditCertificateCheck_sound {x w : List Bool} (h : auditCertificateCheck x w = true) :
    mulTreeRFDec x = true := by
  unfold auditCertificateCheck at h
  cases hx : bitDecode (α := Instance) x with
  | none => simp [hx] at h
  | some i =>
    cases hw : bitDecode (α := RawDistanceAudit) w with
    | none => simp [hx, hw] at h
    | some raw =>
      rcases raw with ⟨ra, rb, rows⟩
      cases ha : decodeTreeAudit i.1 ra <;> cases hb : decodeTreeAudit i.2.1 rb <;>
        simp only [hx, hw, ha, hb, decide_eq_true_eq, Bool.false_eq_true] at h
      exact (mulTreeRFDec_iff_distanceAudit x).mpr ⟨i, hx, _, h⟩

/-- **Accepted RF inputs have cubic-length raw audits.**
An accepted input has a successful raw certificate of cubic encoded length.

Source: derived here. -/
theorem auditCertificateCheck_complete {x : List Bool} (h : mulTreeRFDec x = true) :
    ∃ w : List Bool, w.length ≤ 90 * (x.length + 1) ^ 3 ∧ auditCertificateCheck x w = true := by
  obtain ⟨i, hi, cert, hc⟩ := (mulTreeRFDec_iff_distanceAudit x).mp h
  rcases i with ⟨t, s, d⟩
  obtain ⟨ht, hs⟩ := decodedTreeVertexBounds hi
  obtain ⟨e, he, hrows⟩ := hc.2.2.2.2.1.exists_equiv
  obtain ⟨rows, hm, hrow, hlen⟩ := exists_boundedLeafTable hi e he
  let a := cert.left
  let b := cert.right
  have hL : a.Valid := hc.2.2.1
  have hR : b.Valid := hc.2.2.2.1
  have hsame : maskDistance a b rows = maskDistance a b cert.rows :=
    (maskDistance_eq_ordinaryRF a b hL hR rows e hrow).trans
      (maskDistance_eq_ordinaryRF a b hL hR cert.rows e hrows).symm
  have hc' : (⟨a, b, rows⟩ : DistanceAudit t s).Valid (threshold (t, s, d)) :=
    ⟨hc.1, hc.2.1, hL, hR, hm, by rw [hsame]; exact hc.2.2.2.2.2⟩
  let raw : RawDistanceAudit := (encodeTreeAudit a, encodeTreeAudit b, rows)
  refine ⟨bitEncode raw, ?_, ?_⟩
  · let B := x.length + 1
    have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
    have ha := encodeTreeAudit_bound a hL hB (ht.trans (Nat.le_succ _))
    have hb := encodeTreeAudit_bound b hR hB (hs.trans (Nat.le_succ _))
    have hrows_bound : (bitEncode rows).length ≤ 3 * B ^ 3 :=
      hlen.trans (small_word_length_bound hB)
    have hC := (mono_square_cube hB).1
    change (bitEncode (encodeTreeAudit a, encodeTreeAudit b, rows)).length ≤ 90 * B ^ 3
    rw [length_bitEncode_pair (encodeTreeAudit a) (encodeTreeAudit b, rows),
      length_bitEncode_pair (encodeTreeAudit b) rows]
    omega
  · simp only [auditCertificateCheck, hi, bitDecode_bitEncode, raw,
      decodeTreeAudit_encodeTreeAudit, decide_eq_true_eq]
    exact hc'

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
