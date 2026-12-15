/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsAuditBoolean

/-!
# The Boolean RF certificate checker

The leaf checks enumerate the actual degree-one vertices, not the binary
values of labels. The two audit tables and signed distance comparison use the
same local specification as the original acceptance theorem.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MetaMathlibExt BitstringEncoding

/-- **Enumerate the leaf indices.** Enumerate vertices in order and retain those of degree one.

Source: derived here. -/
def leafVertices (t : TreeCode) : List (Leaf t) :=
  (List.finRange t.1.length).filterMap fun i =>
    if h : (graph t).degree i = 1 then some ⟨i, h⟩ else none

@[simp] theorem leafVertices_mem (t : TreeCode) (l : Leaf t) : l ∈ leafVertices t := by
  apply List.mem_filterMap.mpr
  refine ⟨l.1, List.mem_finRange _, ?_⟩
  rw [dite_eq_left l.2]

/-- **Check a leaf matching table.** Compare all candidate rows, retain label equality,
and require a total bijection on the two enumerated leaf lists.

Source: derived here. -/
def leafMatchCheck (t s : TreeCode) (rows : List ℕ) : Bool :=
  decide (rows.length = t.1.length) &&
  (leafVertices t).all (fun l =>
    (leafVertices s).any fun k =>
      decide (rows[l.1.val]? = some k.1.val ∧ leafLabel t l = leafLabel s k)) &&
  (leafVertices t).all (fun l => (leafVertices t).all fun l' =>
    decide (rows[l.1.val]? ≠ rows[l'.1.val]? ∨ l = l')) &&
  (leafVertices s).all (fun k => (leafVertices t).any fun l =>
    decide (rows[l.1.val]? = some k.1.val))

@[simp] theorem leafMatchCheck_true {t s : TreeCode} {rows : List ℕ} :
    leafMatchCheck t s rows = true ↔ IsLeafMatch t s rows := by
  simp only [leafMatchCheck, IsLeafMatch, LeafRow, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, leafVertices_mem, true_and, true_implies]
  constructor
  · rintro ⟨⟨⟨hlen, htot⟩, hinj⟩, hsurj⟩
    exact ⟨hlen, htot, fun l l' he => (hinj l l').resolve_left (not_not_intro he), hsurj⟩
  · rintro ⟨hlen, htot, hinj, hsurj⟩
    refine ⟨⟨⟨hlen, htot⟩, fun l l' => ?_⟩, hsurj⟩
    by_cases h : rows[l.1.val]? = rows[l'.1.val]?
    · exact Or.inr (hinj l l' h)
    · exact Or.inl h

/-- **Check all local certificate fields.** Use finite tree and leaf scans and compare the
projected-mask distance to the signed threshold.

Source: derived here. -/
def distanceAuditCheck {t s : TreeCode} (a : DistanceAudit t s) (d : ℤ) : Bool :=
  simpleEdgeListCheck t && simpleEdgeListCheck s && treeAuditCheck t a.left &&
    treeAuditCheck s a.right && leafMatchCheck t s a.rows &&
    decide ((maskDistance a.left a.right a.rows : ℤ) ≤ d)

@[simp] theorem distanceAuditCheck_true {t s : TreeCode} {a : DistanceAudit t s} {d : ℤ} :
    distanceAuditCheck a d = true ↔ a.Valid d := by
  simp only [distanceAuditCheck, DistanceAudit.Valid, Bool.and_eq_true, simpleEdgeListCheck_true,
    treeAuditCheck_true, leafMatchCheck_true, decide_eq_true_eq]
  tauto

/-- **Check raw RF input and witness words.** The existing decoder rejects malformed input.
Each accepted record is checked by the executable finite scans.

Source: derived here. -/
def rawAuditCheck (x w : List Bool) : Bool :=
  match bitDecode (α := Instance) x, bitDecode (α := RawDistanceAudit) w with
  | some i, some (ra, rb, rows) =>
    match decodeTreeAudit i.1 ra, decodeTreeAudit i.2.1 rb with
    | some a, some b => distanceAuditCheck (⟨a, b, rows⟩ : DistanceAudit i.1 i.2.1) (threshold i)
    | _, _ => false
  | _, _ => false

/-- **The executable finite checks match the certificate specification.** This identifies the
checker on every raw input and witness word; it is not a runtime bound.

Source: derived here. -/
theorem rawAuditCheck_eq_auditCertificateCheck (x w : List Bool) :
    rawAuditCheck x w = auditCertificateCheck x w := by
  classical
  unfold rawAuditCheck auditCertificateCheck
  cases hx : bitDecode (α := Instance) x with
  | none => rfl
  | some i =>
    cases hw : bitDecode (α := RawDistanceAudit) w with
    | none => rfl
    | some raw =>
      rcases raw with ⟨ra, rb, rows⟩
      cases ha : decodeTreeAudit i.1 ra <;> cases hb : decodeTreeAudit i.2.1 rb <;>
        simp only [ha, hb]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
        (distanceAuditCheck_true (a := ⟨_, _, rows⟩) (d := threshold i)))

/-- **NP membership given the canonical machine bound.** The witness-size and correctness
conditions are proved here. This lemma isolates the remaining actual machine-runtime proof.

Source: derived here. -/
theorem mem_NP_of_rawAuditCheck_polytime
    (h : MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun p : List Bool × List Bool => rawAuditCheck p.1 p.2)) :
    mulTreeRFDec ∈ Cslib.Complexity.NP := by
  let p : Polynomial ℕ := Polynomial.C 90 * (Polynomial.X + 1) ^ 3
  refine ⟨p, _, h, fun x => ?_⟩
  have hb : p.eval x.length = 90 * (x.length + 1) ^ 3 := by simp [p]
  constructor
  · intro hx
    obtain ⟨w, hw, hr⟩ := auditCertificateCheck_complete hx
    exact ⟨w, hb.symm ▸ hw, (rawAuditCheck_eq_auditCertificateCheck x w).trans hr⟩
  · rintro ⟨w, _, hw⟩
    exact auditCertificateCheck_sound ((rawAuditCheck_eq_auditCertificateCheck x w).symm.trans hw)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
