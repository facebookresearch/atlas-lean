/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsAudit

/-!
# Local checks for Robinson–Foulds distance

The exact bitstring language accepts precisely when a decoded input has two
simple edge lists, a consistent leaf table, and valid tree audits whose
projected-mask distance meets the signed threshold. This equivalence is
independent of the implementation or time bound of the machine checking them.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MetaMathlibExt BitstringEncoding

/-- **A simple explicit undirected edge list.**
The explicit edge list has valid distinct endpoints and contains each undirected edge
exactly once.

Source: introduced here. -/
def SimpleEdgeList (t : TreeCode) : Prop :=
  t.2.Nodup ∧ ∀ e ∈ t.2, e.1 < t.1.length ∧ e.2 < t.1.length ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ t.2

/-- **Certificate for the original RF threshold language.**
A leaf table and two audits encode a witness for the distance test.

Source: introduced here. -/
structure DistanceAudit (t s : TreeCode) where
  left : TreeAudit t
  right : TreeAudit s
  rows : List ℕ

/-- **Local checks for an RF distance witness.** The ranks and masks certify connectedness
and the split sides. The leaf table compares labels only on matched pairs; no separate
multiplicity count over all natural labels is needed.

Source: derived here. -/
def DistanceAudit.Valid {t s : TreeCode} (a : DistanceAudit t s) (d : ℤ) : Prop :=
  SimpleEdgeList t ∧ SimpleEdgeList s ∧ a.left.Valid ∧ a.right.Valid ∧
    IsLeafMatch t s a.rows ∧ (maskDistance a.left a.right a.rows : ℤ) ≤ d

/-- **The original distance test is equivalent to a valid certificate.**
The original decision predicate is equivalent to the existence of a witness meeting the
local rank, edge-mask and leaf-table checks.

Source: derived here. -/
theorem exists_valid_distanceAudit_iff (t s : TreeCode) (d : ℤ) :
    (∃ audit : DistanceAudit t s, audit.Valid d) ↔
      WellFormed t ∧ WellFormed s ∧ MatchingMultiplicities t s ∧ DistanceAtMost t s d := by
  constructor
  · rintro ⟨audit, ht, hs, hL, hR, hmatch, hdist⟩
    obtain ⟨e, he, hrows⟩ := hmatch.exists_equiv
    have hd := maskDistance_eq_ordinaryRF audit.left audit.right hL hR audit.rows e hrows
    have ht' : WellFormed t := ⟨ht.1, ht.2, hL.1.isTree⟩
    have hs' : WellFormed s := ⟨hs.1, hs.2, hR.1.isTree⟩
    exact ⟨ht', hs', he.matchingMultiplicities, e, he, by rwa [hd] at hdist⟩
  · rintro ⟨ht, hs, _, e, he, heDist⟩
    obtain ⟨left, hL⟩ := exists_valid_treeAudit ht.2.2
    obtain ⟨right, hR⟩ := exists_valid_treeAudit hs.2.2
    obtain ⟨rows, hmatch, hrows, _⟩ := exists_boundedLeafTable
      (x := bitEncode (α := Instance) (t, s, (false, 0))) (bitDecode_bitEncode _) e he
    refine ⟨⟨left, right, rows⟩, ⟨ht.1, ht.2.1⟩, ⟨hs.1, hs.2.1⟩, hL, hR, hmatch, ?_⟩
    change (maskDistance left right rows : ℤ) ≤ d
    rwa [maskDistance_eq_ordinaryRF left right hL hR rows e hrows]

/-- **The original bitstring language is exactly the valid audit language.**
For every raw bitstring, a valid certificate exists exactly when the original RF language
accepts. A bitstring rejected by the decoder has no certificate.

Source: derived here. -/
theorem mulTreeRFDec_iff_distanceAudit (x : List Bool) :
    mulTreeRFDec x = true ↔
      ∃ i : Instance, bitDecode x = some i ∧
        ∃ audit : DistanceAudit i.1 i.2.1, audit.Valid (threshold i) := by
  cases hx : bitDecode (α := Instance) x with
  | none => simp [mulTreeRFDec, hx]
  | some i =>
    simp only [mulTreeRFDec, hx, decide_eq_true_eq, Option.some.injEq]
    constructor
    · intro hv
      exact ⟨i, rfl, (exists_valid_distanceAudit_iff i.1 i.2.1 (threshold i)).mpr hv⟩
    · rintro ⟨_, rfl, audit, hv⟩
      exact (exists_valid_distanceAudit_iff i.1 i.2.1 (threshold i)).mp ⟨audit, hv⟩

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
