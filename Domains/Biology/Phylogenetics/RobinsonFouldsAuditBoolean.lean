/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit

/-!
# Finite scans for the RF certificate

The abstract audit is reduced to finite scans of the input edges, vertices,
and leaf indices. Bounds, signed thresholds, and malformed records are checked
as in the original language. This Boolean specification is separate from the
stack-machine proof of its running time.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open MetaMathlibExt BitstringEncoding

/-- **Check the explicit edge list.** Check bounds, no loops, and no repeated undirected edge.

Source: derived here. -/
def simpleEdgeListCheck (t : TreeCode) : Bool :=
  decide t.2.Nodup && t.2.all (fun p => decide (p.1 < t.1.length ∧ p.2 < t.1.length ∧
    p.1 ≠ p.2 ∧ (p.2, p.1) ∉ t.2))

@[simp] theorem simpleEdgeListCheck_true {t : TreeCode} :
    simpleEdgeListCheck t = true ↔ SimpleEdgeList t := by
  simp [simpleEdgeListCheck, SimpleEdgeList, List.all_eq_true]

/-- **Check a root and rank table.** Scan all vertices and compare each nonroot with its parent.

Source: derived here. -/
def treeShapeCheck (t : TreeCode) (a : TreeAudit t) : Bool :=
  (List.finRange t.1.length).all (fun v => decide (a.depth v < t.1.length)) &&
  (List.finRange t.1.length).all (fun v =>
    decide (v = a.root ∨ ((graph t).Adj v (a.parent v) ∧ a.depth (a.parent v) < a.depth v))) &&
  decide ((graph t).edgeFinset.card + 1 = t.1.length)

@[simp] theorem treeShapeCheck_true {t : TreeCode} {a : TreeAudit t} :
    treeShapeCheck t a = true ↔ IsTreeShape t a.root a.depth a.parent := by
  simp only [treeShapeCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨hdepth, hstep⟩, hedge⟩
    exact ⟨hdepth, fun v hv => (hstep v).resolve_left hv, hedge⟩
  · intro h
    refine ⟨⟨h.depth_bound, fun v => ?_⟩, h.edges⟩
    by_cases hv : v = a.root
    · exact Or.inl hv
    · exact Or.inr (h.parent_step v hv)

/-- **Check every oriented edge mask.** Only actual edges require masks. A mask must
separate its two endpoints and be constant on every other edge.

Source: derived here. -/
def edgeMasksCheck (t : TreeCode) (a : TreeAudit t) : Bool :=
  let V := List.finRange t.1.length
  V.all (fun u => V.all (fun v =>
    if (graph t).Adj u v then
      (!a.mask (u, v) u) && a.mask (u, v) v && V.all (fun j => V.all (fun k =>
        decide (¬ ((graph t).Adj j k ∧ s(j, k) ≠ s(u, v)) ∨ a.mask (u, v) j = a.mask (u, v) k)))
    else true))

private theorem maskLocal_iff {t : TreeCode} (a : TreeAudit t) (u v : Fin t.1.length) :
    ((!a.mask (u, v) u) && a.mask (u, v) v &&
      (List.finRange t.1.length).all (fun j => (List.finRange t.1.length).all (fun k =>
        decide (¬ ((graph t).Adj j k ∧ s(j, k) ≠ s(u, v)) ∨ a.mask (u, v) j = a.mask (u, v) k)))) =
          true ↔ EdgeSide (graph t) u v {w | a.mask (u, v) w = true} := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hf, ht⟩, hs⟩
    refine ⟨by simp [hf], ht, ?_⟩
    intro j k hjk hn
    change a.mask (u, v) j = true ↔ a.mask (u, v) k = true
    rw [(hs j k).resolve_left (not_not_intro ⟨hjk, hn⟩)]
  · intro h
    refine ⟨⟨?_, h.includes_end⟩, fun j k => ?_⟩
    · have hh := h.excludes_start
      change ¬ a.mask (u, v) u = true at hh
      cases hb : a.mask (u, v) u <;> simp_all
    · by_cases hx : (graph t).Adj j k ∧ s(j, k) ≠ s(u, v)
      · apply Or.inr
        have hh := h.other_edge hx.1 hx.2
        change (a.mask (u, v) j = true ↔ a.mask (u, v) k = true) at hh
        cases hj : a.mask (u, v) j <;> cases hk : a.mask (u, v) k <;> simp_all
      · exact Or.inl hx

@[simp] theorem edgeMasksCheck_true {t : TreeCode} {a : TreeAudit t} :
    edgeMasksCheck t a = true ↔
      ∀ e : Fin t.1.length × Fin t.1.length, (graph t).Adj e.1 e.2 →
        EdgeSide (graph t) e.1 e.2 {v | a.mask e v = true} := by
  simp only [edgeMasksCheck, List.all_eq_true, List.mem_finRange, true_implies, Prod.forall]
  constructor
  · intro h u v ha
    have h' := h u v
    rw [ite_eq_left ha] at h'
    exact (maskLocal_iff a u v).mp h'
  · intro h u v
    by_cases ha : (graph t).Adj u v
    · rw [ite_eq_left ha]
      exact (maskLocal_iff a u v).mpr (h u v ha)
    · rw [ite_eq_right ha]

/-- **Check a complete tree audit.** Both the rank table and the cut masks must pass.

Source: derived here. -/
def treeAuditCheck (t : TreeCode) (a : TreeAudit t) : Bool :=
  treeShapeCheck t a && edgeMasksCheck t a

@[simp] theorem treeAuditCheck_true {t : TreeCode} {a : TreeAudit t} :
    treeAuditCheck t a = true ↔ a.Valid := by
  simp [treeAuditCheck, TreeAudit.Valid]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
