/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeMasks
public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreeCertificate
public import Domains.Biology.Phylogenetics.RobinsonFouldsTreeWitness

/-!
# Soundness of a Robinson–Foulds distance certificate

A certificate contains a leaf-matching table and, for each tree, a rank table
and masks for oriented edge cuts. Once these data pass their local checks, the
symmetric difference of the projected masks gives the exact distance in the
original decision problem.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open scoped symmDiff

/-- **Root, rank, parent, and oriented edge masks.**
The root, parent and rank tables, and the Boolean masks indexed by directed vertex pairs.

Source: introduced here. -/
structure TreeAudit (t : TreeCode) where
  root : Fin t.1.length
  depth : Fin t.1.length → ℕ
  parent : Fin t.1.length → Fin t.1.length
  mask : (Fin t.1.length × Fin t.1.length) → Fin t.1.length → Bool

/-- **Validity of a tree audit.**
The root/rank data certify tree shape, and every directed edge has a certified side.

Source: introduced here. -/
def TreeAudit.Valid {t : TreeCode} (a : TreeAudit t) : Prop :=
  IsTreeShape t a.root a.depth a.parent ∧
    ∀ e : Fin t.1.length × Fin t.1.length, (graph t).Adj e.1 e.2 →
      EdgeSide (graph t) e.1 e.2 {v | a.mask e v = true}

/-- **Every original tree admits a valid audit.**
Every tree of the original input type has an audit.

Source: derived here. -/
theorem exists_valid_treeAudit {t : TreeCode} (ht : (graph t).IsTree) :
    ∃ a : TreeAudit t, a.Valid := by
  classical
  obtain ⟨root, depth, parent, hshape⟩ := exists_isTreeShape_of_isTree ht
  have h (e : Fin t.1.length × Fin t.1.length) : ∃ A : Set (Fin t.1.length),
      (graph t).Adj e.1 e.2 → EdgeSide (graph t) e.1 e.2 A := by
    by_cases he : (graph t).Adj e.1 e.2
    · obtain ⟨A, hA⟩ := exists_edgeSide_of_isTree ht he
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun ha => (he ha).elim⟩
  choose A hA using h
  let mask (e : Fin t.1.length × Fin t.1.length) (v : Fin t.1.length) := decide (v ∈ A e)
  refine ⟨⟨root, depth, parent, mask⟩, hshape, fun e he => ?_⟩
  have hm : {v | mask e v = true} = A e := by
    ext v
    simp [mask]
  change EdgeSide (graph t) e.1 e.2 {v | mask e v = true}
  rw [hm]
  exact hA e he

-- Read the target index of a matched leaf. The supplied root is a fallback for bad rows, which
-- the leaf-table validity test rejects before the distance is used.
def targetVertex {t s : TreeCode} (a : TreeAudit s) (rows : List ℕ) (l : Leaf t) :
    Fin s.1.length :=
  if h : rows.getD l.1.val 0 < s.1.length then ⟨rows.getD l.1.val 0, h⟩ else a.root

/-- **A valid original leaf row names the projected target vertex exactly.**

Source: derived here. -/
theorem targetVertex_eq {t s : TreeCode} (a : TreeAudit s) (rows : List ℕ)
    {l : Leaf t} {k : Leaf s} (h : LeafRow rows l k) : targetVertex a rows l = k.1 := by
  unfold LeafRow at h
  have hv : rows.getD l.1.val 0 = k.1.val := by
    simp [List.getD, h]
  unfold targetVertex
  have hr : rows.getD l.1.val 0 < s.1.length := by
    rw [hv]
    exact k.1.isLt
  rw [dite_eq_left hr]
  exact Fin.ext hv

/-- **Project edge masks onto a common leaf set.**
Project the certified masks onto a common set of designated leaves.

Source: introduced here. -/
def TreeAudit.leafSides {X : Type} [Fintype X] [DecidableEq X] {t : TreeCode}
    (a : TreeAudit t) (label : X → Fin t.1.length) : Finset (Finset X) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun e => (graph t).Adj e.1 e.2).image
    fun e => Finset.univ.filter fun x => a.mask e (label x) = true

/-- **Distance from the projected edge masks.**
The distance computed from the two projected mask tables.

Source: introduced here. -/
def maskDistance {t s : TreeCode} (a : TreeAudit t) (b : TreeAudit s) (rows : List ℕ) : ℕ :=
  (a.leafSides (fun l : Leaf t => l.1) ∆ b.leafSides (targetVertex b rows)).card / 2

/-- **The verified mask distance is ordinary RF distance.**
The mask distance equals the original ordinary RF distance whenever the tree audits and
leaf matching are correct.

Source: derived here. -/
theorem maskDistance_eq_ordinaryRF {t s : TreeCode} (a : TreeAudit t) (b : TreeAudit s)
    (ha : a.Valid) (hb : b.Valid) (rows : List ℕ) (e : Leaf t ≃ Leaf s)
    (he : ∀ l, LeafRow rows l (e l)) :
    maskDistance a b rows = ordinaryRF (graph t) (graph s) (fun l : Leaf t => l.1)
      (fun l : Leaf t => (e l).1) := by
  have hf : targetVertex b rows = fun l : Leaf t => (e l).1 :=
    funext fun l => targetVertex_eq b rows (he l)
  unfold maskDistance ordinaryRF TreeAudit.leafSides
  rw [splitSides_eq_verified_masks (graph t) ha.1.isTree.connected _ _ ha.2,
    splitSides_eq_verified_masks (graph s) hb.1.isTree.connected _ _ hb.2, hf]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
