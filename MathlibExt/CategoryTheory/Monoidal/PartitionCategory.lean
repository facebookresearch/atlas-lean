/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Categories of two-row partitions

A diagram partitions a row of upper points together with a row of lower points. Horizontal
juxtaposition keeps the two sets of blocks separate. Vertical composition identifies the
middle rows, closes under connectivity, and then forgets the middle row altogether: an isolated
middle component contributes no factor.

Source: N. Faroß and S. Volz, *Algorithmic problems in categories of partitions*, ISSAC 2025,
§2, Definitions 2.1, 2.4–2.6 and 2.10, DOI: 10.1145/3747199.3747543.
-/

@[expose] public section

namespace PartitionDiagram

/-- A partition with `k` upper and `l` lower points. Two endpoints lie in the same block
precisely when they are equivalent in the setoid. The two row sizes are part of the type. -/
abbrev Diagram (k l : ℕ) := Setoid (Fin k ⊕ Fin l)

variable {k l m k' l' : ℕ}

/-- Number the upper points first and the lower points second to recover the usual partition
of a single finite set. Its parts are the equivalence classes of the diagram. -/
noncomputable def blocks (p : Diagram k l) : Finpartition (Finset.univ : Finset (Fin (k + l))) := by
  classical
  exact Finpartition.ofSetoid (p.comap finSumFinEquiv.symm)

/-- Two numbered points lie in the same block exactly when the diagram connects them. -/
theorem mem_block_iff (p : Diagram k l) (i j : Fin (k + l)) :
    j ∈ (blocks p).part i ↔ p (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- The identity string joins the single upper point to the single lower point. -/
@[instance_reducible] def identityString : Diagram 1 1 := ⊤

/-- The pair partition joins the two lower points and has no upper points. -/
@[instance_reducible] def pair : Diagram 0 2 := ⊤

/-- Reflection across a horizontal line interchanges the two rows. -/
@[instance_reducible] def reflect (p : Diagram k l) : Diagram l k := p.comap Sum.swap

@[simp] theorem reflect_reflect (p : Diagram k l) : reflect (reflect p) = p := by
  ext a b
  cases a <;> cases b <;> rfl

/-- Horizontal juxtaposition: first the points of `p`, then those of `q`, in each row.
The sum of the block labels prevents blocks in different diagrams from becoming joined. -/
@[instance_reducible] def tensor (p : Diagram k l) (q : Diagram k' l') :
    Diagram (k + k') (l + l') :=
  let block : Fin (k + k') ⊕ Fin (l + l') → Quotient p ⊕ Quotient q
    | .inl i => (finSumFinEquiv.symm i).elim (fun x ↦ .inl (Quotient.mk p (.inl x)))
        (fun x ↦ .inr (Quotient.mk q (.inl x)))
    | .inr i => (finSumFinEquiv.symm i).elim (fun y ↦ .inl (Quotient.mk p (.inr y)))
        (fun y ↦ .inr (Quotient.mk q (.inr y)))
  Setoid.ker block

/-- Vertical composition, with `q` above `p`. The join of the two image setoids is the least
equivalence relation containing their connections on the glued three rows. Its restriction
to the outside points discards precisely the blocks confined to the middle row. -/
@[instance_reducible] def compose (p : Diagram l m) (q : Diagram k l) : Diagram k m :=
  let upperMiddle : Fin k ⊕ Fin l → Fin k ⊕ (Fin l ⊕ Fin m) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let middleLower : Fin l ⊕ Fin m → Fin k ⊕ (Fin l ⊕ Fin m) := Sum.inr
  let outside : Fin k ⊕ Fin m → Fin k ⊕ (Fin l ⊕ Fin m) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  ((q.map upperMiddle) ⊔ (p.map middleLower)).comap outside

/-- Connections in the two diagrams that meet at a middle point survive composition. -/
theorem compose_through {p : Diagram l m} {q : Diagram k l} (a : Fin k) (b : Fin l) (c : Fin m)
    (hq : q (.inl a) (.inr b)) (hp : p (.inl b) (.inr c)) :
    compose p q (.inl a) (.inr c) := by
  let u : Fin k ⊕ Fin l → Fin k ⊕ (Fin l ⊕ Fin m) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let v : Fin l ⊕ Fin m → Fin k ⊕ (Fin l ⊕ Fin m) := Sum.inr
  let r := q.map u ⊔ p.map v
  change r (u (.inl a)) (v (.inr c))
  exact r.iseqv.trans (x := u (.inl a)) (y := v (.inl b)) (z := v (.inr c))
    ((show q.map u ≤ r from le_sup_left) (Setoid.le_comap_map (f := u) hq))
    ((show p.map v ≤ r from le_sup_right) (Setoid.le_comap_map (f := v) hp))

/-- A category of partitions contains the identity string and the pair, and is closed under
horizontal juxtaposition, reflection, and vertical composition. -/
structure IsPartitionCategory (C : ∀ k l, Set (Diagram k l)) : Prop where
  identity_mem : identityString ∈ C 1 1
  pair_mem : pair ∈ C 0 2
  tensor_mem {k l k' l' : ℕ} {p : Diagram k l} {q : Diagram k' l'} :
    p ∈ C k l → q ∈ C k' l' → tensor p q ∈ C (k + k') (l + l')
  reflect_mem {k l : ℕ} {p : Diagram k l} : p ∈ C k l → reflect p ∈ C l k
  compose_mem {k l m : ℕ} {p : Diagram l m} {q : Diagram k l} :
    p ∈ C l m → q ∈ C k l → compose p q ∈ C k m

/-- Arbitrary intersections of categories of partitions are categories of partitions, including
the empty intersection, which contains every partition. -/
theorem IsPartitionCategory.iInter {ι : Sort*} {C : ι → ∀ k l, Set (Diagram k l)}
    (hC : ∀ i, IsPartitionCategory (C i)) : IsPartitionCategory (fun k l ↦ ⋂ i, C i k l) where
  identity_mem := Set.mem_iInter.mpr fun i ↦ (hC i).identity_mem
  pair_mem := Set.mem_iInter.mpr fun i ↦ (hC i).pair_mem
  tensor_mem hp hq := Set.mem_iInter.mpr fun i ↦
    (hC i).tensor_mem (Set.mem_iInter.mp hp i) (Set.mem_iInter.mp hq i)
  reflect_mem hp := Set.mem_iInter.mpr fun i ↦ (hC i).reflect_mem (Set.mem_iInter.mp hp i)
  compose_mem hp hq := Set.mem_iInter.mpr fun i ↦
    (hC i).compose_mem (Set.mem_iInter.mp hp i) (Set.mem_iInter.mp hq i)

end PartitionDiagram
