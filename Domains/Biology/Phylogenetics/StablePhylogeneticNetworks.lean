/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.PendantUnfolding
public import Mathlib.Data.Multiset.Count
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

/-!
# Fold-up and stability of phylogenetic networks

A representation separates the vertices that survive suppression in the path tree (the root,
tree vertices and leaves) from the reticulations on the arcs between them. Each reticulation
has a unique downstream tree vertex `t`: follow its unique outgoing arc until reaching `t`.
If at least two reduced arcs enter `t`, its sole parent is a reticulation, called its *terminal*
reticulation here. All other reticulations with this endpoint feed another reticulation. They
are stored in `stack t`. This also represents non-compressed networks, with arbitrarily many
levels of reticulation above a tree vertex.

The vertices of the folded tree skeleton are the different pendant-tree shapes. The outgoing
arcs of a shape are its children, with multiplicity, and a multiply entered shape has one
terminal reticulation above it. The construction allows parallel arcs in the fold-up.

References: K. T. Huber, V. Moulton, M. Steel and T. Wu, *Folding and unfolding phylogenetic
trees and networks* (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5.
-/

@[expose] public section

namespace StablePhylogenetics

open DAGUnfolding

universe u v

/-- The number of reduced arcs from `u` to `t` in a finitely branching labelled DAG.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def multiplicity {V X : Type*} (B : Branching V X) (u t : V) : ℕ := by
  classical exact (B.next u).count t

/-- A routed presentation with taxon labels in `X` and tree vertices (including the root) in `V`.
The multiset `dag.next u` counts the arcs out of `u` by their first downstream tree vertex `t`.
The `i`th such arc enters `entry u t i`: `some h` is a stacked reticulation, `none` is the
terminal reticulation above `t` if several arcs end at `t`, and otherwise is `t` itself.
`down t h` is the unique child of a stacked reticulation, either another stacked reticulation
or the terminal reticulation. `IsPhylogenetic` imposes the network and taxon conditions.
Sources: Huber et al. (2016), §§2–4, https://doi.org/10.1007/s00285-016-0993-5;
encoding by downstream tree vertices derived here. -/
structure Network (V : Type u) (X : Type v) where
  /-- Root and tree vertices with the suppressed arc destinations and optional taxon labels. -/
  dag : Branching V (Option X)
  /-- Distinguished root. -/
  root : V
  /-- Reticulations above `t` whose child is another reticulation. -/
  stack : V → Type u
  /-- The next reticulation down, `none` for the terminal reticulation above `t`. -/
  down : (t : V) → stack t → Option (stack t)
  /-- Actual child selected by each distinct outgoing arc to the downstream tree vertex `t`. -/
  entry : (u t : V) → Fin (multiplicity dag u t) → Option (stack t)

namespace Network

variable {V W X : Type*} (N : Network V X)

/-- Reachability of all tree vertices by a (possibly length-zero) path from the root; tracing
intervening reticulation chains does not change the tree endpoints reachable along a path.
Sources: Huber et al. (2016), §§2–3, https://doi.org/10.1007/s00285-016-0993-5. -/
def Rooted : Prop := ∀ v, Relation.ReflTransGen (fun a b => b ∈ N.dag.next a) N.root v

/-- Incoming arcs of the specified entry point above `t`: an arc out of a tree vertex, or the
single outgoing arc of a stacked reticulation routed there. The terminal entry point is `none`.
Sources: Derived from the arc incidences of Huber et al. (2016), §2,
https://doi.org/10.1007/s00285-016-0993-5. -/
abbrev Incoming (t : V) (z : Option (N.stack t)) :=
  (Σ u, {i : Fin (multiplicity N.dag u t) // N.entry u t i = z}) ⊕
    {h : N.stack t // N.down t h = z}

/-- In a finite routed network the root reaches all tree vertices, has no incoming arcs and has
at least two children. Other tree vertices have zero or at least two outgoing arcs. Labels give a
bijection from leaves to `X`, which has at least two elements. No outgoing pair is parallel.
Reticulation stacks are finite, terminate at their terminal reticulation, and all reticulations
have at least two incoming arcs. Without a stack a terminal reticulation is inserted exactly
when at least two arcs reach that endpoint, so its degree bound holds by construction.
Sources: Huber et al. (2016), §2, definition of a phylogenetic network,
https://doi.org/10.1007/s00285-016-0993-5. -/
structure IsPhylogenetic : Prop where
  finiteTree : Finite V
  rooted : N.Rooted
  rootSource : ∀ u, N.root ∉ N.dag.next u
  rootFork : 2 ≤ (N.dag.next N.root).card
  noUnary : ∀ v, (N.dag.next v).card ≠ 1
  interior : ∀ v, N.dag.label v = none ↔ N.dag.next v ≠ 0
  taxa : ∀ x, ∃! v, N.dag.label v = some x
  twoTaxa : Nontrivial X
  simple : ∀ u t, Function.Injective (N.entry u t)
  finiteStack : ∀ t, Finite (N.stack t)
  terminates : ∀ t, WellFounded (fun b a : N.stack t => N.down t a = some b)
  branchingStack : ∀ t (h : N.stack t), Nontrivial (N.Incoming t (some h))
  branchingTerminal : ∀ t, Nonempty (N.stack t) → Nontrivial (N.Incoming t none)

/-- A semi-resolved phylogenetic network satisfies all `IsPhylogenetic` conditions and its
non-root tree vertices that are not leaves have exactly two outgoing arcs.
Sources: Huber et al. (2016), §3 and Theorem 1, https://doi.org/10.1007/s00285-016-0993-5. -/
structure SemiResolved : Prop extends N.IsPhylogenetic where
  binaryFork : ∀ v, v ≠ N.root → N.dag.label v = none → (N.dag.next v).card = 2

/-- A network is compressed when no reticulation has another reticulation as its child:
precisely the nonterminal (stacked) reticulations are absent.
Sources: Huber et al. (2016), §4, https://doi.org/10.1007/s00285-016-0993-5. -/
def Compressed : Prop := ∀ t, IsEmpty (N.stack t)

/-- The unfolding is the path tree rooted at the root, with unary reticulation chains suppressed
and leaves retaining their taxon labels. Each outgoing arc, not just each endpoint, is unrolled.
Sources: Huber et al. (2016), §3, https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def unfolding : Shape (Option X) := N.dag.unfold N.root

/-- A rooted network is irreducible when two non-root tree vertices with isomorphic pendant
unfoldings must coincide. At any path to a tree vertex `v` the remaining path tree depends only
on the endpoint, so is `dag.unfold v`; equality compares unordered trees with labels.
Sources: Huber et al. (2016), §4, identifiable pairs, https://doi.org/10.1007/s00285-016-0993-5. -/
def Irreducible : Prop := ∀ v w, v ≠ N.root → w ≠ N.root → N.dag.unfold v = N.dag.unfold w → v = w

/-- Vertices `v,w` have the same set of immediate children if they enter exactly the same
ports, distinguished by downstream tree vertex and actual first reticulation (if any).
This compares actual child vertices, not the labels or unfolded shapes of their descendants.
Sources: Huber et al. (2016), Theorem 1(iii), https://doi.org/10.1007/s00285-016-0993-5. -/
def SameChildren (v w : V) : Prop := ∀ t z,
  (∃ i, N.entry v t i = z) ↔ ∃ j, N.entry w t j = z

/-- Distinct non-leaf, non-root tree vertices cannot have the same set of immediate children.
The non-leaf restriction matters: all leaves have empty child set.
Sources: Huber et al. (2016), Theorem 1(iii) and its proof (ii) ⇒ (iii),
https://doi.org/10.1007/s00285-016-0993-5; non-leaf restriction made explicit. -/
def Separated : Prop := ∀ v w, v ≠ N.root → w ≠ N.root → N.dag.label v = none →
  N.dag.label w = none → N.SameChildren v w → v = w

/-- Two presentations are isomorphic if bijections of tree vertices and of each reticulation
stack preserve the root, taxon labels, reduced arc multisets, stack exits and multiplicities of
arcs into each stacked reticulation. Arcs into the terminal port are determined by subtraction
from the total multiplicity to its endpoint. The vertex bijections therefore need not order arcs.
Sources: Huber et al. (2016), §2, label- and multiplicity-preserving network isomorphism,
https://doi.org/10.1007/s00285-016-0993-5. -/
def Isomorphic (M : Network W X) : Prop :=
  ∃ (e : V ≃ W) (g : ∀ t, N.stack t ≃ M.stack (e t)), e N.root = M.root ∧
    (∀ t, N.dag.label t = M.dag.label (e t)) ∧
    (∀ t, (N.dag.next t).map e = M.dag.next (e t)) ∧
    (∀ t h, (N.down t h).map (g t) = M.down (e t) (g t h)) ∧
    ∀ u t h, Nat.card {i // N.entry u t i = some h} =
      Nat.card {j // M.entry (e u) (e t) j = some (g t h)}

/-- The stack-free routing of any well-founded, finitely branching labelled skeleton rooted at
`r`: each multiply entered vertex gets one reticulation with precisely those incoming arcs.
No uniqueness of labels, simplicity, or binary branching is assumed in this construction.
Sources: Huber et al. (2016), §3, subdivision and identification of incoming arcs,
https://doi.org/10.1007/s00285-016-0993-5. -/
def flat (B : Branching V (Option X)) (r : V) : Network V X where
  dag := B
  root := r
  stack _ := PEmpty
  down _ := PEmpty.elim
  entry _ _ _ := none

end Network

private noncomputable def subNext {L : Type*} (r : Shape L) (p : {s // r.Below s}) :
    Multiset {s // r.Below s} := p.val.children.attach.map fun c => ⟨c.val, p.property.tail c.property⟩

private theorem subNext_val {L : Type*} (r : Shape L) (p : {s // r.Below s}) :
    (subNext r p).map Subtype.val = p.val.children := by
  simp [subNext, Multiset.map_map, Function.comp_def]

private noncomputable def shapeBranch {X : Type*} (r : Shape (Option X)) :
    Branching {s // r.Below s} (Option X) where
  label p := p.val.rootLabel
  next := subNext r
  wf := Subrelation.wf (r := fun q p => q ∈ subNext r p) (s := fun q p => sizeOf q.val < sizeOf p.val)
    (by
      intro q p h
      apply Shape.sizeOf_lt_of_mem_children
      rw [← subNext_val r p]
      exact Multiset.mem_map_of_mem _ h) (measure (fun p : {s // r.Below s} => sizeOf p.val)).wf

/-- The fold-up of a canonically ordered MUL-tree `r` (in particular an `unfolding`). The tree
vertices are the distinct pendant shapes occurring below `r`. From each shape, retain exactly
one outgoing arc per child, with its multiplicity; insert one terminal reticulation above each
multiply entered shape. Leaf labels and the root are inherited. No binary assumption is needed.
Sources: Huber et al. (2016), §3, quotient and subdivision description of `F`,
https://doi.org/10.1007/s00285-016-0993-5. -/
noncomputable def foldCanonical {X : Type*} (r : Shape (Option X)) : Network {s // r.Below s} X :=
  Network.flat (shapeBranch r) ⟨r, .refl⟩

namespace Network

variable {V X : Type*} (N : Network V X)

/-- A network is stable when it is isomorphic, preserving root, leaf labels and arc
multiplicities, to the fold-up of its own unordered unfolding.
Sources: Huber et al. (2016), §4, https://doi.org/10.1007/s00285-016-0993-5. -/
def Stable : Prop := N.Isomorphic (foldCanonical N.unfolding)

private noncomputable def project (hr : N.Rooted) (v : V) : {s // N.unfolding.Below s} :=
  ⟨N.dag.unfold v, (N.dag.below_unfold_iff _ _).2 ⟨v, hr v, rfl⟩⟩

private theorem project_onto (hr : N.Rooted) : Function.Surjective (N.project hr) := by
  rintro ⟨s, hs⟩
  obtain ⟨v, _, hv⟩ := (N.dag.below_unfold_iff _ _).1 hs
  exact ⟨v, Subtype.ext hv⟩

private theorem inj_iff_irreducible (hr : N.Rooted) : Function.Injective N.dag.unfold ↔
    N.Irreducible := by
  constructor
  · intro h v w _ _ he
    exact h he
  · intro h v w he
    have largest (a : V) (ha : a ≠ N.root) : sizeOf (N.dag.unfold a) < sizeOf N.unfolding := by
      have weak {b c : V} (p : Relation.ReflTransGen (fun x y => y ∈ N.dag.next x) b c) :
          sizeOf (N.dag.unfold c) ≤ sizeOf (N.dag.unfold b) := by
        induction p with
        | refl => exact le_rfl
        | tail _ hs ih =>
          apply le_trans _ ih
          apply Nat.le_of_lt (Shape.sizeOf_lt_of_mem_children _)
          rw [N.dag.children_unfold]
          exact Multiset.mem_map_of_mem _ hs
      obtain hp | ⟨b, hb, hba⟩ := (hr a).cases_head
      · exact (ha hp.symm).elim
      · apply lt_of_le_of_lt (weak hba)
        apply Shape.sizeOf_lt_of_mem_children
        rw [unfolding, N.dag.children_unfold]
        exact Multiset.mem_map_of_mem _ hb
    by_cases hv : v = N.root
    · subst v
      by_contra hw
      have hs := largest w (Ne.symm hw)
      exact (Nat.ne_of_lt hs) (congrArg sizeOf he.symm)
    by_cases hw : w = N.root
    · subst w
      exact ((Nat.ne_of_lt (largest v hv)) (congrArg sizeOf he)).elim
    exact h v w hv hw he

/-- For a finite rooted routed network (all tree vertices reachable), fold-up of its unfolding
recovers it up to isomorphism exactly when it is compressed and irreducible. This direction of
the characterization does not need binary tree degrees. Surjectivity onto pendant shapes comes
from lifting paths; in the forward direction finiteness rules out an isomorphism to a smaller
quotient. In the reverse direction the pendant-shape projection gives the isomorphism.
Sources: Huber et al. (2016), Theorem 1(i)–(ii), https://doi.org/10.1007/s00285-016-0993-5;
statement for rooted routed presentations derived here. -/
theorem stable_iff_compressed_irreducible [Finite V] (hr : N.Rooted) :
    N.Stable ↔ N.Compressed ∧ N.Irreducible := by
  constructor
  · rintro ⟨e, g, _⟩
    refine ⟨fun t => ⟨fun h => PEmpty.elim (g t h)⟩, (N.inj_iff_irreducible hr).1 ?_⟩
    have hi := (Finite.injective_iff_surjective_of_equiv e).2 (N.project_onto hr)
    exact fun v w he => hi (Subtype.ext he)
  · rintro ⟨hc, hi⟩
    have inj := (N.inj_iff_irreducible hr).2 hi
    let e := Equiv.ofBijective (N.project hr) ⟨fun _ _ he => inj (congrArg Subtype.val he),
      N.project_onto hr⟩
    let g (t : V) : N.stack t ≃ PEmpty :=
      ⟨fun h => (hc t).false h |>.elim, PEmpty.elim, fun h => ((hc t).false h).elim, PEmpty.elim⟩
    refine ⟨e, g, Subtype.ext rfl, ?_, ?_, ?_, ?_⟩
    · intro t
      change N.dag.label t = (N.dag.unfold t).rootLabel
      rw [N.dag.unfold_eq]; rfl
    · intro t
      apply Multiset.map_injective (f := Subtype.val) Subtype.val_injective
      change ((N.dag.next t).map e).map Subtype.val = (subNext _ (e t)).map Subtype.val
      rw [subNext_val, Multiset.map_map]
      exact (N.dag.children_unfold t).symm
    · intro t h
      exact ((hc t).false h).elim
    · intro _ t h
      exact ((hc t).false h).elim

private theorem sameChildren_compressed (hc : N.Compressed) (v w : V) : N.SameChildren v w ↔
    ∀ t, t ∈ N.dag.next v ↔ t ∈ N.dag.next w := by
  classical
  have port (u t : V) (i : Fin (multiplicity N.dag u t)) : N.entry u t i = none := by
    cases e : N.entry u t i with
    | none => rfl
    | some h => exact ((hc t).false h).elim
  have hit (u t : V) : (∃ i, N.entry u t i = none) ↔ t ∈ N.dag.next u := by
    constructor
    · rintro ⟨i, _⟩
      exact Multiset.count_pos.mp (Nat.zero_lt_of_lt i.isLt)
    · intro h
      exact ⟨⟨0, Multiset.count_pos.mpr h⟩, port ..⟩
  constructor
  · exact fun h t => (hit v t).symm.trans ((h t none).trans (hit w t))
  · rintro h t (_ | k)
    · exact (hit v t).trans ((h t).trans (hit w t).symm)
    · exact ((hc t).false k).elim

private theorem nodup_compressed (h : N.IsPhylogenetic) (hc : N.Compressed) (u : V) :
    (N.dag.next u).Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro t
  by_contra! ht
  have hpos : 1 < multiplicity N.dag u t := ht
  let i : Fin (multiplicity N.dag u t) := ⟨0, by omega⟩
  let j : Fin (multiplicity N.dag u t) := ⟨1, hpos⟩
  have eq_none (k : Fin (multiplicity N.dag u t)) : N.entry u t k = none := by
    cases N.entry u t k with
    | none => rfl
    | some x => exact ((hc t).false x).elim
  have bad := congrArg Fin.val (h.simple u t ((eq_none i).trans (eq_none j).symm))
  exact Nat.zero_ne_one bad

private theorem separated_iff (h : N.IsPhylogenetic) (hc : N.Compressed) :
    N.Irreducible ↔ N.Separated := by
  classical
  constructor
  · intro hi v w hv hw lv lw twins
    apply hi v w hv hw
    apply (N.dag.unfold_eq_iff v w).2
    refine ⟨lv.trans lw.symm, congrArg (Multiset.map N.dag.unfold) ?_⟩
    exact (Multiset.Nodup.ext (N.nodup_compressed h hc v) (N.nodup_compressed h hc w)).2
      ((N.sameChildren_compressed hc v w).1 twins)
  · intro sep
    apply (N.inj_iff_irreducible h.rooted).1
    apply N.dag.unfold_injective_of_local
    intro v w he hs
    have lab := ((N.dag.unfold_eq_iff v w).1 he).1
    have distinctRoot (a b : V) (e : N.dag.unfold a = N.dag.unfold b) (ha : a = N.root) : a = b := by
      subst a
      have path := h.rooted b
      induction path with
      | refl => rfl
      | @tail p q _ edge ih =>
        have step : sizeOf (N.dag.unfold q) < sizeOf (N.dag.unfold p) := by
          apply Shape.sizeOf_lt_of_mem_children
          rw [N.dag.children_unfold]; exact Multiset.mem_map_of_mem _ edge
        have bounded (x : V) : sizeOf (N.dag.unfold x) ≤ sizeOf (N.dag.unfold N.root) := by
          induction h.rooted x with
          | refl => exact le_rfl
          | tail _ hy hx =>
            refine le_trans (le_of_lt (Shape.sizeOf_lt_of_mem_children ?_)) hx
            rw [N.dag.children_unfold]; exact Multiset.mem_map_of_mem _ hy
        exact ((Nat.ne_of_lt (lt_of_lt_of_le step (bounded p))) (congrArg sizeOf e.symm)).elim
    by_cases vr : v = N.root
    · exact distinctRoot v w he vr
    by_cases wr : w = N.root
    · exact (distinctRoot w v he.symm wr).symm
    cases lv : N.dag.label v with
    | some x => exact ((h.taxa x).unique lv (lab.symm.trans lv))
    | none => exact sep v w vr wr lv (lab.symm.trans lv) ((N.sameChildren_compressed hc v w).2 hs)

/-- For a semi-resolved phylogenetic network on at least two taxa the following are equivalent:
(i) fold-up of the unfolding is isomorphic to the network; (ii) the network is compressed and
irreducible; (iii) the network is compressed and no two distinct non-leaf tree vertices have
the same child set. The root is not a tree vertex in this convention. The network is a finite,
rooted, simple DAG, leaves have distinct taxon labels, tree vertices have in-degree one,
non-leaf tree vertices have out-degree two, and reticulations have in-degree at least two and
out-degree one. The root has out-degree at least two.
Sources: Huber, Moulton, Steel and Wu, *Folding and unfolding phylogenetic trees and networks*
(2016), Theorem 1, https://doi.org/10.1007/s00285-016-0993-5. Clause (iii) makes the non-leaf
qualification used by the published proof explicit. -/
theorem stable_characterization (h : N.SemiResolved) :
    (N.Stable ↔ N.Compressed ∧ N.Irreducible) ∧ (N.Stable ↔ N.Compressed ∧ N.Separated) := by
  letI := h.finiteTree
  have first := N.stable_iff_compressed_irreducible h.rooted
  exact ⟨first, first.trans ⟨fun ⟨c, i⟩ => ⟨c, (N.separated_iff h.toIsPhylogenetic c).1 i⟩,
    fun ⟨c, s⟩ => ⟨c, (N.separated_iff h.toIsPhylogenetic c).2 s⟩⟩⟩

end Network
end StablePhylogenetics
