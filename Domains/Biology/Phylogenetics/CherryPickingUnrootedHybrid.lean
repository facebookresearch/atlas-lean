/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import Mathlib.Data.Multiset.Bind
public import Domains.Biology.ComputationalBiology.TBRDistanceShared
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cherry picking in unrooted binary forests

Draw each nontrivial component by inserting a temporary root in an edge and ordering the
children; forget that root when reading the drawing. Both sides of an edge must therefore
be recognized, not just the side below a node in the drawing. Restricting either side and
suppressing unary nodes represents the unrooted restriction, including a one-leaf component.

Sources: K. T. Huber, S. Linz and V. Moulton, *Cherry picking in forests: A new characterization
for the unrooted hybrid number of two phylogenetic trees*, doi:10.46298/dmtcs.11633, §§2–3.
-/

@[expose] public section

namespace Phylogenetics.CherryPicking

open MathlibExt.Biology.Phylogenetics.TreeCount

variable {α : Type*} [DecidableEq α]

/-- A drawing of a forest is a multiset of binary component drawings, with a singleton
component represented by a leaf. On a prescribed taxon set each label must occur exactly once.
The root of a nontrivial drawing marks the midpoint of an edge, not a biological root.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (forests). -/
abbrev Drawing (α : Type*) := Multiset (PlaneTree α)

/-- The multiset of all leaf labels of a forest drawing. Equality with the multiset of a
finite set expresses both coverage and uniqueness of the labels.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (forests). -/
def labels (F : Drawing α) : Multiset α := F.bind PlaneTree.leaves

/-- Join two nonempty rooted branches, suppressing a unary junction and returning no tree
when neither branch remains.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def glue : Option (PlaneTree α) → Option (PlaneTree α) → Option (PlaneTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.node l r)

/-- Restrict a component drawing to labels satisfying a decidable predicate, suppress unary
junctions, and return no drawing if no label remains.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def keep (P : α → Prop) [DecidablePred P] : PlaneTree α → Option (PlaneTree α)
  | .leaf x => if P x then some (.leaf x) else none
  | .node l r => glue (keep P l) (keep P r)

/-- View an optional component as a singleton forest if present and the empty forest otherwise.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def asForest : Option (PlaneTree α) → Drawing α
  | none => 0
  | some t => {t}

/-- Restrict each forest component to labels satisfying a decidable predicate, discard empty
components, and suppress unary junctions.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def restrictForest (F : Drawing α) (P : α → Prop) [DecidablePred P] : Drawing α :=
  F.bind (fun t => asForest (keep P t))

/-- Delete the leaf labeled `x` from a forest with distinct labels, suppressing any resulting
unary branch in the drawing and discarding an empty component.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (forests). -/
def eraseLeaf (F : Drawing α) (x : α) : Drawing α := restrictForest F (· ≠ x)

/-- A label set is the leaf set below an address of the drawing or its complement within the
component. The root address also permits the whole leaf set and the empty set.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def sideOrWhole (t : PlaneTree α) (A : Finset α) : Prop :=
  ∃ p u, t.subtreeAt p = some u ∧
    (u.leaves.toFinset = A ∨ t.leaves.toFinset \ u.leaves.toFinset = A)

/-- In a distinctly labeled component a nonempty proper taxon subset is a side of an edge
exactly when it lies below an address or is the complement of such a set.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def edgeSide (t : PlaneTree α) (A : Finset α) : Prop :=
  A.Nonempty ∧ A ≠ t.leaves.toFinset ∧ sideOrWhole t A

/-- Two distinct labels form a cherry in an unrooted binary forest with distinct leaf labels
when their pair is a side of an edge in a component, or is an entire two-leaf component.
The side can face toward or away from the temporary root.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (cherries). -/
def IsCherry (F : Drawing α) (x y : α) : Prop :=
  x ≠ y ∧ ∃ t ∈ F, x ∈ t.leaves ∧ y ∈ t.leaves ∧ sideOrWhole t {x, y}

/-- A taxon is isolated when its one-vertex tree is a component of the forest.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def isolated (F : Drawing α) (x : α) : Prop := PlaneTree.leaf x ∈ F

/-- For a nonisolated taxon occurring once in the forest, cutting its pendant edge leaves
its singleton component alongside the forest with that leaf deleted.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def cutPendant (F : Drawing α) (x : α) : Drawing α := .leaf x ::ₘ eraseLeaf F x

/-- For a component `t` occurring once in the forest and a taxon set `A` on one side of
an edge of `t`, cut that edge by replacing `t` with its two nonempty restrictions.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def cutSide (F : Drawing α) (t : PlaneTree α) (A : Finset α) : Drawing α :=
  F.erase t + asForest (keep (· ∈ A) t) + asForest (keep (· ∉ A) t)

/-- A taxon is in a cherry if it has a distinct cherry partner in its forest.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def inCherry (F : Drawing α) (x : α) : Prop := ∃ z, IsCherry F x z

/-- In a distinctly labeled forest, `A` is one side of an edge of a component containing `x`.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def sideIn (F : Drawing α) (x : α) (A : Finset α) : Prop :=
  ∃ t ∈ F, x ∈ t.leaves ∧ edgeSide t A

/-- Taxon `x` has a cherry partner in the second forest different from its partner `y`
in the first forest.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def conflict (G : Drawing α) (x y : α) : Prop := ∃ z, z ≠ y ∧ IsCherry G x z

/-- Neither of the two taxa is isolated or belongs to a cherry of the forest.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def unpaired (G : Drawing α) (x y : α) : Prop :=
  ¬isolated G x ∧ ¬isolated G y ∧ ¬inCherry G x ∧ ¬inCherry G y

/-- Given a cherry `(x,y)` with a different partner for `x` in the other forest, the extra
cut sides are `{p}` or `{x,y,p}` in a proper pendant triple, and `{p}`, `{q}` or `{p,q}`
in a proper pendant quartet whose other cherry is `(p,q)`.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
def extraSide (F : Drawing α) (x y : α) (A : Finset α) : Prop :=
  (∃ p, p ≠ x ∧ p ≠ y ∧ sideIn F x {x, y, p} ∧ (A = {p} ∨ A = {x, y, p})) ∨
  ∃ p q, [x, y, p, q].Nodup ∧ sideIn F x {x, y, p, q} ∧ IsCherry F p q ∧
    (A = {p} ∨ A = {q} ∨ A = {p, q})

/-- A unit-cost cut prompted by a cherry `(x,y)` in the first forest. At a different cherry
partner of `x` in the second forest, one may cut either pendant edge, or one of the specified
edges of a proper three- or four-leaf pendant subtree. If neither leaf is isolated or in a
cherry of the second forest, either pendant edge may be cut in the first. If the leaves then
lie in the same component of the second, one can instead cut the branch at the neighbor of `x`
away from the path to `y`: its side `A` excludes `x,y` and both `A` and `A ∪ {x}` are edge sides.
The two input forests are understood to have the same distinctly labeled leaf set.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §3, (C2)(a)–(c). -/
def CherryCut (F G : Drawing α) (x : α) (F' G' : Drawing α) : Prop :=
  ∃ y, IsCherry F x y ∧
    (((conflict G x y ∨ unpaired G x y) ∧ G' = G ∧
        (F' = cutPendant F x ∨ F' = cutPendant F y)) ∨
     (conflict G x y ∧ G' = G ∧ ∃ A, extraSide F x y A ∧
        ∃ t ∈ F, x ∈ t.leaves ∧ edgeSide t A ∧ F' = cutSide F t A) ∨
     (unpaired G x y ∧ F' = F ∧ ∃ t ∈ G, x ∈ t.leaves ∧ y ∈ t.leaves ∧
        ∃ A, x ∉ A ∧ y ∉ A ∧ edgeSide t A ∧ edgeSide t (insert x A) ∧ G' = cutSide G t A))

/-- A cherry-picking sequence, with its final leaf `z` separated from its list of reductions.
On two forests with the same nonempty finite set `S` of distinct labels, a `false` tag deletes
a leaf from both forests by (C1) or (C3); a `true` tag performs one allowed (C2) edge cut in
either orientation. Only the common isolated final leaf terminates a sequence.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §3, (C1)–(C3). -/
inductive Picking : Finset α → Drawing α → Drawing α → List (α × Bool) → α → Prop where
  /-- Terminate at two copies of the same singleton taxon.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | last (z : α) : Picking {z} {.leaf z} {.leaf z} [] z
  /-- On `S`, delete `x ∈ S` in both drawings when it is in a common cherry or isolated
  in either forest; the remaining trace has taxon set `S.erase x`.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | delete {S F G xs z x} (hx : x ∈ S)
      (h : (∃ y, IsCherry F x y ∧ IsCherry G x y) ∨ isolated F x ∨ isolated G x)
      (tail : Picking (S.erase x) (eraseLeaf F x) (eraseLeaf G x) xs z) :
      Picking S F G ((x, false) :: xs) z
  /-- For `x ∈ S`, take one allowed cut in either forest orientation, preserving `S`.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | cut {S F G F' G' xs z x} (hx : x ∈ S)
      (h : CherryCut F G x F' G' ∨ CherryCut G F x G' F')
      (tail : Picking S F' G' xs z) : Picking S F G ((x, true) :: xs) z

/-- For a cherry-picking sequence on `S`, its length (including the last leaf) equals the
number of taxa plus its weight, the number of cut steps. In particular a one-leaf sequence
has weight zero. The statement also applies directly to any trace of the indicated reductions.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §3 (weight and leaf counts). -/
theorem length_eq_card_add_weight {S : Finset α} {F G : Drawing α} {xs : List (α × Bool)}
    {z : α} (h : Picking S F G xs z) : xs.length + 1 = S.card + xs.countP Prod.snd := by
  induction h with
  | last => simp
  | delete hx _ _ ih =>
    have hc := Finset.card_erase_add_one hx
    simp
    omega
  | cut _ _ _ ih =>
    simp
    omega

omit [DecidableEq α] in
private theorem labels_glue (l r : Option (PlaneTree α)) :
    labels (asForest (glue l r)) = labels (asForest l) + labels (asForest r) := by
  cases l <;> cases r <;> simp [labels, asForest, glue, PlaneTree.leaves]

omit [DecidableEq α] in
private theorem labels_keep (P : α → Prop) [DecidablePred P] (t : PlaneTree α) :
    labels (asForest (keep P t)) = t.leaves.filter P := by
  induction t with
  | leaf x =>
    by_cases hx : P x <;>
      simp [keep, hx, labels, asForest, PlaneTree.leaves, Multiset.filter_singleton]
  | node l r hl hr => simp [keep, labels_glue, hl, hr, PlaneTree.leaves, Multiset.filter_add]

private theorem labels_erase {F : Drawing α} {S : Finset α} (h : labels F = S.val) (x : α) :
    labels (eraseLeaf F x) = (S.erase x).val := by
  have aux (R : Drawing α) : labels (eraseLeaf R x) = (labels R).filter (· ≠ x) := by
    induction R using Multiset.induction_on with
    | empty => simp [eraseLeaf, restrictForest, labels]
    | cons t R ih =>
      simpa [eraseLeaf, restrictForest, labels, Multiset.filter_add] using
        congrArg₂ (· + ·) (labels_keep (· ≠ x) t) ih
  rw [aux, h, Finset.erase_val, S.nodup.erase_eq_filter]

private theorem labels_cutPendant {F : Drawing α} {S : Finset α} (h : labels F = S.val)
    {x : α} (hx : x ∈ S) : labels (cutPendant F x) = S.val := by
  change (.leaf x ::ₘ eraseLeaf F x).bind PlaneTree.leaves = S.val
  rw [Multiset.cons_bind, PlaneTree.leaves, Multiset.singleton_add]
  change x ::ₘ labels (eraseLeaf F x) = S.val
  rw [labels_erase h, Finset.erase_val]
  exact Multiset.cons_erase hx

omit [DecidableEq α] in
private theorem leaf_of_singleton {t : PlaneTree α} {x : α} (h : t.leaves = {x}) :
    t = .leaf x := by
  cases t with
  | leaf y => simpa [PlaneTree.leaves] using h
  | node l r =>
    have hl := Multiset.card_pos.mpr l.leaves_ne_zero
    have hr := Multiset.card_pos.mpr r.leaves_ne_zero
    have hc := congrArg Multiset.card h
    simp only [PlaneTree.leaves, Multiset.card_add, Multiset.card_singleton] at hc
    omega

omit [DecidableEq α] in
private theorem forest_eq_zero {F : Drawing α} (h : labels F = 0) : F = 0 := by
  by_contra hn
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hn
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero t.leaves_ne_zero
  have hm : x ∈ labels F := Multiset.mem_bind.mpr ⟨t, ht, hx⟩
  simp [h] at hm

omit [DecidableEq α] in
private theorem forest_of_singleton {F : Drawing α} {x : α} (h : labels F = {x}) :
    F = {.leaf x} := by
  have hx : x ∈ labels F := h ▸ Multiset.mem_singleton_self x
  obtain ⟨t, ht, _⟩ := Multiset.mem_bind.mp hx
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  change (t ::ₘ R).bind PlaneTree.leaves = {x} at h
  rw [Multiset.cons_bind] at h
  change t.leaves + labels R = {x} at h
  have hc := congrArg Multiset.card h
  have hp := Multiset.card_pos.mpr t.leaves_ne_zero
  simp only [Multiset.card_add, Multiset.card_singleton] at hc
  have hr := forest_eq_zero (F := R) (Multiset.card_eq_zero.mp (by omega))
  subst R
  simp [labels] at h
  simp [leaf_of_singleton h]

omit [DecidableEq α] in
private theorem pair_below (t : PlaneTree α) (h : t.leaves.Nodup) :
    (∃ x, t = .leaf x) ∨ ∃ x y, x ≠ y ∧ x ∈ t.leaves ∧ y ∈ t.leaves ∧
      ∃ p, t.subtreeAt p = some (.node (.leaf x) (.leaf y)) := by
  induction t with
  | leaf x => exact .inl ⟨x, rfl⟩
  | node l r hl hr =>
    obtain ⟨h₁, h₂, hd⟩ := Multiset.nodup_add.mp h
    rcases hl h₁ with ⟨a, rfl⟩ | ⟨a, b, hn, ha, hb, p, hp⟩
    · rcases hr h₂ with ⟨b, rfl⟩ | ⟨a', b, hn, ha, hb, p, hp⟩
      · exact .inr ⟨a, b, fun hab => by simp [hab, PlaneTree.leaves] at hd,
          by simp [PlaneTree.leaves], by simp [PlaneTree.leaves], [], rfl⟩
      · exact .inr ⟨a', b, hn, Multiset.mem_add.mpr (.inr ha), Multiset.mem_add.mpr (.inr hb),
          true :: p, hp⟩
    · exact .inr ⟨a, b, hn, Multiset.mem_add.mpr (.inl ha), Multiset.mem_add.mpr (.inl hb),
        false :: p, hp⟩

private theorem isolated_or_cherry {F : Drawing α} {S : Finset α} (h : labels F = S.val)
    (hne : S.Nonempty) : (∃ x, isolated F x) ∨ ∃ x y, IsCherry F x y := by
  obtain ⟨w, hw⟩ := hne
  have hm : w ∈ labels F := h ▸ hw
  obtain ⟨t, ht, _⟩ := Multiset.mem_bind.mp hm
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  have hlabels : (labels (t ::ₘ R)).Nodup := h.symm ▸ S.nodup
  have hd : (t.leaves + labels R).Nodup := by simpa [labels] using hlabels
  rcases pair_below t (Multiset.nodup_add.mp hd).1 with ⟨x, rfl⟩ | ⟨x, y, hn, hx, hy, p, hp⟩
  · exact .inl ⟨x, Multiset.mem_cons_self ..⟩
  · exact .inr ⟨x, y, hn, t, Multiset.mem_cons_self .., hx, hy, p, _, hp,
      .inl (by simp [PlaneTree.leaves])⟩

private theorem cherry_swap {F : Drawing α} {x y : α} (h : IsCherry F x y) : IsCherry F y x := by
  obtain ⟨hn, t, ht, hx, hy, hs⟩ := h
  exact ⟨hn.symm, t, ht, hy, hx, Finset.pair_comm x y ▸ hs⟩

private theorem cherry_mem {F : Drawing α} {x y : α} (h : IsCherry F x y) : x ∈ labels F := by
  obtain ⟨_, t, ht, hx, _⟩ := h
  exact Multiset.mem_bind.mpr ⟨t, ht, hx⟩

omit [DecidableEq α] in
private theorem isolated_mem {F : Drawing α} {x : α} (h : isolated F x) : x ∈ labels F :=
  Multiset.mem_bind.mpr ⟨_, h, Multiset.mem_singleton_self x⟩

/-- Any two unrooted binary forest drawings whose label multisets both equal the same nonempty
finite taxon set `S` have a cherry-picking sequence, ending in one taxon. No compatibility or
bound on the number of components is assumed.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, Proposition 3.2. -/
theorem exists_picking (S : Finset α) (F G : Drawing α) (hne : S.Nonempty)
    (hf : labels F = S.val) (hg : labels G = S.val) : ∃ xs z, Picking S F G xs z := by
  classical
  have memTaxon {R : Drawing α} {x : α} (hr : labels R = S.val) (hx : x ∈ labels R) : x ∈ S :=
    show x ∈ S.val from hr ▸ hx
  by_cases hcard : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨[], x, by rw [forest_of_singleton hf, forest_of_singleton hg]; exact .last x⟩
  have shrink (x : α) (hx : x ∈ S) (F' G' : Drawing α)
      (hf' : labels F' = S.val) (hg' : labels G' = S.val) := by
    have hsize := Finset.card_erase_add_one hx
    have hpos := Finset.card_pos.mpr hne
    have hs : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
    exact exists_picking (S.erase x) (eraseLeaf F' x) (eraseLeaf G' x) hs
      (labels_erase hf' x) (labels_erase hg' x)
  have del (x : α) (hx : x ∈ S) (ha : (∃ y, IsCherry F x y ∧ IsCherry G x y) ∨
      isolated F x ∨ isolated G x) : ∃ xs z, Picking S F G xs z := by
    obtain ⟨xs, z, tail⟩ := shrink x hx F G hf hg
    exact ⟨_, z, .delete hx ha tail⟩
  by_cases hi : ∃ x, isolated F x ∨ isolated G x
  · obtain ⟨x, hx⟩ := hi
    apply del x _ (.inr hx)
    rcases hx with hl | hr
    · exact memTaxon hf (isolated_mem hl)
    · exact memTaxon hg (isolated_mem hr)
  obtain ⟨x, y, hxy⟩ := (isolated_or_cherry hf hne).resolve_left fun ⟨x, hx⟩ => hi ⟨x, .inl hx⟩
  by_cases hboth : IsCherry G x y
  · exact del x (memTaxon hf (cherry_mem hxy)) (.inl ⟨y, hxy, hboth⟩)
  have doCut (a b : α) (hab : IsCherry F a b) (ha : conflict G a b ∨ unpaired G a b) :
      ∃ xs z, Picking S F G xs z := by
    have hx : a ∈ S := memTaxon hf (cherry_mem hab)
    obtain ⟨xs, z, tail⟩ := shrink a hx (cutPendant F a) G (labels_cutPendant hf hx) hg
    have cut : CherryCut F G a (cutPendant F a) G := ⟨b, hab, .inl ⟨ha, rfl, .inl rfl⟩⟩
    exact ⟨_, z, .cut hx (.inl cut) (.delete hx (.inr (.inl (Multiset.mem_cons_self ..))) tail)⟩
  by_cases hcx : inCherry G x
  · obtain ⟨z, hz⟩ := hcx
    exact doCut x y hxy (.inl ⟨z, fun h => hboth (h ▸ hz), hz⟩)
  by_cases hcy : inCherry G y
  · obtain ⟨z, hz⟩ := hcy
    exact doCut y x (cherry_swap hxy) (.inl ⟨z, fun h => hboth (cherry_swap (h ▸ hz)), hz⟩)
  exact doCut x y hxy (.inr ⟨fun hx => hi ⟨x, .inr hx⟩, fun hy => hi ⟨y, .inr hy⟩, hcx, hcy⟩)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hx



/-- For two drawings on the taxon set `S` the minimum cherry-picking weight is the infimum
of the counts of cut steps over exactly the legal sequences. Outside the common nonempty,
distinctly labeled forest domain the natural-number infimum of an empty set is zero.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§3–4. -/
noncomputable def minimumWeight (S : Finset α) (F G : Drawing α) : ℕ :=
  sInf {k | ∃ xs z, Picking S F G xs z ∧ xs.countP Prod.snd = k}

/-- For two forest drawings with the same nonempty finite set of labels, each occurring once,
a cherry-picking sequence attains the minimum weight, so the infimum is not taken over an
empty set. Its full length is the number of taxa plus its weight.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, Proposition 3.2 and §4. -/
theorem minimumWeight_attained (S : Finset α) (F G : Drawing α) (hne : S.Nonempty)
    (hf : labels F = S.val) (hg : labels G = S.val) :
    ∃ xs z, Picking S F G xs z ∧ xs.countP Prod.snd = minimumWeight S F G ∧
      xs.length + 1 = S.card + minimumWeight S F G := by
  let W : Set ℕ := {k | ∃ xs z, Picking S F G xs z ∧ xs.countP Prod.snd = k}
  obtain ⟨xs, z, h⟩ := exists_picking S F G hne hf hg
  have hW : W.Nonempty := ⟨_, xs, z, h, rfl⟩
  obtain ⟨ys, w, hy, he⟩ := Nat.sInf_mem hW
  exact ⟨ys, w, hy, he, (length_eq_card_add_weight hy).trans (congrArg (S.card + ·) he)⟩

/-- An unrooted binary phylogenetic network on the taxa `X`: a finite connected simple graph,
with the taxa bijective to its vertices of degree at most one, all other degrees equal to three.
In particular the one-vertex graph on one taxon is included. The intended taxon set is nonempty.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
structure Network (X : Type*) where
  /-- The vertices of the network.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  V : Type
  /-- The vertex set is finite.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  [finite : Finite V]
  /-- The underlying simple undirected graph.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  graph : SimpleGraph V
  /-- The network is connected.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  connected : graph.Connected
  /-- The taxa label precisely the leaves, including a vertex of degree zero.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  label : X ≃ {v : V // (graph.neighborSet v).ncard ≤ 1}
  /-- Every nonleaf has degree three.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  binary : ∀ v, 1 < (graph.neighborSet v).ncard → (graph.neighborSet v).ncard = 3

attribute [instance] Network.finite

/-- Regard a finite unrooted binary tree with distinctly labeled degree-one leaves and all
other vertices of degree three as an unrooted binary network, keeping its graph and labeling.
There are no degree-zero vertices in this tree representation; the separate singleton network
convention does not require representing a degree-zero vertex as a degree-one leaf.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (phylogenetic trees). -/
noncomputable def Network.ofTree {X : Type}
    (T : MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree X) : Network X where
  V := T.V
  graph := T.G
  connected := T.isTree.connected
  label := T.label.trans (Equiv.subtypeEquivRight fun v => by
    rw [SimpleGraph.ncard_neighborSet]
    constructor
    · exact fun h => h.le
    · intro h
      by_contra hn
      have := T.degree_eq_three v hn
      omega)
  binary := by
    intro v hv
    rw [SimpleGraph.ncard_neighborSet] at hv ⊢
    exact T.degree_eq_three v (Nat.ne_of_gt hv)


/-- For a finite connected unrooted binary network the reticulation number is its edge count
minus its vertex count less one. This counts zero for a single vertex.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
noncomputable def Network.reticulation {X : Type*} (N : Network X) : ℕ :=
  N.graph.edgeSet.ncard - (Nat.card N.V - 1)

/-- In an unrooted binary network a branch reached from `v` occupies precisely the vertices
in its last argument, excluding `v`. The stem can end at a labeled leaf, continue by a new
degree-two vertex of the image, or enter two vertex-disjoint daughter branches. Unused ambient
edges do not belong to the image.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (subdivision and image). -/
inductive Network.Branch {X : Type*} (N : Network X) : N.V → PlaneTree X → Set N.V → Prop where
  /-- A branch can go straight from its attachment to the adjacent leaf labeled `x`.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | leaf {v x} (edge : N.graph.Adj v (N.label x)) : Branch N v (.leaf x) {(N.label x).val}
  /-- An edge from `v` to `w` lengthens the stem of a branch from `w` when `v` is fresh.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | extend {v w t A} (edge : N.graph.Adj v w) (tail : Branch N w t A) (fresh : v ∉ A) :
      Branch N v t (insert w A)
  /-- An edge can enter a binary junction with two disjoint outgoing branches, provided
  neither branch returns to the attachment.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | fork {v w l r A B} (edge : N.graph.Adj v w) (left : Branch N w l A)
      (right : Branch N w r B) (separate : Disjoint A B) (fresh : v ∉ A ∪ B) :
      Branch N v (.node l r) (insert w (A ∪ B))

/-- A rooted part of an unrooted component drawing is embedded at `v` either as its labeled
leaf, or as two disjoint branches leaving `v`. The occupied vertices include `v` in both cases.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (image of a tree). -/
def Network.AtVertex {X : Type*} (N : Network X) (v : N.V) : PlaneTree X → Set N.V → Prop
  | .leaf x, U => v = (N.label x).val ∧ U = {v}
  | .node l r, U => ∃ A B, N.Branch v l A ∧ N.Branch v r B ∧ Disjoint A B ∧ U = insert v (A ∪ B)

/-- The vertices `U` carry an image of the component: a singleton maps to its label; for an
edge-rooted drawing one endpoint of the marked edge carries the left side and a path out of
that endpoint leads to the right side. The two sides are vertex-disjoint. No vertex for the
artificial root is imposed on the network.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (displaying a tree). -/
def Network.ComponentImage {X : Type*} (N : Network X) : PlaneTree X → Set N.V → Prop
  | .leaf x, U => U = {(N.label x).val}
  | .node l r, U => ∃ v A B, N.AtVertex v l A ∧ N.Branch v r B ∧ Disjoint A B ∧ U = A ∪ B

/-- A forest image chooses one component image at a time, each vertex-disjoint from every
previously chosen image. The accumulated vertex set is empty for the empty forest.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 (displaying a forest). -/
inductive Network.ForestImage {X : Type*} (N : Network X) : Drawing X → Set N.V → Prop where
  /-- The empty forest image uses no vertices.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | empty : ForestImage N 0 ∅
  /-- Add a component whose image is vertex-disjoint from the rest of the forest image.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–3. -/
  | cons {t F A B} (component : N.ComponentImage t A) (rest : ForestImage N F B)
      (separate : Disjoint A B) : ForestImage N (t ::ₘ F) (A ∪ B)

/-- The unrooted hybrid number of forests on the same nonempty taxon set `X` is the infimum
of reticulation numbers of networks on `X` admitting an image of each forest. The two images
may overlap one another; only different components within one forest must be disjoint. As a
natural-number infimum this is zero if used on data for which no common network exists.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §4. -/
noncomputable def hybridNumber {X : Type*} (F G : Drawing X) : ℕ :=
  sInf {k | ∃ N : Network X, ∃ A B, N.ForestImage F A ∧ N.ForestImage G B ∧ N.reticulation = k}

/-- If one unrooted binary network displays each forest, its reticulation number bounds their
hybrid number from above. The forest images need not have disjoint vertex sets from one another.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §4 (definition of hybrid number). -/
theorem hybridNumber_le_reticulation {X : Type*} {F G : Drawing X} (N : Network X)
    {A B : Set N.V} (hF : N.ForestImage F A) (hG : N.ForestImage G B) :
    hybridNumber F G ≤ N.reticulation :=
  csInf_le' (s := {k | ∃ M : Network X, ∃ A B, M.ForestImage F A ∧ M.ForestImage G B ∧
    M.reticulation = k}) ⟨N, A, B, hF, hG, rfl⟩

/-- If a single phylogenetic tree on `X` displays both forests, their unrooted hybrid number
is zero. The exhibiting network must be a tree, not merely connected.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §4 (hybrid number). -/
theorem hybridNumber_eq_zero_of_tree_display {X : Type*} {F G : Drawing X} (N : Network X)
    (ht : N.graph.IsTree) {A B : Set N.V} (hF : N.ForestImage F A) (hG : N.ForestImage G B) :
    hybridNumber F G = 0 := by
  have h := hybridNumber_le_reticulation N hF hG
  have hc := ht.ncard_edgeSet_add_one
  unfold Network.reticulation at h
  omega


/-- The one-taxon forest has one component, no reduction steps, and a displaying one-vertex
network of reticulation number zero. Consequently its minimum sequence weight and hybrid
number coincide. The label type `X` is inhabited and has exactly one element, `x`.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §§2–4 (singleton case). -/
theorem singleton_characterization {X : Type} [Unique X] [DecidableEq X] (x : X) :
    hybridNumber ({.leaf x} : Drawing X) {.leaf x} = 0 ∧
      minimumWeight {x} ({.leaf x} : Drawing X) {.leaf x} = 0 := by
  let N : Network X := {
    V := X
    graph := ⊥
    connected := SimpleGraph.Connected.of_subsingleton
    label := {
      toFun := fun v => ⟨v, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    binary := by simp }
  have hi : N.ForestImage ({.leaf x} : Drawing X) ({(N.label x).val} ∪ ∅) :=
    .cons (t := .leaf x) rfl .empty (by simp)
  constructor
  · exact hybridNumber_eq_zero_of_tree_display N
      (show (⊥ : SimpleGraph X).IsTree from SimpleGraph.IsTree.of_subsingleton) hi hi
  · apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    exact ⟨[], x, Picking.last x, rfl⟩

/-- No finite connected simple binary phylogenetic network with exactly the two leaf labels
`false` and `true` has reticulation number one. At rank one, degree counting would force four
vertices, two of degree three. Both would be adjacent to each leaf, contradicting its degree.

Sources: K. T. Huber, S. Linz and V. Moulton, doi:10.46298/dmtcs.11633, §2 for the network
and reticulation definitions; the two-taxon exclusion is derived here. -/
theorem Network.reticulation_ne_one_two_taxa (N : Network Bool) : N.reticulation ≠ 1 := by
  classical
  let _ := Fintype.ofFinite N.V
  let _ : Nontrivial N.V := ⟨⟨(N.label false).val, (N.label true).val,
    fun e => Bool.false_ne_true (N.label.injective (Subtype.ext e))⟩⟩
  let L := Finset.univ.filter fun v => N.graph.degree v ≤ 1
  let I := Finset.univ.filter fun v => ¬ N.graph.degree v ≤ 1
  have hl : L.card = 2 := by
    have e := Fintype.card_congr N.label
    simpa [L, Fintype.card_subtype, SimpleGraph.ncard_neighborSet] using e.symm
  have split : L.card + I.card = Fintype.card N.V :=
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) _)
  have h₁ (v) (hv : v ∈ L) : N.graph.degree v = 1 := by
    have hp := N.connected.preconnected.degree_pos_of_nontrivial v
    have hle : N.graph.degree v ≤ 1 := (Finset.mem_filter.mp hv).2
    omega
  have h₃ (v) (hv : v ∈ I) : N.graph.degree v = 3 := by
    have hp := (Finset.mem_filter.mp hv).2
    simpa only [SimpleGraph.ncard_neighborSet] using N.binary v
      (by rw [SimpleGraph.ncard_neighborSet]; exact Nat.lt_of_not_ge hp)
  have hs₁ : (∑ v ∈ L, N.graph.degree v) = L.card := by
    rw [Finset.sum_congr rfl h₁]; simp
  have hs₃ : (∑ v ∈ I, N.graph.degree v) = I.card * 3 := by
    rw [Finset.sum_congr rfl h₃]; simp
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v => N.graph.degree v ≤ 1) (fun v => N.graph.degree v)
  change (∑ v ∈ L, N.graph.degree v) + (∑ v ∈ I, N.graph.degree v) = _ at hs
  rw [hs₁, hs₃, N.graph.sum_degrees_eq_twice_card_edges, N.graph.edgeFinset_card] at hs
  intro hr
  change N.graph.edgeSet.ncard - (Nat.card N.V - 1) = 1 at hr
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hr
  have hv4 : Fintype.card N.V = 4 := by omega
  have hi2 : I.card = 2 := by omega
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hi2
  have ha : a ∈ I := by simp [he]
  have hb : b ∈ I := by simp [he]
  let x := (N.label false).val
  have hx : N.graph.degree x ≤ 1 := by
    simpa only [x, SimpleGraph.ncard_neighborSet] using (N.label false).property
  have adj (v) (hv : v ∈ I) : v ∈ N.graph.neighborFinset x := by
    have hd := h₃ v hv
    have hu := (N.graph.degree_eq_card_sub_one v).mp (by omega)
    exact (N.graph.mem_neighborFinset x v).mpr ((hu (by rintro rfl; omega)).symm)
  exact hab ((Finset.card_le_one.mp hx) a (adj a ha) b (adj b hb))


open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)

/-- An unrooted binary phylogenetic tree on `X`, including the isolated vertex when `X` has
just one taxon. Otherwise this is the existing graph tree with degree-one labeled leaves.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
inductive PhyloTree (X : Type) : Type 1 where
  /-- A single isolated vertex labeled by the only taxon `x`.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  | singleton (x : X) (only : ∀ y, y = x)
  /-- A finite graph tree with degree-one labeled leaves and all other vertices of degree three.

  Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
  | ofGraph (T : UnrootedBinaryTree X)

/-- If `x` is the only taxon, no tree with degree-one labeled leaves and degree-three internal
vertices exists. Such a graph has a neighbor of its labeled leaf and therefore at least two
leaves. The isolated one-taxon tree instead has degree zero.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2; derived here from the
two-leaf property of finite nontrivial trees. -/
theorem PhyloTree.isEmpty_graph_on_singleton {X : Type} (x : X) (only : ∀ y, y = x) :
    IsEmpty (UnrootedBinaryTree X) := by
  classical
  refine ⟨fun T => ?_⟩
  have d := (T.label x).property
  obtain ⟨w, hw⟩ := (T.G.degree_pos_iff_exists_adj (T.label x).val).mp (by omega)
  let _ : Nontrivial T.V := ⟨⟨_, w, hw.ne⟩⟩
  obtain ⟨u, v, huv, du, dv⟩ := T.isTree.exists_ne_and_degree_eq_one
  have h : T.label.symm ⟨u, du⟩ = T.label.symm ⟨v, dv⟩ := (only _).trans (only _).symm
  exact huv (congrArg Subtype.val (T.label.symm.injective h))

/-- TBR distance on the full domain of binary phylogenetic trees with the same finite label set
`X`. For two graph trees it is their usual minimum number of bisections and reconnections. On a
one-taxon set there is only the isolated vertex, hence the distance is zero; a singleton and a
graph tree cannot coexist on the same labels.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 and Theorem 4.2;
B. L. Allen and M. Steel, doi:10.1007/s00026-001-8006-8, Definition 2.6. -/
noncomputable def PhyloTree.tbrDist {X : Type} [Fintype X] [DecidableEq X] :
    PhyloTree X → PhyloTree X → ℕ
  | .ofGraph T, .ofGraph U =>
    WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted.tbrDist T U
  | .singleton _ _, .singleton _ _ => 0
  | .singleton x hx, .ofGraph T | .ofGraph T, .singleton x hx =>
    False.elim ((PhyloTree.isEmpty_graph_on_singleton x hx).false T)

/-- Two graph trees on the same finite taxon set retain exactly their original TBR distance
when regarded as trees in the enlarged domain.

Sources: Allen and Steel, doi:10.1007/s00026-001-8006-8, Definition 2.6. -/
theorem PhyloTree.tbrDist_ofGraph {X : Type} [Fintype X] [DecidableEq X]
    (T U : UnrootedBinaryTree X) :
    (ofGraph T).tbrDist (ofGraph U) =
      WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted.tbrDist T U := rfl

/-- A drawing of a singleton is its sole labeled leaf. A drawing of a graph tree is identified
with that tree by a label-preserving component image spanning the entire graph.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2. -/
def PhyloTree.Draws {X : Type} : PhyloTree X → PlaneTree X → Prop
  | .singleton x _, t => t = .leaf x
  | .ofGraph T, t => (Network.ofTree T).ComponentImage t Set.univ

/-- For any two presentations of the one-taxon tree on a finite `X`, the TBR distance equals
the minimum cherry-picking weight for their leaf drawings. Both are zero: no move is necessary
and the last leaf costs nothing.

Sources: Huber, Linz and Moulton, doi:10.46298/dmtcs.11633, §2 and Theorem 4.2. -/
theorem PhyloTree.tbrDist_singleton_eq_minimumWeight {X : Type} [Fintype X] [DecidableEq X]
    (x y : X) (hx : ∀ z, z = x) (hy : ∀ z, z = y) :
    (singleton x hx).tbrDist (singleton y hy) =
      minimumWeight Finset.univ ({.leaf x} : Drawing X) {.leaf y} := by
  have hyx := hx y
  subst y
  have hu : (Finset.univ : Finset X) = {x} := Finset.ext fun z => by simp [hx z]
  rw [hu]
  change 0 = minimumWeight {x} _ _
  symm
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  exact ⟨[], x, Picking.last x, rfl⟩

end Phylogenetics.CherryPicking
