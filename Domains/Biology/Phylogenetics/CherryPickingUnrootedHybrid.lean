/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress
public import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Finset.Card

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
  | last (z : α) : Picking {z} {.leaf z} {.leaf z} [] z
  | delete {S F G xs z x} (hx : x ∈ S)
      (h : (∃ y, IsCherry F x y ∧ IsCherry G x y) ∨ isolated F x ∨ isolated G x)
      (tail : Picking (S.erase x) (eraseLeaf F x) (eraseLeaf G x) xs z) :
      Picking S F G ((x, false) :: xs) z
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
    simp [List.countP_cons]
    omega
  | cut _ _ _ ih =>
    simp [List.countP_cons]
    omega

omit [DecidableEq α] in
private theorem labels_glue (l r : Option (PlaneTree α)) :
    labels (asForest (glue l r)) = labels (asForest l) + labels (asForest r) := by
  cases l <;> cases r <;> simp [labels, asForest, glue, PlaneTree.leaves]

omit [DecidableEq α] in
private theorem labels_keep (P : α → Prop) [DecidablePred P] (t : PlaneTree α) :
    labels (asForest (keep P t)) = t.leaves.filter P := by
  induction t with
  | leaf x => by_cases hx : P x <;> simp [keep, hx, labels, asForest, PlaneTree.leaves]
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

end Phylogenetics.CherryPicking
