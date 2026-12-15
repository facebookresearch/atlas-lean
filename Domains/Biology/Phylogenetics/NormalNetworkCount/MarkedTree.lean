/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction

/-!
# Vertex-labelled Motzkin trees with marked unary vertices

A marked tree is a rooted tree whose vertices carry distinct natural-number labels and are
leaves, binary vertices or unary vertices; every unary vertex carries a mark. The two children
of a binary vertex are unordered: a canonical tree lists them by increasing root label.
A tree avoids a relation `F` on marks when no marked vertex with mark `x` lies above a marked
vertex with mark `y` such that `F x y`.

The exponential generating function of the trees whose marks are exactly `X` and that avoid
`F` satisfies a recursion over the subsets of `X`; the pure binary trees (`X = ∅`) satisfy
`B = z + z B² / 2`.

## Main definitions

* `MarkedTree`, with `MarkedTree.root`, `MarkedTree.labels`, `MarkedTree.marks`,
  `MarkedTree.Canonical` and `MarkedTree.Avoids`;
* `markedTrees`, `markedTreeCount` and `markedTreeEGF`: the trees with given labels and marks
  avoiding a relation, their number and their exponential generating function.

## Main results

* `markedTrees_finite` and `card_markedTrees`: finiteness, and the count depends only on the
  number of labels;
* `markedTreeEGF_empty` and `markedTreeEGF_rec`: the recursion;
* `markedTreeEGF_congr` and `markedTreeEGF_map`: only the relation on the marks used matters,
  and renaming the marks changes nothing.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

-- Vertex-labelled Motzkin trees whose unary vertices carry marks from `μ`.
inductive MarkedTree (μ : Type) : Type where
  | leaf (v : ℕ)
  | node (v : ℕ) (l r : MarkedTree μ)
  | mark (m : μ) (v : ℕ) (c : MarkedTree μ)
  deriving DecidableEq

namespace MarkedTree

variable {μ : Type}

-- The label of the root.
def root : MarkedTree μ → ℕ
  | leaf v => v
  | node v _ _ => v
  | mark _ v _ => v

-- All labels, in preorder.
def labels : MarkedTree μ → List ℕ
  | leaf v => [v]
  | node v l r => v :: (l.labels ++ r.labels)
  | mark _ v c => v :: c.labels

-- All marks, in preorder.
def marks : MarkedTree μ → List μ
  | leaf _ => []
  | node _ l r => l.marks ++ r.marks
  | mark m _ c => m :: c.marks

-- The children of every binary vertex are listed by increasing root label.
def Canonical : MarkedTree μ → Prop
  | leaf _ => True
  | node _ l r => l.root < r.root ∧ l.Canonical ∧ r.Canonical
  | mark _ _ c => c.Canonical

-- No vertex marked `x` lies above a vertex marked `y` with `F x y`.
def Avoids (F : μ → μ → Prop) : MarkedTree μ → Prop
  | leaf _ => True
  | node _ l r => l.Avoids F ∧ r.Avoids F
  | mark m _ c => (∀ y ∈ c.marks, ¬ F m y) ∧ c.Avoids F

end MarkedTree

-- The canonical marked trees with label set `S` and mark set `X`, each label and mark used once,
-- avoiding `F`.
def markedTrees {μ : Type} [DecidableEq μ] (F : μ → μ → Prop) (X : Finset μ) (S : Finset ℕ) :
    Set (MarkedTree μ) :=
  {t | t.labels.Nodup ∧ t.labels.toFinset = S ∧ t.marks.Nodup ∧ t.marks.toFinset = X ∧
    t.Canonical ∧ t.Avoids F}

-- Their number on the labels `0, …, n - 1`.
noncomputable def markedTreeCount {μ : Type} [DecidableEq μ]
    (F : μ → μ → Prop) (X : Finset μ) (n : ℕ) : ℕ :=
  Nat.card (markedTrees F X (Finset.range n))

-- Their exponential generating function.
noncomputable def markedTreeEGF {μ : Type} [DecidableEq μ] (F : μ → μ → Prop) (X : Finset μ) :
    PowerSeries ℚ :=
  PowerSeries.mk fun n => (markedTreeCount F X n : ℚ) / n.factorial

namespace MarkedTree

variable {μ : Type}

private theorem labels_ne_nil (t : MarkedTree μ) : t.labels ≠ [] := by
  cases t <;> simp [labels]

private theorem root_mem_labels (t : MarkedTree μ) : t.root ∈ t.labels := by
  cases t <;> simp [root, labels]

-- Relabel every vertex with `f`.
private def relabel (f : ℕ → ℕ) : MarkedTree μ → MarkedTree μ
  | leaf v => leaf (f v)
  | node v l r => node (f v) (relabel f l) (relabel f r)
  | mark m v c => mark m (f v) (relabel f c)

private theorem root_relabel (f : ℕ → ℕ) (t : MarkedTree μ) :
    (relabel f t).root = f t.root := by
  cases t <;> rfl

private theorem labels_relabel (f : ℕ → ℕ) (t : MarkedTree μ) :
    (relabel f t).labels = t.labels.map f := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [relabel, labels, hl, hr]
  | mark m v c hc => simp [relabel, labels, hc]

private theorem marks_relabel (f : ℕ → ℕ) (t : MarkedTree μ) :
    (relabel f t).marks = t.marks := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [relabel, marks, hl, hr]
  | mark m v c hc => simp [relabel, marks, hc]

private theorem avoids_relabel (F : μ → μ → Prop) (f : ℕ → ℕ) (t : MarkedTree μ) :
    (relabel f t).Avoids F ↔ t.Avoids F := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [relabel, Avoids, hl, hr]
  | mark m v c hc => simp [relabel, Avoids, hc, marks_relabel]

private theorem canonical_relabel (f : ℕ → ℕ) (t : MarkedTree μ)
    (hf : StrictMonoOn f {x | x ∈ t.labels}) : (relabel f t).Canonical ↔ t.Canonical := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr =>
    have hl' : StrictMonoOn f {x | x ∈ l.labels} := hf.mono fun x hx => by simp_all [labels]
    have hr' : StrictMonoOn f {x | x ∈ r.labels} := hf.mono fun x hx => by simp_all [labels]
    simp only [relabel, Canonical, root_relabel, hl hl', hr hr']
    rw [hf.lt_iff_lt (by simp [labels, root_mem_labels]) (by simp [labels, root_mem_labels])]
  | mark m v c hc => exact hc (hf.mono fun x hx => by simp_all [labels])

private theorem relabel_relabel (f g : ℕ → ℕ) (t : MarkedTree μ) :
    relabel g (relabel f t) = relabel (g ∘ f) t := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [relabel, hl, hr]
  | mark m v c hc => simp [relabel, hc]

private theorem relabel_eq_self (f : ℕ → ℕ) (t : MarkedTree μ) (h : ∀ x ∈ t.labels, f x = x) :
    relabel f t = t := by
  induction t with
  | leaf v => simp [relabel, h v (by simp [labels])]
  | node v l r hl hr =>
    simp only [labels, List.mem_cons, List.mem_append] at h
    rw [relabel, h v (Or.inl rfl), hl fun x hx => h x (Or.inr (Or.inl hx)),
      hr fun x hx => h x (Or.inr (Or.inr hx))]
  | mark m v c hc =>
    simp only [labels, List.mem_cons] at h
    rw [relabel, h v (Or.inl rfl), hc fun x hx => h x (Or.inr hx)]

-- Trees with at most `k` vertices, labels in `S` and marks in `X`.
private def bounded (X : Finset μ) (S : Finset ℕ) (k : ℕ) : Set (MarkedTree μ) :=
  {t | t.labels.length ≤ k ∧ (∀ v ∈ t.labels, v ∈ S) ∧ ∀ m ∈ t.marks, m ∈ X}

private theorem bounded_finite (X : Finset μ) (S : Finset ℕ) (k : ℕ) :
    (bounded X S k).Finite := by
  induction k with
  | zero =>
    refine Set.finite_empty.subset fun t ht => ?_
    exact t.labels_ne_nil (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 ht.1))
  | succ k ih =>
    refine (((S.finite_toSet.image leaf).union
      ((S.finite_toSet.prod (ih.prod ih)).image fun p => node p.1 p.2.1 p.2.2)).union
      ((X.finite_toSet.prod (S.finite_toSet.prod ih)).image
        fun p => mark p.1 p.2.1 p.2.2)).subset ?_
    rintro (v | ⟨v, l, r⟩ | ⟨m, v, c⟩) ⟨hk, hS, hX⟩
    · exact Or.inl (Or.inl ⟨v, hS v (by simp [labels]), rfl⟩)
    · simp only [labels, marks, List.length_cons, List.length_append, List.mem_cons,
        List.mem_append, or_imp, forall_and, forall_eq] at hk hS hX
      refine Or.inl (Or.inr ⟨(v, l, r), ⟨hS.1, ⟨?_, hS.2.1, hX.1⟩, ⟨?_, hS.2.2, hX.2⟩⟩, rfl⟩) <;>
        dsimp only <;> omega
    · simp only [labels, marks, List.length_cons, List.mem_cons, forall_eq_or_imp] at hk hS hX
      refine Or.inr ⟨(m, v, c), ⟨hX.1, hS.1, ⟨?_, hS.2, hX.2⟩⟩, rfl⟩
      dsimp only
      omega

private theorem avoids_congr (F G : μ → μ → Prop) (t : MarkedTree μ)
    (h : ∀ x ∈ t.marks, ∀ y ∈ t.marks, (F x y ↔ G x y)) : t.Avoids F ↔ t.Avoids G := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr =>
    simp only [marks, List.mem_append] at h
    simp only [Avoids]
    rw [hl fun x hx y hy => h x (Or.inl hx) y (Or.inl hy),
      hr fun x hx y hy => h x (Or.inr hx) y (Or.inr hy)]
  | mark m v c hc =>
    simp only [marks, List.mem_cons] at h
    simp only [Avoids]
    rw [hc fun x hx y hy => h x (Or.inr hx) y (Or.inr hy)]
    exact and_congr_left' (forall₂_congr fun y hy => not_congr (h m (Or.inl rfl) y (Or.inr hy)))

-- Rename every mark with `e`.
private def remark {ν : Type} (e : μ → ν) : MarkedTree μ → MarkedTree ν
  | leaf v => leaf v
  | node v l r => node v (remark e l) (remark e r)
  | mark m v c => mark (e m) v (remark e c)

private theorem labels_remark {ν : Type} (e : μ → ν) (t : MarkedTree μ) :
    (remark e t).labels = t.labels := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [remark, labels, hl, hr]
  | mark m v c hc => simp [remark, labels, hc]

private theorem marks_remark {ν : Type} (e : μ → ν) (t : MarkedTree μ) :
    (remark e t).marks = t.marks.map e := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [remark, marks, hl, hr]
  | mark m v c hc => simp [remark, marks, hc]

private theorem canonical_remark {ν : Type} (e : μ → ν) (t : MarkedTree μ) :
    (remark e t).Canonical ↔ t.Canonical := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr =>
    have hroot : ∀ s : MarkedTree μ, (remark e s).root = s.root := fun s => by cases s <;> rfl
    simp only [remark, Canonical, hl, hr, hroot]
  | mark m v c hc => exact hc

private theorem avoids_remark {ν : Type} (F : μ → μ → Prop) (G : ν → ν → Prop) (e : μ → ν)
    (t : MarkedTree μ) (h : ∀ x ∈ t.marks, ∀ y ∈ t.marks, (F x y ↔ G (e x) (e y))) :
    (remark e t).Avoids G ↔ t.Avoids F := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr =>
    simp only [marks, List.mem_append] at h
    simp only [remark, Avoids]
    rw [hl fun x hx y hy => h x (Or.inl hx) y (Or.inl hy),
      hr fun x hx y hy => h x (Or.inr hx) y (Or.inr hy)]
  | mark m v c hc =>
    simp only [marks, List.mem_cons] at h
    simp only [remark, Avoids, marks_remark, List.forall_mem_map]
    rw [hc fun x hx y hy => h x (Or.inr hx) y (Or.inr hy)]
    exact and_congr_left' (forall₂_congr fun y hy =>
      not_congr (h m (Or.inl rfl) y (Or.inr hy)).symm)

private theorem remark_remark {ν ξ : Type} (e : μ → ν) (e' : ν → ξ) (t : MarkedTree μ) :
    remark e' (remark e t) = remark (e' ∘ e) t := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [remark, hl, hr]
  | mark m v c hc => simp [remark, hc]

private theorem remark_id (t : MarkedTree μ) : remark id t = t := by
  induction t with
  | leaf v => rfl
  | node v l r hl hr => simp [remark, hl, hr]
  | mark m v c hc => simp [remark, hc]

end MarkedTree

open MarkedTree

section Interface

variable {μ : Type} [DecidableEq μ] (F : μ → μ → Prop)

-- Finiteness.
theorem markedTrees_finite (X : Finset μ) (S : Finset ℕ) : (markedTrees F X S).Finite := by
  refine (bounded_finite X S S.card).subset ?_
  rintro t ⟨hl, hS, -, hX, -, -⟩
  refine ⟨?_, fun v hv => ?_, fun m hm => ?_⟩
  · rw [← hS, List.toFinset_card_of_nodup hl]
  · rw [← hS]
    exact List.mem_toFinset.2 hv
  · rw [← hX]
    exact List.mem_toFinset.2 hm

private theorem relabel_mapsTo (X : Finset μ) (S S' : Finset ℕ) (f g : ℕ → ℕ)
    (hf : StrictMonoOn f S) (hfm : ∀ x ∈ S, f x ∈ S') (hgm : ∀ y ∈ S', g y ∈ S)
    (hfg : ∀ y ∈ S', f (g y) = y) :
    Set.MapsTo (relabel f) (markedTrees F X S) (markedTrees F X S') := by
  rintro t ⟨hl, hS, hm, hX, hc, ha⟩
  have hsub : ∀ x ∈ t.labels, x ∈ S := fun x hx => hS ▸ List.mem_toFinset.2 hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [labels_relabel]
    exact hl.map_on fun x hx y hy h => hf.injOn (hsub x hx) (hsub y hy) h
  · rw [labels_relabel]
    ext y
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hfm x (hsub x hx)
    · intro hy
      refine ⟨g y, List.mem_toFinset.1 ?_, hfg y hy⟩
      rw [hS]
      exact hgm y hy
  · rwa [marks_relabel]
  · rwa [marks_relabel]
  · rwa [canonical_relabel _ _ (hf.mono fun x hx => hsub x hx)]
  · rwa [avoids_relabel]

private theorem relabel_leftInvOn (X : Finset μ) (S : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ S, g (f x) = x) :
    Set.LeftInvOn (relabel g) (relabel f) (markedTrees F X S) := by
  intro t ht
  rw [relabel_relabel]
  exact relabel_eq_self _ _ fun x hx => h x (ht.2.1 ▸ List.mem_toFinset.2 hx)

-- The count depends only on the number of labels.
theorem card_markedTrees (X : Finset μ) (S : Finset ℕ) :
    Nat.card (markedTrees F X S) = markedTreeCount F X S.card := by
  let e := S.orderIsoOfFin rfl
  let f : ℕ → ℕ := fun x => if h : x ∈ S then (e.symm ⟨x, h⟩ : ℕ) else 0
  let g : ℕ → ℕ := fun y => if h : y < S.card then (e ⟨y, h⟩ : ℕ) else 0
  have hf : StrictMonoOn f S := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [f, hx, hy, dite_true]
    exact e.symm.strictMono (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy
  have hg : StrictMonoOn g (Finset.range S.card) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    simp only [g, hx, hy, dite_true]
    exact e.strictMono (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy
  have hfm : ∀ x ∈ S, f x ∈ Finset.range S.card := fun x hx => by
    simp [f, hx]
  have hgm : ∀ y ∈ Finset.range S.card, g y ∈ S := fun y hy => by
    simp only [Finset.mem_range] at hy
    simp [g, hy]
  have hgf : ∀ x ∈ S, g (f x) = x := fun x hx => by
    simp [f, g, hx]
  have hfg : ∀ y ∈ Finset.range S.card, f (g y) = y := fun y hy => by
    simp only [Finset.mem_range] at hy
    simp [f, g, hy]
  exact Nat.card_congr (Set.BijOn.equiv _ (Set.InvOn.bijOn
    ⟨relabel_leftInvOn F X S f g hgf, relabel_leftInvOn F X _ g f hfg⟩
    (relabel_mapsTo F X S _ f g hf hfm hgm hfg) (relabel_mapsTo F X _ S g f hg hgm hfm hgf)))

-- The trees as a finite set.
private noncomputable def tf (X : Finset μ) (S : Finset ℕ) : Finset (MarkedTree μ) :=
  (markedTrees_finite F X S).toFinset

private theorem mem_tf {X : Finset μ} {S : Finset ℕ} {t : MarkedTree μ} :
    t ∈ tf F X S ↔ t ∈ markedTrees F X S :=
  Set.Finite.mem_toFinset _

private theorem card_tf (X : Finset μ) (S : Finset ℕ) :
    (tf F X S).card = markedTreeCount F X S.card := by
  rw [← card_markedTrees, Nat.card_eq_card_finite_toFinset (markedTrees_finite F X S)]
  rfl

private theorem root_mem {X : Finset μ} {S : Finset ℕ} {t : MarkedTree μ}
    (ht : t ∈ markedTrees F X S) : t.root ∈ S :=
  ht.2.1 ▸ List.mem_toFinset.2 t.root_mem_labels

private theorem leaf_mem (X : Finset μ) (S : Finset ℕ) (v : ℕ) :
    leaf v ∈ markedTrees F X S ↔ S = {v} ∧ X = ∅ := by
  simp [markedTrees, labels, marks, Canonical, Avoids, eq_comm]

private theorem node_mem (X : Finset μ) (S : Finset ℕ) (v : ℕ) (l r : MarkedTree μ) :
    node v l r ∈ markedTrees F X S ↔ v ∈ S ∧ ∃ X₁ ⊆ X, ∃ S₁ ⊆ S.erase v,
      l ∈ markedTrees F X₁ S₁ ∧ r ∈ markedTrees F (X \ X₁) (S.erase v \ S₁) ∧
        l.root < r.root := by
  simp only [markedTrees, Set.mem_ofPred_eq, labels, marks, Canonical, Avoids, List.nodup_cons,
    List.nodup_append, List.mem_append, List.toFinset_cons, List.toFinset_append, not_or]
  constructor
  · rintro ⟨⟨⟨hvl, hvr⟩, hl, hr, hlr⟩, hS, ⟨hml, hmr, hmlr⟩, hX, ⟨hroot, hcl, hcr⟩, hal, har⟩
    have hdl : Disjoint l.labels.toFinset r.labels.toFinset := Finset.disjoint_left.2
      fun a ha hb => hlr a (List.mem_toFinset.1 ha) a (List.mem_toFinset.1 hb) rfl
    have hdm : Disjoint l.marks.toFinset r.marks.toFinset := Finset.disjoint_left.2
      fun a ha hb => hmlr a (List.mem_toFinset.1 ha) a (List.mem_toFinset.1 hb) rfl
    have hv : v ∉ l.labels.toFinset ∪ r.labels.toFinset := by simp [hvl, hvr]
    have hSe : S.erase v = l.labels.toFinset ∪ r.labels.toFinset := by
      rw [← hS, Finset.erase_insert hv]
    refine ⟨hS ▸ Finset.mem_insert_self _ _, l.marks.toFinset, hX ▸ Finset.subset_union_left,
      l.labels.toFinset, hSe ▸ Finset.subset_union_left, ⟨hl, rfl, hml, rfl, hcl, hal⟩,
      ⟨hr, ?_, hmr, ?_, hcr, har⟩, hroot⟩
    · rw [hSe, Finset.union_sdiff_cancel_left hdl]
    · rw [← hX, Finset.union_sdiff_cancel_left hdm]
  · rintro ⟨hv, X₁, hX₁, S₁, hS₁, ⟨hl, rfl, hml, rfl, hcl, hal⟩, ⟨hr, hrS, hmr, hrX, hcr, har⟩,
      hroot⟩
    have hlS : ∀ a ∈ l.labels, a ∈ S.erase v := fun a ha => hS₁ (List.mem_toFinset.2 ha)
    have hrS' : ∀ a ∈ r.labels, a ∈ S.erase v \ l.labels.toFinset := fun a ha =>
      hrS ▸ List.mem_toFinset.2 ha
    have hrX' : ∀ a ∈ r.marks, a ∈ X \ l.marks.toFinset := fun a ha =>
      hrX ▸ List.mem_toFinset.2 ha
    refine ⟨⟨⟨fun h => ?_, fun h => ?_⟩, hl, hr, fun a ha b hb hab => ?_⟩, ?_,
      ⟨hml, hmr, fun a ha b hb hab => ?_⟩, ?_, ⟨hroot, hcl, hcr⟩, hal, har⟩
    · simpa using hlS v h
    · simpa using (Finset.mem_sdiff.1 (hrS' v h)).1
    · subst hab
      exact (Finset.mem_sdiff.1 (hrS' a hb)).2 (List.mem_toFinset.2 ha)
    · rw [hrS, Finset.union_sdiff_of_subset hS₁, Finset.insert_erase hv]
    · subst hab
      exact (Finset.mem_sdiff.1 (hrX' a hb)).2 (List.mem_toFinset.2 ha)
    · rw [hrX, Finset.union_sdiff_of_subset hX₁]

private theorem mark_mem (X : Finset μ) (S : Finset ℕ) (m : μ) (v : ℕ) (c : MarkedTree μ) :
    mark m v c ∈ markedTrees F X S ↔ m ∈ X ∧ (∀ y ∈ X.erase m, ¬ F m y) ∧ v ∈ S ∧
      c ∈ markedTrees F (X.erase m) (S.erase v) := by
  simp only [markedTrees, Set.mem_ofPred_eq, labels, marks, Canonical, Avoids, List.nodup_cons,
    List.toFinset_cons]
  constructor
  · rintro ⟨⟨hv, hl⟩, hS, ⟨hm, hml⟩, hX, hc, hF, ha⟩
    have hSe : S.erase v = c.labels.toFinset := by
      rw [← hS, Finset.erase_insert (by simpa using hv)]
    have hXe : X.erase m = c.marks.toFinset := by
      rw [← hX, Finset.erase_insert (by simpa using hm)]
    refine ⟨hX ▸ Finset.mem_insert_self _ _, fun y hy => hF y ?_, hS ▸ Finset.mem_insert_self _ _,
      hl, hSe.symm, hml, hXe.symm, hc, ha⟩
    rw [hXe] at hy
    exact List.mem_toFinset.1 hy
  · rintro ⟨hm, hF, hv, hl, hS, hml, hX, hc, ha⟩
    refine ⟨⟨fun h => ?_, hl⟩, ?_, ⟨fun h => ?_, hml⟩, ?_, hc,
      fun y hy => hF y (hX ▸ List.mem_toFinset.2 hy), ha⟩
    · have := hS ▸ List.mem_toFinset.2 h
      simp at this
    · rw [hS, Finset.insert_erase hv]
    · have := hX ▸ List.mem_toFinset.2 h
      simp at this
    · rw [hX, Finset.insert_erase hm]

-- Ordered pairs of subtrees on `(X₁, S₁)` and `(X \ X₁, T \ S₁)`, the smaller root first.
private noncomputable def pairs (X X₁ : Finset μ) (T S₁ : Finset ℕ) :
    Finset (MarkedTree μ × MarkedTree μ) :=
  (tf F X₁ S₁ ×ˢ tf F (X \ X₁) (T \ S₁)).filter fun p => p.1.root < p.2.root

-- The trees with a leaf, a binary or a marked root.
private noncomputable def leafPart (X : Finset μ) (S : Finset ℕ) : Finset (MarkedTree μ) :=
  if X = ∅ ∧ S.card = 1 then S.image leaf else ∅

private noncomputable def nodePart (X : Finset μ) (S : Finset ℕ) : Finset (MarkedTree μ) :=
  S.biUnion fun v => (X.powerset ×ˢ (S.erase v).powerset).biUnion fun q =>
    (pairs F X q.1 (S.erase v) q.2).image fun p => node v p.1 p.2

private noncomputable def markPart [DecidableRel F] (X : Finset μ) (S : Finset ℕ) :
    Finset (MarkedTree μ) :=
  S.biUnion fun v => (X.filter fun m => ∀ y ∈ X.erase m, ¬ F m y).biUnion fun m =>
    (tf F (X.erase m) (S.erase v)).image (mark m v)

private theorem mem_leafPart (X : Finset μ) (S : Finset ℕ) (t : MarkedTree μ) :
    t ∈ leafPart X S ↔ ∃ v, S = {v} ∧ X = ∅ ∧ leaf v = t := by
  unfold leafPart
  split_ifs with h
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h.2
      rw [Finset.mem_singleton] at hv
      exact ⟨v, hv ▸ rfl, h.1, rfl⟩
    · rintro ⟨v, rfl, -, rfl⟩
      exact ⟨v, Finset.mem_singleton_self v, rfl⟩
  · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    rintro v rfl hX -
    exact h ⟨hX, Finset.card_singleton v⟩

private theorem tf_eq [DecidableRel F] (X : Finset μ) (S : Finset ℕ) :
    tf F X S = leafPart X S ∪ nodePart F X S ∪ markPart F X S := by
  ext t
  rw [mem_tf, Finset.mem_union, Finset.mem_union, mem_leafPart]
  rcases t with v | ⟨v, l, r⟩ | ⟨m, v, c⟩
  · rw [leaf_mem]
    simp only [nodePart, markPart, Finset.mem_biUnion, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, or_false, leaf.injEq]
    exact ⟨fun h => ⟨v, h.1, h.2, rfl⟩, by rintro ⟨w, h1, h2, rfl⟩; exact ⟨h1, h2⟩⟩
  · rw [node_mem]
    simp only [nodePart, markPart, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.mem_powerset, pairs, Finset.mem_filter, mem_tf, Prod.exists, node.injEq,
      reduceCtorEq, and_false, exists_false, or_false, false_or]
    constructor
    · rintro ⟨hv, X₁, hX₁, S₁, hS₁, hl, hr, hroot⟩
      exact ⟨v, hv, X₁, S₁, ⟨hX₁, hS₁⟩, l, r, ⟨⟨hl, hr⟩, hroot⟩, rfl, rfl, rfl⟩
    · rintro ⟨a, ha, X₁, S₁, ⟨hX₁, hS₁⟩, l', r', ⟨⟨hl, hr⟩, hroot⟩, rfl, rfl, rfl⟩
      exact ⟨ha, X₁, hX₁, S₁, hS₁, hl, hr, hroot⟩
  · rw [mark_mem]
    simp only [nodePart, markPart, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      mem_tf, mark.injEq, reduceCtorEq, and_false, exists_false, or_false, false_or]
    constructor
    · rintro ⟨hm, hF, hv, hc⟩
      exact ⟨v, hv, m, ⟨hm, hF⟩, c, hc, rfl, rfl, rfl⟩
    · rintro ⟨a, ha, m', ⟨hm, hF⟩, c', hc, rfl, rfl, rfl⟩
      exact ⟨hm, hF, ha, hc⟩

private theorem card_leafPart (X : Finset μ) (S : Finset ℕ) :
    (leafPart X S).card = if X = ∅ ∧ S.card = 1 then 1 else 0 := by
  unfold leafPart
  split_ifs with h
  · rw [Finset.card_image_of_injective _ fun a b hab => leaf.inj hab, h.2]
  · rfl

private theorem card_nodePart (X : Finset μ) (S : Finset ℕ) :
    (nodePart F X S).card = ∑ v ∈ S, ∑ q ∈ X.powerset ×ˢ (S.erase v).powerset,
      (pairs F X q.1 (S.erase v) q.2).card := by
  rw [nodePart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      refine Finset.card_image_of_injective _ fun p p' h => ?_
      simp only [node.injEq, true_and] at h
      exact Prod.ext h.1 h.2
    · intro q _ q' _ hq
      refine Finset.disjoint_left.2 fun t ht ht' => hq ?_
      simp only [Finset.mem_image, pairs, Finset.mem_filter, Finset.mem_product, mem_tf] at ht ht'
      obtain ⟨p, ⟨⟨hp1, -⟩, -⟩, rfl⟩ := ht
      obtain ⟨p', ⟨⟨hp1', -⟩, -⟩, h⟩ := ht'
      simp only [node.injEq, true_and] at h
      rw [h.1] at hp1'
      exact Prod.ext (hp1.2.2.2.1.symm.trans hp1'.2.2.2.1) (hp1.2.1.symm.trans hp1'.2.1)
  · intro v _ v' _ hv
    refine Finset.disjoint_left.2 fun t ht ht' => hv ?_
    simp only [Finset.mem_biUnion, Finset.mem_image] at ht ht'
    obtain ⟨q, -, p, -, rfl⟩ := ht
    obtain ⟨q', -, p', -, h⟩ := ht'
    simp only [node.injEq] at h
    exact h.1.symm

private theorem card_markPart [DecidableRel F] (X : Finset μ) (S : Finset ℕ) :
    (markPart F X S).card = ∑ v ∈ S, ∑ m ∈ X with ∀ y ∈ X.erase m, ¬ F m y,
      (tf F (X.erase m) (S.erase v)).card := by
  rw [markPart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      refine Finset.card_image_of_injective _ fun c c' h => ?_
      simp only [mark.injEq, true_and] at h
      exact h
    · intro m _ m' _ hm
      refine Finset.disjoint_left.2 fun t ht ht' => hm ?_
      simp only [Finset.mem_image] at ht ht'
      obtain ⟨c, -, rfl⟩ := ht
      obtain ⟨c', -, h⟩ := ht'
      simp only [mark.injEq] at h
      exact h.1.symm
  · intro v _ v' _ hv
    refine Finset.disjoint_left.2 fun t ht ht' => hv ?_
    simp only [Finset.mem_biUnion, Finset.mem_image] at ht ht'
    obtain ⟨m, -, c, -, rfl⟩ := ht
    obtain ⟨m', -, c', -, h⟩ := ht'
    simp only [mark.injEq] at h
    exact h.2.1.symm

private theorem card_pairs_add (X X₁ : Finset μ) (T S₁ : Finset ℕ) (hX : X₁ ⊆ X)
    (hT : S₁ ⊆ T) :
    (pairs F X X₁ T S₁).card + (pairs F X (X \ X₁) T (T \ S₁)).card =
      (tf F X₁ S₁).card * (tf F (X \ X₁) (T \ S₁)).card := by
  rw [← Finset.card_product, ← Finset.card_filter_add_card_filter_not
    (s := tf F X₁ S₁ ×ˢ tf F (X \ X₁) (T \ S₁)) (fun p => p.1.root < p.2.root)]
  congr 1
  rw [pairs, Finset.sdiff_sdiff_eq_self hX, Finset.sdiff_sdiff_eq_self hT]
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Prod.fst_swap,
      Prod.snd_swap] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, not_lt.2 h.2.le⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Prod.fst_swap,
      Prod.snd_swap] at h ⊢
    refine ⟨⟨h.1.2, h.1.1⟩, lt_of_le_of_ne (not_lt.1 h.2) fun he => ?_⟩
    have ha := root_mem F ((mem_tf F).1 h.1.1)
    have hb := root_mem F ((mem_tf F).1 h.1.2)
    rw [he] at hb
    exact (Finset.mem_sdiff.1 hb).2 ha
  · intro p _
    rfl
  · intro p _
    rfl

private theorem two_mul_sum_pairs (X : Finset μ) (T : Finset ℕ) :
    2 * ∑ q ∈ X.powerset ×ˢ T.powerset, (pairs F X q.1 T q.2).card =
      ∑ q ∈ X.powerset ×ˢ T.powerset, (tf F q.1 q.2).card * (tf F (X \ q.1) (T \ q.2)).card := by
  have hσ : ∑ q ∈ X.powerset ×ˢ T.powerset, (pairs F X (X \ q.1) T (T \ q.2)).card =
      ∑ q ∈ X.powerset ×ˢ T.powerset, (pairs F X q.1 T q.2).card := by
    refine Finset.sum_nbij' (fun q => (X \ q.1, T \ q.2)) (fun q => (X \ q.1, T \ q.2))
      ?_ ?_ ?_ ?_ fun q _ => rfl
    · intro q _
      simp [Finset.sdiff_subset]
    · intro q _
      simp [Finset.sdiff_subset]
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_powerset] at hq
      rw [Finset.sdiff_sdiff_eq_self hq.1, Finset.sdiff_sdiff_eq_self hq.2]
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_powerset] at hq
      rw [Finset.sdiff_sdiff_eq_self hq.1, Finset.sdiff_sdiff_eq_self hq.2]
  rw [two_mul]
  nth_rewrite 2 [← hσ]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_product, Finset.mem_powerset] at hq
  exact card_pairs_add F X q.1 T q.2 hq.1 hq.2

private theorem card_tf_rec [DecidableRel F] (X : Finset μ) (S : Finset ℕ) :
    2 * (tf F X S).card = (if X = ∅ ∧ S.card = 1 then 2 else 0) +
      ∑ v ∈ S, ∑ q ∈ X.powerset ×ˢ (S.erase v).powerset,
        (tf F q.1 q.2).card * (tf F (X \ q.1) (S.erase v \ q.2)).card +
      2 * ∑ v ∈ S, ∑ m ∈ X with ∀ y ∈ X.erase m, ¬ F m y,
        (tf F (X.erase m) (S.erase v)).card := by
  have h1 : Disjoint (leafPart X S) (nodePart F X S) := by
    refine Finset.disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨v, -, -, rfl⟩ := (mem_leafPart X S t).1 ht
    simp [nodePart] at ht'
  have h2 : Disjoint (leafPart X S ∪ nodePart F X S) (markPart F X S) := by
    refine Finset.disjoint_left.2 fun t ht ht' => ?_
    simp only [markPart, Finset.mem_biUnion, Finset.mem_image] at ht'
    obtain ⟨v, -, m, -, c, -, rfl⟩ := ht'
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨w, -, -, h⟩ := (mem_leafPart X S _).1 ht
      cases h
    · simp [nodePart] at ht
  rw [tf_eq, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, card_leafPart,
    card_nodePart, card_markPart, mul_add, mul_add, Finset.mul_sum]
  congr 2
  · split_ifs <;> rfl
  · exact Finset.sum_congr rfl fun v _ => two_mul_sum_pairs F X (S.erase v)

private theorem sum_powerset_sdiff (T : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ U ∈ T.powerset, f U.card (T \ U).card =
      ∑ U ∈ (Finset.range T.card).powerset, f U.card (T.card - U.card) := by
  calc ∑ U ∈ T.powerset, f U.card (T \ U).card
      = ∑ U ∈ T.powerset, f U.card (T.card - U.card) :=
        Finset.sum_congr rfl fun U hU => by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hU)]
    _ = _ := by
      rw [Finset.sum_powerset_apply_card (fun k => f k (T.card - k)),
        Finset.sum_powerset_apply_card (fun k => f k (T.card - k)), Finset.card_range]

private theorem count_rec [DecidableRel F] (X : Finset μ) (n : ℕ) :
    2 * markedTreeCount F X (n + 1) = (if X = ∅ ∧ n = 0 then 2 else 0) +
      (n + 1) * ∑ Y ∈ X.powerset, ∑ U ∈ (Finset.range n).powerset,
        markedTreeCount F Y U.card * markedTreeCount F (X \ Y) (n - U.card) +
      2 * ((n + 1) *
        ∑ m ∈ X with ∀ y ∈ X.erase m, ¬ F m y, markedTreeCount F (X.erase m) n) := by
  have h := card_tf_rec F X (Finset.range (n + 1))
  rw [card_tf, Finset.card_range] at h
  rw [h]
  have hcard : ∀ v ∈ Finset.range (n + 1), ((Finset.range (n + 1)).erase v).card = n :=
    fun v hv => by rw [Finset.card_erase_of_mem hv, Finset.card_range, Nat.add_sub_cancel]
  congr 1
  · congr 1
    · simp
    · calc _ = ∑ v ∈ Finset.range (n + 1), ∑ Y ∈ X.powerset, ∑ U ∈ (Finset.range n).powerset,
            markedTreeCount F Y U.card * markedTreeCount F (X \ Y) (n - U.card) :=
            Finset.sum_congr rfl fun v hv => ?_
        _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp only [card_tf]
      rw [sum_powerset_sdiff _ (fun a b => markedTreeCount F Y a * markedTreeCount F (X \ Y) b),
        hcard v hv]
  · congr 1
    calc _ = ∑ v ∈ Finset.range (n + 1),
          ∑ m ∈ X with ∀ y ∈ X.erase m, ¬ F m y, markedTreeCount F (X.erase m) n :=
          Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun m _ => by
            rw [card_tf, hcard v hv]
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem count_zero (X : Finset μ) : markedTreeCount F X 0 = 0 := by
  have : markedTrees F X ∅ = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht =>
      t.labels_ne_nil ((List.toFinset_eq_empty_iff _).1 ht.2.1)
  rw [markedTreeCount, Finset.range_zero, this]
  simp

private theorem egf_rec [DecidableRel F] (X : Finset μ) :
    PowerSeries.C 2 * markedTreeEGF F X = PowerSeries.X * (PowerSeries.C (if X = ∅ then 2 else 0) +
      ∑ Y ∈ X.powerset, markedTreeEGF F Y * markedTreeEGF F (X \ Y) +
      PowerSeries.C 2 * ∑ m ∈ X with ∀ y ∈ X.erase m, ¬ F m y, markedTreeEGF F (X.erase m)) := by
  have hmul : ∀ Y, markedTreeEGF F Y * markedTreeEGF F (X \ Y) = PowerSeries.mk fun n =>
      ((∑ U ∈ (Finset.range n).powerset,
        markedTreeCount F Y U.card * markedTreeCount F (X \ Y) (n - U.card) : ℕ) : ℚ) /
          n.factorial :=
    fun Y => (MathlibExt.GraphTheory.TournamentScoreSequenceWanted.egf_mul _ _ _
      fun n => rfl).symm
  simp only [hmul]
  ext n
  rcases n with _ | n
  · simp [markedTreeEGF, count_zero]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [map_add, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
      PowerSeries.coeff_mk, markedTreeEGF]
    have h : (2 * markedTreeCount F X (n + 1) : ℚ) =
        ((if X = ∅ ∧ n = 0 then 2 else 0 : ℕ) : ℚ) +
          ((n : ℚ) + 1) * ∑ Y ∈ X.powerset, ((∑ U ∈ (Finset.range n).powerset,
            markedTreeCount F Y U.card * markedTreeCount F (X \ Y) (n - U.card) : ℕ) : ℚ) +
          2 * (((n : ℚ) + 1) * ∑ m ∈ X with ∀ y ∈ X.erase m, ¬ F m y,
            (markedTreeCount F (X.erase m) n : ℚ)) := by
      exact_mod_cast count_rec F X n
    have hif : ((if X = ∅ ∧ n = 0 then 2 else 0 : ℕ) : ℚ) =
        ((n : ℚ) + 1) * n.factorial * (if n = 0 then if X = ∅ then 2 else 0 else 0) := by
      by_cases hn : n = 0
      · subst hn
        by_cases hX : X = ∅ <;> simp [hX]
      · simp [hn]
    rw [hif] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← Finset.sum_div, ← Finset.sum_div]
    have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    field_simp
    linear_combination h

-- Pure binary trees, `2B = 2z + z B²`.
theorem markedTreeEGF_empty :
    2 * markedTreeEGF F ∅ = 2 * PowerSeries.X + PowerSeries.X * markedTreeEGF F ∅ ^ 2 := by
  classical
  have h := egf_rec F ∅
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_self, Finset.filter_empty,
    Finset.sum_empty, ite_true, mul_zero, add_zero, map_ofNat] at h
  linear_combination h

-- The recursion for a nonempty mark set.
theorem markedTreeEGF_rec [DecidableRel F] (X : Finset μ) (hX : X.Nonempty) :
    2 * markedTreeEGF F X * (1 - PowerSeries.X * markedTreeEGF F ∅) =
      2 * PowerSeries.X *
          ∑ v ∈ X with ∀ y ∈ X.erase v, ¬ F v y, markedTreeEGF F (X.erase v) +
        PowerSeries.X *
          ∑ Y ∈ X.powerset with Y ≠ ∅ ∧ Y ≠ X, markedTreeEGF F Y * markedTreeEGF F (X \ Y) := by
  have h := egf_rec F X
  have hX0 : X ≠ ∅ := hX.ne_empty
  have hpair : {Y ∈ X.powerset | ¬(Y ≠ ∅ ∧ Y ≠ X)} = {∅, X} := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hY⟩
      by_contra h'
      exact hY (not_or.1 h')
    · rintro (rfl | rfl)
      · exact ⟨Finset.empty_subset _, fun h' => h'.1 rfl⟩
      · exact ⟨subset_rfl, fun h' => h'.2 rfl⟩
  rw [← Finset.sum_filter_add_sum_filter_not X.powerset (fun Y => Y ≠ ∅ ∧ Y ≠ X), hpair,
    Finset.sum_pair hX0.symm, Finset.sdiff_empty, Finset.sdiff_self, ite_eq_right hX0, map_zero,
    map_ofNat] at h
  linear_combination h

-- Only the relation on `X` matters.
theorem markedTreeEGF_congr (G : μ → μ → Prop) (X : Finset μ)
    (h : ∀ x ∈ X, ∀ y ∈ X, (F x y ↔ G x y)) : markedTreeEGF F X = markedTreeEGF G X := by
  have key : ∀ t : MarkedTree μ, t.marks.toFinset = X → (t.Avoids F ↔ t.Avoids G) :=
    fun t ht => avoids_congr F G t fun x hx y hy =>
      h x (ht ▸ List.mem_toFinset.2 hx) y (ht ▸ List.mem_toFinset.2 hy)
  have hS : ∀ S, markedTrees F X S = markedTrees G X S := fun S => by
    ext t
    simp only [markedTrees, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨h1, h2, h3, h4, h5, ?_⟩
    exacts [(key t h4).1 h6, (key t h4).2 h6]
  simp only [markedTreeEGF, markedTreeCount, hS]

-- Invariance under renaming the marks.
theorem markedTreeEGF_map {ν : Type} [DecidableEq ν] (e : μ ≃ ν) (G : ν → ν → Prop) (X : Finset μ)
    (h : ∀ x ∈ X, ∀ y ∈ X, (F x y ↔ G (e x) (e y))) :
    markedTreeEGF G (X.map e.toEmbedding) = markedTreeEGF F X := by
  have hto : ∀ S, Set.MapsTo (remark e) (markedTrees F X S)
      (markedTrees G (X.map e.toEmbedding) S) := by
    rintro S t ⟨hl, hS, hm, hX, hc, ha⟩
    have hsub : ∀ x ∈ t.marks, x ∈ X := fun x hx => hX ▸ List.mem_toFinset.2 hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [labels_remark]
    · rwa [labels_remark]
    · rw [marks_remark]
      exact hm.map e.injective
    · rw [marks_remark, ← hX]
      ext y
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map_equiv]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · exact fun hy => ⟨_, hy, e.apply_symm_apply y⟩
    · rwa [canonical_remark]
    · rwa [avoids_remark F G e t fun x hx y hy => h x (hsub x hx) y (hsub y hy)]
  have hback : ∀ S, Set.MapsTo (remark e.symm) (markedTrees G (X.map e.toEmbedding) S)
      (markedTrees F X S) := by
    rintro S t ⟨hl, hS, hm, hX, hc, ha⟩
    have hsub : ∀ x ∈ t.marks, e.symm x ∈ X := fun x hx => by
      have := hX ▸ List.mem_toFinset.2 hx
      simpa using this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [labels_remark]
    · rwa [labels_remark]
    · rw [marks_remark]
      exact hm.map e.symm.injective
    · rw [marks_remark]
      ext x
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hsub y hy
      · intro hx
        refine ⟨e x, ?_, e.symm_apply_apply x⟩
        rw [← List.mem_toFinset, hX]
        simpa using hx
    · rwa [canonical_remark]
    · refine (avoids_remark G F e.symm t fun x hx y hy => ?_).2 ha
      rw [h _ (hsub x hx) _ (hsub y hy), e.apply_symm_apply, e.apply_symm_apply]
  have hcount : ∀ n, markedTreeCount G (X.map e.toEmbedding) n = markedTreeCount F X n :=
    fun n => (Nat.card_congr (Set.BijOn.equiv _ (Set.InvOn.bijOn
      ⟨fun t _ => by rw [remark_remark, e.symm_comp_self, remark_id],
        fun t _ => by rw [remark_remark, e.self_comp_symm, remark_id]⟩
      (hto _) (hback _)))).symm
  simp only [markedTreeEGF, hcount]

end Interface

end Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
