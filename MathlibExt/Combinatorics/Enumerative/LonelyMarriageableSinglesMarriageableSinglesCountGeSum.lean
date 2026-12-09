/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.LonelyMarriageableSingles
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Finpartition.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Enumerative.NoncrossingBlockSingletonCounts

/-!
# Lower bound for the marriageable singles count

For `n ≥ 3`, `marriageableSinglesCount_ge_sum` bounds the marriageable singles count below
by the sum, over pairs of points, of products of singleton-free noncrossing partition counts
on the two arcs between them, where an empty arc counts zero as in the zero-extended binomial
formula `S`.
The construction has exactly two singleton blocks, so its endpoints and arc partitions
are recoverable.

Source: Julien Rouyer and Alain Ninet, *Two New Integer Sequences Related to Crossroads and
Catalan Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.1, Proposition 27.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset NoncrossingPartition

private structure ArcPair (n : ℕ) where
  a : ℕ
  b : ℕ
  hab : a < b
  hb : b < n
  outerPartition : _root_.NoncrossingPartition (n + a - b - 1)
  innerPartition : _root_.NoncrossingPartition (b - a - 1)

private def ArcPair.left {n : ℕ} (d : ArcPair n) : Fin n :=
  ⟨d.a, by have := d.hab; have := d.hb; omega⟩

private def ArcPair.right {n : ℕ} (d : ArcPair n) : Fin n := ⟨d.b, d.hb⟩

private def ArcPair.outer {n : ℕ} (d : ArcPair n) :
    Fin (n + d.a - d.b - 1) ↪o Fin n where
  toFun t := ⟨if t.val < d.a then t.val else t.val + (d.b - d.a + 1), by
    have := t.isLt
    have := d.hab
    have := d.hb
    split_ifs <;> omega⟩
  inj' := by
    intro t u h
    have h := congrArg Fin.val h
    dsimp at h
    split_ifs at h <;> apply Fin.ext <;> omega
  map_rel_iff' := by
    intro t u
    change (if t.val < d.a then t.val else t.val + (d.b - d.a + 1)) ≤
      (if u.val < d.a then u.val else u.val + (d.b - d.a + 1)) ↔ t.val ≤ u.val
    have := d.hab
    split_ifs <;> omega

private def ArcPair.inner {n : ℕ} (d : ArcPair n) : Fin (d.b - d.a - 1) ↪o Fin n where
  toFun t := ⟨d.a + 1 + t.val, by have := t.isLt; have := d.hb; omega⟩
  inj' := by intro t u h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
  map_rel_iff' := by intro t u; change d.a + 1 + t.val ≤ d.a + 1 + u.val ↔ t.val ≤ u.val; omega

private theorem ArcPair.outer_location {n : ℕ} (d : ArcPair n)
    (t : Fin (n + d.a - d.b - 1)) :
    (d.outer t).val < d.a ∨ d.b < (d.outer t).val := by
  change (if t.val < d.a then t.val else t.val + (d.b - d.a + 1)) < d.a ∨
    d.b < (if t.val < d.a then t.val else t.val + (d.b - d.a + 1))
  have := d.hab
  split_ifs <;> omega

private theorem ArcPair.inner_location {n : ℕ} (d : ArcPair n)
    (t : Fin (d.b - d.a - 1)) :
    d.a < (d.inner t).val ∧ (d.inner t).val < d.b := by
  change d.a < d.a + 1 + t.val ∧ d.a + 1 + t.val < d.b
  have := t.isLt
  omega

private theorem ArcPair.cases {n : ℕ} (d : ArcPair n) (x : Fin n) :
    x = d.left ∨ x = d.right ∨
      (∃ t, x = d.outer t) ∨ (∃ t, x = d.inner t) := by
  have := d.hab
  have := d.hb
  have := x.isLt
  by_cases ha : x.val = d.a
  · exact Or.inl (Fin.ext ha)
  by_cases hb : x.val = d.b
  · exact Or.inr (Or.inl (Fin.ext hb))
  by_cases hi : d.a < x.val ∧ x.val < d.b
  · right; right; right
    refine ⟨⟨x.val - d.a - 1, by omega⟩, Fin.ext ?_⟩
    change x.val = d.a + 1 + (x.val - d.a - 1)
    omega
  · right; right; left
    by_cases hx : x.val < d.a
    · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
      change x.val = if x.val < d.a then x.val else x.val + (d.b - d.a + 1)
      simp [hx]
    · refine ⟨⟨x.val - (d.b - d.a + 1), by omega⟩, Fin.ext ?_⟩
      have ht : ¬x.val - (d.b - d.a + 1) < d.a := by omega
      change x.val = if x.val - (d.b - d.a + 1) < d.a then
        x.val - (d.b - d.a + 1) else x.val - (d.b - d.a + 1) + (d.b - d.a + 1)
      rw [ite_eq_right ht]
      omega

private def ArcPair.label {n : ℕ} (d : ArcPair n) (x : Fin n) :
    (Finset (Fin (n + d.a - d.b - 1)) ⊕ Finset (Fin (d.b - d.a - 1))) ⊕ Bool :=
  if ha : x.val = d.a then Sum.inr false
  else if hb : x.val = d.b then Sum.inr true
  else if hi : d.a < x.val ∧ x.val < d.b then
    Sum.inl (Sum.inr (d.innerPartition.val.part ⟨x.val - d.a - 1, by omega⟩))
  else Sum.inl (Sum.inl (d.outerPartition.val.part
    ⟨if x.val < d.a then x.val else x.val - (d.b - d.a + 1), by
      have := d.hab
      have := d.hb
      have := x.isLt
      split_ifs <;> omega⟩))

private theorem ArcPair.label_left {n : ℕ} (d : ArcPair n) :
    d.label d.left = Sum.inr false := by simp [label, left]

private theorem ArcPair.label_right {n : ℕ} (d : ArcPair n) :
    d.label d.right = Sum.inr true := by
  have h : d.b ≠ d.a := ne_of_gt d.hab
  simp [label, right, h]

private theorem ArcPair.label_outer {n : ℕ} (d : ArcPair n)
    (t : Fin (n + d.a - d.b - 1)) :
    d.label (d.outer t) = Sum.inl (Sum.inl (d.outerPartition.val.part t)) := by
  have hl := d.outer_location t
  have := d.hab
  have ha : (d.outer t).val ≠ d.a := by omega
  have hb : (d.outer t).val ≠ d.b := by omega
  have hi : ¬(d.a < (d.outer t).val ∧ (d.outer t).val < d.b) := by omega
  simp only [label, dite_eq_right ha, dite_eq_right hb, dite_eq_right hi]
  congr 3
  apply Fin.ext
  change (if (if t.val < d.a then t.val else t.val + (d.b - d.a + 1)) < d.a then
    (if t.val < d.a then t.val else t.val + (d.b - d.a + 1)) else
    (if t.val < d.a then t.val else t.val + (d.b - d.a + 1)) - (d.b - d.a + 1)) = t.val
  have := d.hab
  split_ifs <;> omega

private theorem ArcPair.label_inner {n : ℕ} (d : ArcPair n)
    (t : Fin (d.b - d.a - 1)) :
    d.label (d.inner t) = Sum.inl (Sum.inr (d.innerPartition.val.part t)) := by
  have hi := d.inner_location t
  have ha : (d.inner t).val ≠ d.a := by omega
  have hb : (d.inner t).val ≠ d.b := by omega
  simp only [label, dite_eq_right ha, dite_eq_right hb, dite_eq_left hi]
  congr 3
  apply Fin.ext
  change d.a + 1 + t.val - d.a - 1 = t.val
  omega

private noncomputable def ArcPair.partition {n : ℕ} (d : ArcPair n) : SetPartition n := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker d.label)

private theorem ArcPair.part_outer {n : ℕ} (d : ArcPair n)
    (t : Fin (n + d.a - d.b - 1)) :
    d.partition.part (d.outer t) = (d.outerPartition.val.part t).map d.outer.toEmbedding := by
  classical
  ext x
  rw [partition, Finpartition.mem_part_ofSetoid_iff_rel]
  change d.label (d.outer t) = d.label x ↔ _
  constructor
  · intro h
    rcases d.cases x with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp [label_outer, label_left] at h
    · simp [label_outer, label_right] at h
    · simp only [label_outer, Sum.inl.injEq] at h
      exact mem_map.mpr ⟨u, h ▸ mem_part_self d.outerPartition.val u, rfl⟩
    · simp [label_outer, label_inner] at h
  · rintro h
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h
    change d.label (d.outer t) = d.label (d.outer u)
    rw [label_outer, label_outer]
    congr 2
    exact ((d.outerPartition.val.mem_part_iff_part_eq_part (mem_univ u) (mem_univ t)).mp hu).symm

private theorem ArcPair.part_inner {n : ℕ} (d : ArcPair n)
    (t : Fin (d.b - d.a - 1)) :
    d.partition.part (d.inner t) = (d.innerPartition.val.part t).map d.inner.toEmbedding := by
  classical
  ext x
  rw [partition, Finpartition.mem_part_ofSetoid_iff_rel]
  change d.label (d.inner t) = d.label x ↔ _
  constructor
  · intro h
    rcases d.cases x with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · simp [label_inner, label_left] at h
    · simp [label_inner, label_right] at h
    · simp [label_inner, label_outer] at h
    · simp only [label_inner, Sum.inl.injEq, Sum.inr.injEq] at h
      exact mem_map.mpr ⟨u, h ▸ mem_part_self d.innerPartition.val u, rfl⟩
  · intro h
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h
    change d.label (d.inner t) = d.label (d.inner u)
    rw [label_inner, label_inner]
    congr 2
    exact ((d.innerPartition.val.mem_part_iff_part_eq_part (mem_univ u) (mem_univ t)).mp hu).symm

private theorem ArcPair.part_left {n : ℕ} (d : ArcPair n) :
    d.partition.part d.left = {d.left} := by
  classical
  ext x
  rw [partition, Finpartition.mem_part_ofSetoid_iff_rel, mem_singleton]
  change d.label d.left = d.label x ↔ x = d.left
  rcases d.cases x with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · simp
  · simp only [label_left, label_right, Sum.inr.injEq, Bool.false_eq_true, false_iff]
    intro h
    have h := congrArg Fin.val h
    exact (ne_of_gt d.hab) h
  · simp only [label_left, label_outer, Sum.inr_ne_inl, false_iff]
    intro h
    have h := congrArg d.label h
    simp [label_outer, label_left] at h
  · simp only [label_left, label_inner, Sum.inr_ne_inl, false_iff]
    intro h
    have h := congrArg d.label h
    simp [label_inner, label_left] at h

private theorem ArcPair.part_right {n : ℕ} (d : ArcPair n) :
    d.partition.part d.right = {d.right} := by
  classical
  ext x
  rw [partition, Finpartition.mem_part_ofSetoid_iff_rel, mem_singleton]
  change d.label d.right = d.label x ↔ x = d.right
  rcases d.cases x with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · simp only [label_right, label_left, Sum.inr.injEq, Bool.true_eq_false, false_iff]
    intro h
    have h := congrArg Fin.val h
    exact (ne_of_lt d.hab) h
  · simp
  · simp only [label_right, label_outer, Sum.inr_ne_inl, false_iff]
    intro h
    have h := congrArg d.label h
    simp [label_outer, label_right] at h
  · simp only [label_right, label_inner, Sum.inr_ne_inl, false_iff]
    intro h
    have h := congrArg d.label h
    simp [label_inner, label_right] at h

private theorem ArcPair.same_arc {n : ℕ} (d : ArcPair n) {x y : Fin n}
    (hxy : x < y) (h : d.label x = d.label y) :
    (∃ t u, x = d.outer t ∧ y = d.outer u ∧
      d.outerPartition.val.part t = d.outerPartition.val.part u) ∨
    (∃ t u, x = d.inner t ∧ y = d.inner u ∧
      d.innerPartition.val.part t = d.innerPartition.val.part u) := by
  rcases d.cases x with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases d.cases y with rfl | rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩
  all_goals simp only [label_left, label_right, label_outer, label_inner,
    Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
    Bool.false_eq_true, Bool.true_eq_false] at h
  all_goals try exact (lt_irrefl _ hxy).elim
  · exact Or.inl ⟨t, u, rfl, rfl, h⟩
  · exact Or.inr ⟨t, u, rfl, rfl, h⟩

private theorem ArcPair.noncrossing {n : ℕ} (d : ArcPair n) :
    IsNoncrossing d.partition := by
  classical
  rintro ⟨a, b, c, e, hab, hbc, hce, hac, hbe, hne⟩
  have rel (x y : Fin n) (h : d.partition.part x = d.partition.part y) :
      d.label x = d.label y := by
    have hm : x ∈ d.partition.part y := h ▸ mem_part_self d.partition x
    exact (Finpartition.mem_part_ofSetoid_iff_rel.mp hm).symm
  have neq : d.label a ≠ d.label b := by
    intro h
    apply hne
    apply (d.partition.mem_part_iff_part_eq_part (mem_univ a) (mem_univ b)).mp
    exact Finpartition.mem_part_ofSetoid_iff_rel.mpr h.symm
  rcases d.same_arc (hab.trans hbc) (rel a c hac) with
    ⟨u, w, rfl, rfl, huw⟩ | ⟨u, w, rfl, rfl, huw⟩ <;>
    rcases d.same_arc (hbc.trans hce) (rel b e hbe) with
      ⟨v, z, rfl, rfl, hvz⟩ | ⟨v, z, rfl, rfl, hvz⟩
  · apply d.outerPartition.property
    refine ⟨u, v, w, z, d.outer.lt_iff_lt.mp hab, d.outer.lt_iff_lt.mp hbc,
      d.outer.lt_iff_lt.mp hce, huw, hvz, ?_⟩
    simpa only [label_outer, Ne, Sum.inl.injEq] using neq
  · have := d.outer_location w
    have := d.inner_location v
    have := d.inner_location z
    simp only [Fin.lt_def] at hbc hce
    omega
  · have := d.inner_location u
    have := d.outer_location v
    have := d.inner_location w
    simp only [Fin.lt_def] at hab hbc
    omega
  · apply d.innerPartition.property
    refine ⟨u, v, w, z, d.inner.lt_iff_lt.mp hab, d.inner.lt_iff_lt.mp hbc,
      d.inner.lt_iff_lt.mp hce, huw, hvz, ?_⟩
    simpa only [label_inner, Ne, Sum.inl.injEq, Sum.inr.injEq] using neq

private theorem ArcPair.marriageable {n : ℕ} (d : ArcPair n) :
    IsMarriageableSingles d.partition := by
  classical
  refine ⟨d.left, d.right, ?_, d.part_left, d.part_right, ?_⟩
  · intro h
    exact (ne_of_lt d.hab) (congrArg Fin.val h)
  · have ends (x y : Fin n)
        (hx : x ∈ d.partition.part d.left ∨ x ∈ d.partition.part d.right)
        (hy : y ∈ d.partition.part d.left ∨ y ∈ d.partition.part d.right)
        (hxy : x < y) : x = d.left ∧ y = d.right := by
      simp only [part_left, part_right, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (lt_irrefl _ hxy).elim
      · exact ⟨rfl, rfl⟩
      · have := d.hab
        change d.b < d.a at hxy
        omega
      · exact (lt_irrefl _ hxy).elim
    have rel (x y : Fin n) (h : d.partition.part x = d.partition.part y) :
        d.label x = d.label y := by
      have hm : x ∈ d.partition.part y := h ▸ mem_part_self d.partition x
      exact (Finpartition.mem_part_ofSetoid_iff_rel.mp hm).symm
    rintro ⟨a, b, c, e, hab, hbc, hce, hac, hbe, hne⟩
    rcases hac with hac | ⟨ha, hc⟩ <;> rcases hbe with hbe | ⟨hb, he⟩
    · exact d.noncrossing ⟨a, b, c, e, hab, hbc, hce, hac, hbe, fun h => hne (Or.inl h)⟩
    · obtain ⟨rfl, rfl⟩ := ends b e hb he (hbc.trans hce)
      rcases d.same_arc (hab.trans hbc) (rel a c hac) with
        ⟨u, w, rfl, rfl, _⟩ | ⟨u, w, rfl, rfl, _⟩
      · have := d.outer_location w
        change d.a < (d.outer w).val at hbc
        change (d.outer w).val < d.b at hce
        omega
      · have := d.inner_location u
        change (d.inner u).val < d.a at hab
        omega
    · obtain ⟨rfl, rfl⟩ := ends a c ha hc (hab.trans hbc)
      rcases d.same_arc (hbc.trans hce) (rel b e hbe) with
        ⟨v, z, rfl, rfl, _⟩ | ⟨v, z, rfl, rfl, _⟩
      · have := d.outer_location v
        change d.a < (d.outer v).val at hab
        change (d.outer v).val < d.b at hbc
        omega
      · have := d.inner_location z
        change d.b < (d.inner z).val at hce
        omega
    · obtain ⟨rfl, rfl⟩ := ends a c ha hc (hab.trans hbc)
      obtain ⟨rfl, rfl⟩ := ends b e hb he (hbc.trans hce)
      exact lt_irrefl _ hab

private noncomputable def ArcPair.build {n : ℕ} (d : ArcPair n) :
    _root_.NoncrossingPartition n := ⟨d.partition, d.noncrossing⟩

private theorem ArcPair.singleton_iff {n : ℕ} (d : ArcPair n)
    (ho : ∀ t, d.outerPartition.val.part t ≠ {t})
    (hi : ∀ t, d.innerPartition.val.part t ≠ {t}) (x : Fin n) :
    d.partition.part x = {x} ↔ x = d.left ∨ x = d.right := by
  constructor
  · intro h
    rcases d.cases x with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      apply ho t
      apply Finset.map_injective d.outer.toEmbedding
      rw [part_outer] at h
      change (d.outerPartition.val.part t).map d.outer.toEmbedding =
        {d.outer.toEmbedding t} at h
      simpa only [map_singleton] using h
    · exfalso
      apply hi t
      apply Finset.map_injective d.inner.toEmbedding
      rw [part_inner] at h
      change (d.innerPartition.val.part t).map d.inner.toEmbedding =
        {d.inner.toEmbedding t} at h
      simpa only [map_singleton] using h
  · rintro (rfl | rfl)
    · exact d.part_left
    · exact d.part_right

private theorem ArcPair.recover_endpoints {n : ℕ} (d e : ArcPair n)
    (hdo : ∀ t, d.outerPartition.val.part t ≠ {t})
    (hdi : ∀ t, d.innerPartition.val.part t ≠ {t})
    (heo : ∀ t, e.outerPartition.val.part t ≠ {t})
    (hei : ∀ t, e.innerPartition.val.part t ≠ {t})
    (h : d.build = e.build) : d.a = e.a ∧ d.b = e.b := by
  have hp : d.partition = e.partition := congrArg Subtype.val h
  have ha := (e.singleton_iff heo hei d.left).mp (hp ▸ d.part_left)
  have hb := (e.singleton_iff heo hei d.right).mp (hp ▸ d.part_right)
  have hc := (d.singleton_iff hdo hdi e.left).mp (hp.symm ▸ e.part_left)
  have hd := (d.singleton_iff hdo hdi e.right).mp (hp.symm ▸ e.part_right)
  have := d.hab
  have := e.hab
  simp only [left, right, Fin.mk.injEq] at ha hb hc hd
  omega

private theorem ArcPair.build_injective {n : ℕ} (d e : ArcPair n)
    (hdo : ∀ t, d.outerPartition.val.part t ≠ {t})
    (hdi : ∀ t, d.innerPartition.val.part t ≠ {t})
    (heo : ∀ t, e.outerPartition.val.part t ≠ {t})
    (hei : ∀ t, e.innerPartition.val.part t ≠ {t})
    (h : d.build = e.build) : d = e := by
  obtain ⟨ha, hb⟩ := d.recover_endpoints e hdo hdi heo hei h
  cases d with
  | mk a b hab hbn P Q =>
    cases e with
    | mk a' b' hab' hbn' P' Q' =>
      dsimp at ha hb
      subst a'; subst b'
      have hp : (ArcPair.mk a b hab hbn P Q).partition =
          (ArcPair.mk a b hab hbn P' Q').partition := congrArg Subtype.val h
      have hparts (t : Fin (n + a - b - 1)) : P.val.part t = P'.val.part t := by
        have heq := congrArg (fun R : SetPartition n => R.part
          ((ArcPair.mk a b hab hbn P Q).outer t)) hp
        change (ArcPair.mk a b hab hbn P Q).partition.part
          ((ArcPair.mk a b hab hbn P Q).outer t) =
          (ArcPair.mk a b hab hbn P' Q').partition.part
            ((ArcPair.mk a b hab hbn P' Q').outer t) at heq
        rw [ArcPair.part_outer, ArcPair.part_outer] at heq
        exact Finset.map_injective _ heq
      have hparts' (t : Fin (b - a - 1)) : Q.val.part t = Q'.val.part t := by
        have heq := congrArg (fun R : SetPartition n => R.part
          ((ArcPair.mk a b hab hbn P Q).inner t)) hp
        change (ArcPair.mk a b hab hbn P Q).partition.part
          ((ArcPair.mk a b hab hbn P Q).inner t) =
          (ArcPair.mk a b hab hbn P' Q').partition.part
            ((ArcPair.mk a b hab hbn P' Q').inner t) at heq
        rw [ArcPair.part_inner, ArcPair.part_inner] at heq
        exact Finset.map_injective _ heq
      have hP : P = P' := by
        apply NoncrossingPartition.ext
        apply Finpartition.ext
        apply Finset.coe_injective
        have hm : Set.MapsTo P.val.part Set.univ (P.val.parts : Set _) :=
          fun x _ => part_mem_parts P.val x
        have hm' : Set.MapsTo P'.val.part Set.univ (P'.val.parts : Set _) :=
          fun x _ => part_mem_parts P'.val x
        have hs := P.val.part_surjOn
        have hs' := P'.val.part_surjOn
        simp only [Finset.coe_univ] at hs hs'
        rw [← hs.image_eq_of_mapsTo hm, ← hs'.image_eq_of_mapsTo hm', funext hparts]
      have hQ : Q = Q' := by
        apply NoncrossingPartition.ext
        apply Finpartition.ext
        apply Finset.coe_injective
        have hm : Set.MapsTo Q.val.part Set.univ (Q.val.parts : Set _) :=
          fun x _ => part_mem_parts Q.val x
        have hm' : Set.MapsTo Q'.val.part Set.univ (Q'.val.parts : Set _) :=
          fun x _ => part_mem_parts Q'.val x
        have hs := Q.val.part_surjOn
        have hs' := Q'.val.part_surjOn
        simp only [Finset.coe_univ] at hs hs'
        rw [← hs.image_eq_of_mapsTo hm, ← hs'.image_eq_of_mapsTo hm', funext hparts']
      subst P'; subst Q'
      rfl

private def singletonFree (n : ℕ) : Finset (_root_.NoncrossingPartition n) :=
  univ.filter fun P => n ≠ 0 ∧ (P.val.parts.filter fun B => B.card = 1).card = 0

private theorem singletonFree_no_singleton {n : ℕ} {P : _root_.NoncrossingPartition n}
    (hP : P ∈ singletonFree n) (t : Fin n) : P.val.part t ≠ {t} := by
  intro h
  have hs := (mem_filter.mp hP).2.2
  have hm : {t} ∈ P.val.parts.filter (fun B => B.card = 1) :=
    mem_filter.mpr ⟨h ▸ part_mem_parts P.val t, by simp⟩
  have := card_pos.mpr ⟨{t}, hm⟩
  omega

private theorem singletonFree_capacity {n : ℕ} {P : _root_.NoncrossingPartition n}
    (hP : P ∈ singletonFree n) : P.val.parts.card ≤ n / 2 := by
  have hs := (mem_filter.mp hP).2.2
  have hb (B : Finset (Fin n)) (hB : B ∈ P.val.parts) : 2 ≤ B.card := by
    have := P.val.one_le_card_of_mem_parts hB
    have h : B.card ≠ 1 := by
      intro he
      have hm : B ∈ P.val.parts.filter (fun B => B.card = 1) := mem_filter.mpr ⟨hB, he⟩
      have := card_pos.mpr ⟨B, hm⟩
      omega
    omega
  have h := sum_le_sum hb
  have he := P.val.sum_card_parts
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h he
  omega

private theorem singletonFree_sum (n : ℕ) :
    (∑ m ∈ range (n / 2 + 1),
      1 / ((n : ℚ) - m + 1) * zeroExtendedChoose n m *
        zeroExtendedChoose ((n : ℤ) - m - 1) ((m : ℤ) - 1)) =
      (singletonFree n).card := by
  by_cases hn : n = 0
  · subst n
    simp [singletonFree, zeroExtendedChoose]
  have hsum : (∑ m ∈ range (n / 2 + 1), noncrossingBlockSingletonCount n m 0) =
      (singletonFree n).card := by
    have h := sum_card_fiberwise_eq_card_filter (singletonFree n) (range (n / 2 + 1))
      (fun P => P.val.parts.card)
    have hf : (singletonFree n).filter (fun P => P.val.parts.card ∈ range (n / 2 + 1)) =
        singletonFree n := filter_true_of_mem (fun P hP => mem_range.mpr (by
          have := singletonFree_capacity hP
          omega))
    rw [hf] at h
    rw [← h]
    apply sum_congr rfl
    intro m _
    unfold noncrossingBlockSingletonCount
    congr 1
    ext P
    simp [singletonFree, hn, and_comm]
  calc
    _ = ∑ m ∈ range (n / 2 + 1), (noncrossingBlockSingletonCount n m 0 : ℚ) := by
      apply sum_congr rfl
      intro m _
      exact ((noncrossingBlockSingletonCount_formulas n m).1 (by
        intro h; exact hn (Prod.mk.inj h).1)).symm
    _ = (singletonFree n).card := by
      rw [← Nat.cast_sum]
      exact congrArg (fun k : ℕ => (k : ℚ)) hsum

private abbrev ArcSources (n : ℕ) :=
  Σ i : ℕ, Σ j : ℕ,
    _root_.NoncrossingPartition (n + (i - 1) - (j - 1) - 1) ×
      _root_.NoncrossingPartition ((j - 1) - (i - 1) - 1)

private def ArcPair.source {n : ℕ} (d : ArcPair n) : ArcSources n := by
  refine ⟨d.a + 1, d.b + 1, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using d.outerPartition
  · simpa only [Nat.add_sub_cancel] using d.innerPartition

private def arcSources (n : ℕ) : Finset (ArcSources n) :=
  (Icc 1 (n - 1)).sigma fun i => (Icc (i + 1) n).sigma fun j =>
    singletonFree (n + (i - 1) - (j - 1) - 1) ×ˢ singletonFree ((j - 1) - (i - 1) - 1)

private def sourcePair {n : ℕ} (x : ArcSources n)
    (h : 1 ≤ x.1 ∧ x.1 ≤ n - 1 ∧ x.1 + 1 ≤ x.2.1 ∧ x.2.1 ≤ n) : ArcPair n where
  a := x.1 - 1
  b := x.2.1 - 1
  hab := by omega
  hb := by omega
  outerPartition := x.2.2.1
  innerPartition := x.2.2.2

private theorem sourcePair_source {n : ℕ} (x : ArcSources n)
    (h : 1 ≤ x.1 ∧ x.1 ≤ n - 1 ∧ x.1 + 1 ≤ x.2.1 ∧ x.2.1 ≤ n) :
    (sourcePair x h).source = x := by
  rcases x with ⟨i, j, P, Q⟩
  change 1 ≤ i ∧ i ≤ n - 1 ∧ i + 1 ≤ j ∧ j ≤ n at h
  rcases i with _ | i
  · omega
  rcases j with _ | j
  · omega
  rfl

private noncomputable def assemble {n : ℕ} (x : ArcSources n) :
    _root_.NoncrossingPartition n :=
  if h : 1 ≤ x.1 ∧ x.1 ≤ n - 1 ∧ x.1 + 1 ≤ x.2.1 ∧ x.2.1 ≤ n then
    (sourcePair x h).build
  else NoncrossingPartition.discrete n

private theorem arcSources_lower_bound (n : ℕ) :
    (arcSources n).card ≤ marriageableSinglesCount n := by
  classical
  rw [marriageableSinglesCount]
  apply card_le_card_of_injOn assemble
  · rintro ⟨i, j, P, Q⟩ hx
    obtain ⟨hi, hrest⟩ := mem_sigma.mp hx
    obtain ⟨hj, _⟩ := mem_sigma.mp hrest
    obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
    obtain ⟨hj₀, hj₁⟩ := mem_Icc.mp hj
    have hv : 1 ≤ i ∧ i ≤ n - 1 ∧ i + 1 ≤ j ∧ j ≤ n := ⟨hi₀, hi₁, hj₀, hj₁⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [assemble, dite_eq_left hv]
    exact (sourcePair ⟨i, j, P, Q⟩ hv).marriageable
  · rintro ⟨i, j, P, Q⟩ hx ⟨k, l, R, S⟩ hy h
    obtain ⟨hi, hrest⟩ := mem_sigma.mp hx
    obtain ⟨hj, hpq⟩ := mem_sigma.mp hrest
    obtain ⟨hP, hQ⟩ := mem_product.mp hpq
    obtain ⟨hk, hrest⟩ := mem_sigma.mp hy
    obtain ⟨hl, hrs⟩ := mem_sigma.mp hrest
    obtain ⟨hR, hS⟩ := mem_product.mp hrs
    obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
    obtain ⟨hj₀, hj₁⟩ := mem_Icc.mp hj
    obtain ⟨hk₀, hk₁⟩ := mem_Icc.mp hk
    obtain ⟨hl₀, hl₁⟩ := mem_Icc.mp hl
    have hv : 1 ≤ i ∧ i ≤ n - 1 ∧ i + 1 ≤ j ∧ j ≤ n := ⟨hi₀, hi₁, hj₀, hj₁⟩
    have hw : 1 ≤ k ∧ k ≤ n - 1 ∧ k + 1 ≤ l ∧ l ≤ n := ⟨hk₀, hk₁, hl₀, hl₁⟩
    simp only [assemble, dite_eq_left hv, dite_eq_left hw] at h
    let d := sourcePair ⟨i, j, P, Q⟩ hv
    let e := sourcePair ⟨k, l, R, S⟩ hw
    have hd := ArcPair.build_injective d e (singletonFree_no_singleton hP)
      (singletonFree_no_singleton hQ) (singletonFree_no_singleton hR)
      (singletonFree_no_singleton hS) h
    have hu := congrArg ArcPair.source hd
    change (sourcePair ⟨i, j, P, Q⟩ hv).source = (sourcePair ⟨k, l, R, S⟩ hw).source at hu
    simpa only [sourcePair_source] using hu

/-- **Lower bound for the number of marriageable singles partitions.** Extend the binomial
coefficient $\binom{a}{b}$ to all integers $a$, $b$ by setting it to $0$ when $a < 0$ or $b < 0$,
and for every natural number $N$ let
$$S(N) = \sum_{m=0}^{\lfloor N/2 \rfloor} \frac{1}{N-m+1} \binom{N}{m} \binom{N-m-1}{m-1}.$$
For every $n \ge 3$, the number $M_n$ of noncrossing partitions of $\{0, \dots, n-1\}$ that are
marriageable singles partitions satisfies
$$M_n \ge \sum_{i=1}^{n-1} \sum_{j=i+1}^{n} S(n+i-j-1)\, S(j-i-1).$$

For $N \ge 1$, $S(N)$ is the number of noncrossing partitions of an $N$-element set with no
singleton block; with the convention above, $S(0) = 0$.

Source: Julien Rouyer and Alain Ninet, *Two New Integer Sequences Related to Crossroads and
Catalan Numbers*, Journal of Integer Sequences 28 (2025), Article 25.1.1, Proposition 27
(`jis-2025-25.1.1-prop-27`). -/
public theorem marriageableSinglesCount_ge_sum (n : ℕ) (hn : 3 ≤ n) :
    (∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc (i + 1) n,
      (∑ m ∈ Finset.range ((n + i - j - 1) / 2 + 1),
          1 / ((n : ℚ) + i - j - m) * zeroExtendedChoose ((n : ℤ) + i - j - 1) m *
            zeroExtendedChoose ((n : ℤ) + i - j - m - 2) ((m : ℤ) - 1)) *
        (∑ m ∈ Finset.range ((j - i - 1) / 2 + 1),
          1 / ((j : ℚ) - i - m) * zeroExtendedChoose ((j : ℤ) - i - 1) m *
            zeroExtendedChoose ((j : ℤ) - i - m - 2) ((m : ℤ) - 1))) ≤
      marriageableSinglesCount n
    := by
  by_cases hzero : n = 0
  · subst n
    exact ((by decide : ¬ 3 ≤ 0) hn).elim
  have hbound :
      (∑ i ∈ Icc 1 (n - 1), ∑ j ∈ Icc (i + 1) n,
        (singletonFree (n + (i - 1) - (j - 1) - 1)).card *
          (singletonFree ((j - 1) - (i - 1) - 1)).card) ≤ marriageableSinglesCount n := by
    simpa only [arcSources, card_sigma, card_product] using arcSources_lower_bound n
  have hs :
      (∑ i ∈ Icc 1 (n - 1), ∑ j ∈ Icc (i + 1) n,
        ((singletonFree (n + (i - 1) - (j - 1) - 1)).card : ℚ) *
          (singletonFree ((j - 1) - (i - 1) - 1)).card) ≤ marriageableSinglesCount n := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le.mpr hbound :
      ((∑ i ∈ Icc 1 (n - 1), ∑ j ∈ Icc (i + 1) n,
        (singletonFree (n + (i - 1) - (j - 1) - 1)).card *
          (singletonFree ((j - 1) - (i - 1) - 1)).card : ℕ) : ℚ) ≤
            (marriageableSinglesCount n : ℚ))
  refine le_trans (le_of_eq ?_) hs
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  obtain ⟨hi₀, hi₁⟩ := mem_Icc.mp hi
  obtain ⟨hj₀, hj₁⟩ := mem_Icc.mp hj
  have ho : n + i - j - 1 = n + (i - 1) - (j - 1) - 1 := by omega
  have hi : j - i - 1 = (j - 1) - (i - 1) - 1 := by omega
  have hoz : ((n + i - j - 1 : ℕ) : ℤ) = (n : ℤ) + i - j - 1 := by omega
  have hiz : ((j - i - 1 : ℕ) : ℤ) = (j : ℤ) - i - 1 := by omega
  have hoq : ((n + i - j - 1 : ℕ) : ℚ) = (n : ℚ) + i - j - 1 := by
    exact_mod_cast hoz
  have hiq : ((j - i - 1 : ℕ) : ℚ) = (j : ℚ) - i - 1 := by exact_mod_cast hiz
  congr 1
  · rw [← ho, ← singletonFree_sum]
    apply sum_congr rfl
    intro m _
    rw [hoz, hoq]
    have hd : (n : ℚ) + i - j - 1 - m + 1 = (n : ℚ) + i - j - m := by ring
    have hc : (n : ℤ) + i - j - 1 - m - 1 = (n : ℤ) + i - j - m - 2 := by ring
    rw [hd, hc]
  · rw [← hi, ← singletonFree_sum]
    apply sum_congr rfl
    intro m _
    rw [hiz, hiq]
    have hd : (j : ℚ) - i - 1 - m + 1 = (j : ℚ) - i - m := by ring
    have hc : (j : ℤ) - i - 1 - m - 1 = (j : ℤ) - i - m - 2 := by ring
    rw [hd, hc]

end

end MetaMathlibExt
