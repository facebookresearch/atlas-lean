/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.OneStep
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Optimal locality-sensitive bucketing for edit distance

A label records the position that is free and the letters at all the other positions. Thus
labels distinguish two omissions at different positions even when the remaining words coincide.
For positive word length and a finite alphabet with at least two letters, substitution stars
minimize both the total number of labels and the number assigned to each word among all
`(1,2)`-sensitive assignments.

Source: K. Chen and M. Shao, *Locality-sensitive bucketing functions for the edit distance*,
Algorithms for Molecular Biology 18, 7 (2023), Lemmas 1–5 and Theorem 1,
<https://doi.org/10.1186/s13015-023-00234-2>. Labels need no prescribed order. The separate
linear-time algorithm for computing lexicographic label numbers is not treated here.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.SensitiveBucketing

open Cslib.Algorithms.Lean

/-- A bucketing of fixed-length words is `(near, far)`-sensitive if `near < far`, every pair at
unit-cost Levenshtein distance at most `near` shares a label, and every pair at distance at least
`far` has disjoint label sets. -/
structure IsSensitive {α β : Type*} [DecidableEq α] {n : ℕ} (near far : ℕ)
    (f : (Fin n → α) → Set β) : Prop where
  lt : near < far
  near_inter : ∀ x y, (editDistance (List.ofFn x) (List.ofFn y)).ret.distance ≤ near →
    (f x ∩ f y).Nonempty
  far_disjoint : ∀ x y, far ≤ (editDistance (List.ofFn x) (List.ofFn y)).ret.distance →
    Disjoint (f x) (f y)

/-- Packing bound (Lemma 1). For a `(d₁, d₂)`-sensitive assignment `f`, let every word of `X`
lie within edit distance `d₁` of `s`, and distinct words of `X` be at distance at least `d₂`.
Then `s` has at least as many labels as there are words in `X`, in extended natural cardinality. -/
theorem IsSensitive.packing_bound {α β : Type*} [DecidableEq α] {n d₁ d₂ : ℕ}
    {f : (Fin n → α) → Set β} (hf : IsSensitive d₁ d₂ f) (s : Fin n → α)
    (X : Set (Fin n → α))
    (near : ∀ x ∈ X, (editDistance (List.ofFn s) (List.ofFn x)).ret.distance ≤ d₁)
    (sep : X.Pairwise fun x y ↦ d₂ ≤ (editDistance (List.ofFn x) (List.ofFn y)).ret.distance) :
    X.encard ≤ (f s).encard := by
  choose pick hp using fun x : X ↦ hf.near_inter s x (near x x.property)
  apply Function.Embedding.encard_le (⟨fun x ↦ ⟨pick x, (hp x).1⟩, ?_⟩ : X ↪ f s)
  intro x y he
  by_contra hne
  have hd := hf.far_disjoint x y (sep x.property y.property (fun h ↦ hne (Subtype.ext h)))
  have hxy : pick x = pick y := congrArg Subtype.val he
  exact Set.disjoint_left.mp hd (hp x).2 (hxy.symm ▸ (hp y).2)

/-- The substitution stars containing `x`. A label retains the free position as well as the
ordered tuple of letters at the other positions. Here the word length is `k + 1`. -/
def stars {α : Type*} {k : ℕ} (x : Fin (k + 1) → α) : Set (Fin (k + 1) × (Fin k → α)) :=
  {b | b.1.removeNth x = b.2}

/-- A word of length `k + 1` belongs to exactly `k + 1` substitution stars, one per coordinate. -/
theorem encard_stars {α : Type*} {k : ℕ} (x : Fin (k + 1) → α) :
    (stars x).encard = ↑(k + 1) := by
  let e : ↥(stars x) ≃ Fin (k + 1) :=
    { toFun := fun b ↦ b.val.1
      invFun := fun i ↦ ⟨(i, i.removeNth x), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
      right_inv := fun _ ↦ rfl }
  exact (ENat.card_congr e).trans (by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin])

/-- A substitution star on words of length `k + 1` contains exactly `ENat.card α` words in
extended natural cardinality: one for each alphabet letter in its free slot. -/
theorem encard_star_fiber {α : Type*} {k : ℕ} (b : Fin (k + 1) × (Fin k → α)) :
    {x | b ∈ stars x}.encard = ENat.card α := by
  rcases b with ⟨i, z⟩
  let e : ↥{x | (i, z) ∈ stars x} ≃ α :=
    { toFun := fun x ↦ x.val i
      invFun := fun a ↦ ⟨i.insertNth a z, Fin.removeNth_insertNth ..⟩
      left_inv := fun x ↦ Subtype.ext <|
        (Fin.insertNth_eq_iff (α := fun _ ↦ α)).mpr ⟨rfl, Eq.symm x.property⟩
      right_inv := fun a ↦ Fin.insertNth_apply_same (α := fun _ ↦ α) i a z }
  exact ENat.card_congr e

/-- Two positive-length words share a labelled star exactly at Levenshtein distance at most one. -/
theorem stars_inter_iff {α : Type*} [DecidableEq α] {k : ℕ} (x y : Fin (k + 1) → α) :
    (stars x ∩ stars y).Nonempty ↔ (editDistance (List.ofFn x) (List.ofFn y)).ret.distance ≤ 1 := by
  rw [editDistance_ofFn_le_one_iff]
  constructor
  · rintro ⟨⟨i, z⟩, hx, hy⟩
    have he : i.removeNth x = i.removeNth y := Eq.trans hx (Eq.symm hy)
    have only_i (j) (hj : x j ≠ y j) : j = i := by
      rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨l, rfl⟩
      · exact h
      · exact (hj (congrFun he l)).elim
    exact fun j hj l hl ↦ (only_i j hj).trans (only_i l hl).symm
  · intro hs
    obtain ⟨i, hi⟩ : ∃ i : Fin (k + 1), ∀ j, x j ≠ y j → j = i := by
      by_cases h : ∃ j, x j ≠ y j
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, fun j hj ↦ hs hj hi⟩
      · exact ⟨0, fun j hj ↦ (h ⟨j, hj⟩).elim⟩
    refine ⟨(i, i.removeNth x), rfl, funext fun j ↦ ?_⟩
    exact Eq.symm <| of_not_not fun h ↦ i.succAbove_ne j (hi _ h)

/-- The substitution-star assignment is `(1,2)`-sensitive (Lemma 5). -/
theorem stars_sensitive (α : Type*) [DecidableEq α] (k : ℕ) :
    IsSensitive 1 2 (@stars α k) where
  lt := by decide
  near_inter x y := (stars_inter_iff x y).mpr
  far_disjoint x y h := Set.disjoint_left.mpr fun _ hx hy ↦ by
    have := (stars_inter_iff x y).mp ⟨_, hx, hy⟩
    omega

/-- Over an alphabet with at least two letters, every `(1,2)`-sensitive assignment gives each
word of length `n` at least `n` distinct labels (Lemma 2). The label space may be infinite. -/
theorem IsSensitive.membership_lower_bound {α β : Type*} [DecidableEq α] [Nontrivial α]
    {n : ℕ} {f : (Fin n → α) → Set β} (hf : IsSensitive 1 2 f) (s : Fin n → α) :
    ↑n ≤ (f s).encard := by
  classical
  choose a ha using fun i ↦ exists_ne (s i)
  let t (i : Fin n) := Function.update s i (a i)
  have diff {i j : Fin n} (h : i ≠ j) : t i i ≠ t j i := by simpa [t, h] using ha i
  have inj : Function.Injective t := fun i j h ↦ by
    by_contra hn
    exact diff hn (congrFun h i)
  have bound := hf.packing_bound s (Set.range t) (by
    rintro _ ⟨i, rfl⟩
    apply (editDistance_ofFn_le_one_iff ..).mpr
    intro j hj l hl
    have same (m) (hm : s m ≠ t i m) : m = i := by
      by_contra h
      exact hm (Function.update_of_ne h ..).symm
    exact (same j hj).trans (same l hl).symm) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have hij : i ≠ j := fun he ↦ h (congrArg t he)
    by_contra! hlt
    exact hij ((editDistance_ofFn_le_one_iff ..).mp (by omega) (diff hij) (diff hij.symm).symm)
    )
  simpa only [inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] using bound

private theorem clique_axis {α : Type*} {k : ℕ} (X : Set (Fin (k + 1) → α))
    (clique : ∀ x ∈ X, ∀ y ∈ X, {i | x i ≠ y i}.Subsingleton) :
    ∃ i, ∀ x ∈ X, ∀ y ∈ X, ∀ j, j ≠ i → x j = y j := by
  classical
  by_cases h : ∃ x ∈ X, ∃ y ∈ X, ∃ i, x i ≠ y i
  · obtain ⟨x, hx, y, hy, i, hi⟩ := h
    have fixed (z) (hz : z ∈ X) (j) (hj : j ≠ i) : x j = z j := by
      by_contra hxz
      have hxy : x j = y j := of_not_not fun h ↦ hj (clique x hx y hy h hi)
      have hyz : y j ≠ z j := hxy ▸ hxz
      have hxi : x i = z i := of_not_not fun h ↦ hj (clique x hx z hz hxz h)
      have hyi : y i = z i := of_not_not fun h ↦ hj (clique y hy z hz hyz h)
      exact hi (hxi.trans hyi.symm)
    exact ⟨i, fun u hu v hv j hj ↦ (fixed u hu j hj).symm.trans (fixed v hv j hj)⟩
  · exact ⟨0, fun x hx y hy j _ ↦ of_not_not fun hij ↦ h ⟨x, hx, y, hy, j, hij⟩⟩

/-- For words of positive length `k + 1`, each bucket of a `(1,2)`-sensitive assignment
contains at most `ENat.card α` words in extended natural cardinality. The proof uses the fact
that all its members agree outside one common coordinate. -/
theorem IsSensitive.fiber_upper_bound {α β : Type*} [DecidableEq α] {k : ℕ}
    {f : (Fin (k + 1) → α) → Set β} (hf : IsSensitive 1 2 f) (b : β) :
    {x | b ∈ f x}.encard ≤ ENat.card α := by
  obtain ⟨i, hi⟩ := clique_axis {x | b ∈ f x} (fun x hx y hy ↦
    (editDistance_ofFn_le_one_iff x y).mp (by
      by_contra! h
      exact Set.disjoint_left.mp (hf.far_disjoint x y (by omega)) hx hy))
  apply ENat.card_le_card_of_injective (f := fun x : {x // b ∈ f x} ↦ x.val i)
  intro x y he
  apply Subtype.ext
  funext j
  rcases eq_or_ne j i with rfl | h
  · exact he
  · exact hi x x.property y y.property j h

/-- Total-label lower bound (Lemma 3). For words of length `k + 1` over a finite alphabet of
size `q > 1`, every `(1,2)`-sensitive assignment has at least `(k + 1) * q^k` labels in its label
space. The proof counts word–label incidences: each word has at least `k + 1` labels and each
label contains at most `q` words. -/
theorem IsSensitive.label_lower_bound {α β : Type*} [DecidableEq α] [Fintype α] [Nontrivial α]
    {k : ℕ} {f : (Fin (k + 1) → α) → Set β} (hf : IsSensitive 1 2 f) :
    ↑((k + 1) * Fintype.card α ^ k) ≤ ENat.card β := by
  classical
  cases finite_or_infinite β with
  | inr h => simp
  | inl h =>
    let _ := Fintype.ofFinite β
    let r := fun (x : Fin (k + 1) → α) (b : β) ↦ b ∈ f x
    have lower (x) : k + 1 ≤ (Finset.univ.bipartiteAbove r x).card := by
      have he : ((Finset.univ.bipartiteAbove r x : Finset β) : Set β) = f x := by ext; simp [r]
      have hx := hf.membership_lower_bound x
      rw [← he, Set.encard_coe_eq_coe_finsetCard] at hx
      exact_mod_cast hx
    have upper (b) : (Finset.univ.bipartiteBelow r b).card ≤ Fintype.card α := by
      have he : (↑(Finset.univ.bipartiteBelow r b) : Set _) = {x | b ∈ f x} := by ext; simp [r]
      have hb := hf.fiber_upper_bound b
      rw [← he, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card] at hb
      exact_mod_cast hb
    have hc := Finset.card_mul_le_card_mul r (fun x _ ↦ lower x) (fun b _ ↦ upper b)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_succ] at hc
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm, Nat.mul_assoc,
      Nat.mul_left_comm] using hc : (k + 1) * Fintype.card α ^ k * Fintype.card α ≤
        Fintype.card β * Fintype.card α) Fintype.card_pos

private theorem numbered_stars (α : Type*) [DecidableEq α] [Fintype α] (k : ℕ) :
    ∃ f : (Fin (k + 1) → α) → Set (Fin ((k + 1) * Fintype.card α ^ k)),
      IsSensitive 1 2 f ∧ (∀ x, (f x).encard = ↑(k + 1)) ∧
      ∀ b, {x | b ∈ f x}.encard = ↑(Fintype.card α) := by
  let e := Fintype.equivFinOfCardEq (α := Fin (k + 1) × (Fin k → α))
    (show Fintype.card _ = (k + 1) * Fintype.card α ^ k by simp)
  refine ⟨fun x ↦ e.symm ⁻¹' stars x, ⟨by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro x y h
    obtain ⟨b, hx, hy⟩ := (stars_sensitive α k).near_inter x y h
    exact ⟨e b, by simpa only [Set.mem_preimage, Equiv.symm_apply_apply] using hx,
      by simpa only [Set.mem_preimage, Equiv.symm_apply_apply] using hy⟩
  · intro x y h
    exact ((stars_sensitive α k).far_disjoint x y h).preimage _
  · intro x
    change (e.symm ⁻¹' stars x).encard = _
    rw [← e.image_eq_preimage_symm, e.injective.encard_image, encard_stars]
  · intro b
    exact (encard_star_fiber (e.symm b)).trans ENat.card_eq_coe_fintype_card

universe v

/-- Optimal `(1,2)`-sensitive bucketing (Chen–Shao, Theorem 1 and Lemma 4(i)). For length
`n ≥ 1` over a finite alphabet of size `q > 1`, one `(1,2)`-sensitive assignment to
`n * q^(n-1)` numbered labels gives each word exactly `n` labels and puts exactly `q` words in
each bucket. No `(1,2)`-sensitive assignment has fewer total labels or fewer labels at any word,
even with arbitrary label names. -/
theorem optimal_bucketing (α : Type*) [DecidableEq α] [Fintype α] (hq : 1 < Fintype.card α)
    (n : ℕ) (hn : 0 < n) :
    (∃ f : (Fin n → α) → Set (Fin (n * Fintype.card α ^ (n - 1))),
      IsSensitive 1 2 f ∧ (∀ x, (f x).encard = ↑n) ∧
      ∀ b, {x | b ∈ f x}.encard = ↑(Fintype.card α)) ∧
    ∀ (β : Type v) (g : (Fin n → α) → Set β), IsSensitive 1 2 g →
      ↑(n * Fintype.card α ^ (n - 1)) ≤ ENat.card β ∧ ∀ x, ↑n ≤ (g x).encard := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hq
  exact ⟨numbered_stars α k, fun _ _ hg ↦ ⟨hg.label_lower_bound, hg.membership_lower_bound⟩⟩

end Cslib.Bioinformatics.Alignment.SensitiveBucketing
