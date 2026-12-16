/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.WignerSemicircle.Walk
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Vertex bounds for closed walks

Combinatorial bounds behind the moment method for Wigner matrices (Anderson, Guionnet and
Zeitouni, *An Introduction to Random Matrices*, §2.1.3, Lemmas 2.1.6 and 2.1.7; Tao, *Topics in
Random Matrix Theory*, §2.3.4): a closed walk of length `k` that traverses each of its edges at
least twice visits at most `k / 2 + 1` vertices, with equality only when it traverses each edge
exactly twice; two closed walks of length `k` that share an edge and together traverse each edge
at least twice visit at most `k` vertices; and there are at most `(n + 1)^v v^k` maps
`Fin k → Fin n` with at most `v` values.

The vertex bounds rest on a discovery argument: if a closed walk visits a vertex of a set `S`
and a vertex outside `S`, some step crosses from `S` to its complement and some step crosses
back. Adding the far end of a crossing step to `S` and repeating, every vertex outside `S` is
reached through its own crossing step, whose edge is not an edge inside `S`; when an edge `e` is
traversed at most once, one of the two crossing steps avoids `e`, so `e` is never needed.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open Finset

variable {k : ℕ}

private lemma mem_walkEdges {w : Fin k → ℕ} {p : ℕ × ℕ} :
    p ∈ walkEdges w ↔ ∃ t, walkEdge w t = p := by
  simp [walkEdges]

private lemma mem_walkVertices {w : Fin k → ℕ} {x : ℕ} :
    x ∈ walkVertices w ↔ ∃ t, w t = x := by
  simp [walkVertices]

/-- Both ends of the edge of step `t` lie in `S` iff `w t` and `w (t + 1)` do. -/
private lemma walkEdge_mem_and_mem_iff (w : Fin k → ℕ) (t : Fin k) (S : Finset ℕ) :
    ((walkEdge w t).1 ∈ S ∧ (walkEdge w t).2 ∈ S) ↔ (w t ∈ S ∧ w (finRotate k t) ∈ S) := by
  simp only [walkEdge]
  rcases le_total (w t) (w (finRotate k t)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, and_comm]

private lemma walkEdge_mem_walkVertices {w : Fin k → ℕ} {p : ℕ × ℕ} (hp : p ∈ walkEdges w) :
    p.1 ∈ walkVertices w ∧ p.2 ∈ walkVertices w := by
  obtain ⟨t, rfl⟩ := mem_walkEdges.mp hp
  exact (walkEdge_mem_and_mem_iff w t _).mpr
    ⟨mem_walkVertices.mpr ⟨t, rfl⟩, mem_walkVertices.mpr ⟨_, rfl⟩⟩

private lemma one_le_edgeMult {w : Fin k → ℕ} {p : ℕ × ℕ} (hp : p ∈ walkEdges w) :
    1 ≤ edgeMult w p := by
  obtain ⟨t, rfl⟩ := mem_walkEdges.mp hp
  rw [edgeMult, Finset.one_le_card]
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩

/-- The pair `(1, 0)` is never an edge, since edges are written with their smaller end first. -/
private lemma edgeMult_one_zero (w : Fin k → ℕ) : edgeMult w (1, 0) = 0 := by
  rw [edgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ h
  have := walkEdge_fst_le_snd w t
  rw [h] at this
  simp at this

private lemma card_walkVertices_le_k (w : Fin k → ℕ) : (walkVertices w).card ≤ k := by
  unfold walkVertices
  exact Finset.card_image_le.trans (by simp)

/-- The multiplicities of the edges of a closed walk of length `k` add up to `k`. -/
private lemma sum_edgeMult (w : Fin k → ℕ) {T : Finset (ℕ × ℕ)} (hT : walkEdges w ⊆ T) :
    ∑ p ∈ T, edgeMult w p = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k))) (t := T)
    (f := walkEdge w) (by intro t _; exact hT (mem_walkEdges.mpr ⟨t, rfl⟩))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- A predicate on `Fin k` that holds somewhere and fails somewhere holds at some `t` and fails
at `t + 1`. -/
private lemma exists_exit (P : Fin k → Prop) (h₁ : ∃ t, P t) (h₂ : ∃ t, ¬ P t) :
    ∃ t, P t ∧ ¬ P (finRotate k t) := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  by_contra! hc
  have key : ∀ m : ℕ, P ((finRotate k)^[m] t₁) := by
    intro m
    induction m with
    | zero => exact ht₁
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hc _ ih
  have := NeZero.of_pos t₁.pos
  have h := key (t₂ - t₁).val
  rw [← congrFun (finCycle_eq_finRotate_iterate (k := t₂ - t₁)) t₁, finCycle_apply,
    add_sub_cancel] at h
  exact ht₂ h

/-- If a closed walk visits `S` and its complement and traverses `e` at most once, some step whose
edge is not `e` has exactly one end in `S`; adding its other end `v` to `S` puts both ends in. -/
private lemma exists_crossing (w : Fin k → ℕ) {e : ℕ × ℕ} (he : edgeMult w e ≤ 1)
    {S : Finset ℕ} (h₁ : ∃ t, w t ∈ S) (h₂ : ∃ t, w t ∉ S) :
    ∃ c v, v ∈ walkVertices w ∧ v ∉ S ∧ walkEdge w c ≠ e ∧
      ¬(w c ∈ S ∧ w (finRotate k c) ∈ S) ∧ w c ∈ insert v S ∧
        w (finRotate k c) ∈ insert v S := by
  obtain ⟨a, ha, ha'⟩ : ∃ a, w a ∈ S ∧ w (finRotate k a) ∉ S :=
    exists_exit (fun t => w t ∈ S) h₁ h₂
  obtain ⟨b, hb, hb'⟩ : ∃ b, w b ∉ S ∧ w (finRotate k b) ∈ S := by
    simpa using exists_exit (fun t => w t ∉ S) h₂ (h₁.imp fun t ht => not_not.mpr ht)
  by_cases hae : walkEdge w a = e
  · by_cases hbe : walkEdge w b = e
    · exfalso
      have hab : a ≠ b := fun hab => by subst hab; exact hb ha
      have : 1 < edgeMult w e := by
        rw [edgeMult, Finset.one_lt_card]
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hae⟩, b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbe⟩, hab⟩
      omega
    · exact ⟨b, w b, mem_walkVertices.mpr ⟨b, rfl⟩, hb, hbe, fun h => hb h.1,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb'⟩
  · exact ⟨a, w (finRotate k a), mem_walkVertices.mpr ⟨_, rfl⟩, ha', hae, fun h => ha' h.2,
      Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ _⟩

private lemma card_sdiff_le_aux (w : Fin k → ℕ) (e : ℕ × ℕ) (he : edgeMult w e ≤ 1) :
    ∀ (N : ℕ) (S : Finset ℕ), (∃ t, w t ∈ S) → (walkVertices w \ S).card = N →
      N ≤ ((walkEdges w).filter fun p => p ≠ e ∧ ¬(p.1 ∈ S ∧ p.2 ∈ S)).card := by
  intro N
  induction N with
  | zero => intros; exact Nat.zero_le _
  | succ N ih =>
    intro S hS hN
    have h₂ : ∃ t, w t ∉ S := by
      obtain ⟨v, hv⟩ : (walkVertices w \ S).Nonempty := by
        rw [← Finset.card_pos, hN]
        exact Nat.succ_pos N
      rw [Finset.mem_sdiff] at hv
      obtain ⟨t, rfl⟩ := mem_walkVertices.mp hv.1
      exact ⟨t, hv.2⟩
    obtain ⟨c, v, hvV, hvS, hce, hcS, hc₁, hc₂⟩ := exists_crossing w he hS h₂
    have hN' : (walkVertices w \ insert v S).card = N := by
      have h := Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvV, hvS⟩)
      rw [← Finset.sdiff_insert, hN] at h
      omega
    have key := ih (insert v S) (hS.imp fun t ht => Finset.mem_insert_of_mem ht) hN'
    have hp : walkEdge w c ∈ (walkEdges w).filter fun p => p ≠ e ∧ ¬(p.1 ∈ S ∧ p.2 ∈ S) :=
      Finset.mem_filter.mpr ⟨mem_walkEdges.mpr ⟨c, rfl⟩, hce,
        fun h => hcS ((walkEdge_mem_and_mem_iff w c S).mp h)⟩
    have hsub : ((walkEdges w).filter fun p => p ≠ e ∧ ¬(p.1 ∈ insert v S ∧ p.2 ∈ insert v S)) ⊆
        ((walkEdges w).filter fun p => p ≠ e ∧ ¬(p.1 ∈ S ∧ p.2 ∈ S)).erase (walkEdge w c) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨?_, hq.1, hq.2.1,
        fun h => hq.2.2 ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩⟩
      rintro rfl
      exact hq.2.2 ((walkEdge_mem_and_mem_iff w c _).mpr ⟨hc₁, hc₂⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at hle
    have hpos := Finset.card_pos.mpr ⟨_, hp⟩
    omega

/-- **Discovery bound.** If a closed walk visits `S` and traverses `e` at most once, the number of
its vertices outside `S` is at most the number of its edges other than `e` with an end outside
`S`. -/
private lemma card_sdiff_le (w : Fin k → ℕ) (e : ℕ × ℕ) (he : edgeMult w e ≤ 1)
    (S : Finset ℕ) (hS : ∃ t, w t ∈ S) :
    (walkVertices w \ S).card ≤
      ((walkEdges w).filter fun p => p ≠ e ∧ ¬(p.1 ∈ S ∧ p.2 ∈ S)).card :=
  card_sdiff_le_aux w e he _ S hS rfl

private lemma card_sdiff_le_erase (w : Fin k → ℕ) (e : ℕ × ℕ) (he : edgeMult w e ≤ 1)
    (S : Finset ℕ) (hS : ∃ t, w t ∈ S) :
    (walkVertices w \ S).card ≤ ((walkEdges w).erase e).card := by
  refine (card_sdiff_le w e he S hS).trans (Finset.card_le_card ?_)
  intro q hq
  rw [Finset.mem_filter] at hq
  exact Finset.mem_erase.mpr ⟨hq.2.1, hq.1⟩

/-- A closed walk of positive length visits at most one more vertex than it has edges. -/
private lemma card_walkVertices_le (w : Fin k → ℕ) (hk : 0 < k) :
    (walkVertices w).card ≤ (walkEdges w).card + 1 := by
  have h := card_sdiff_le_erase w (1, 0) ((edgeMult_one_zero w).trans_le zero_le_one) {w ⟨0, hk⟩}
    ⟨⟨0, hk⟩, Finset.mem_singleton_self _⟩
  have h1 : (walkVertices w).card ≤
      (walkVertices w \ {w ⟨0, hk⟩}).card + ({w ⟨0, hk⟩} : Finset ℕ).card :=
    Finset.card_le_card_sdiff_add_card
  have h2 := Finset.card_erase_le (s := walkEdges w) (a := ((1, 0) : ℕ × ℕ))
  rw [Finset.card_singleton] at h1
  omega

private lemma two_mul_card_walkEdges_le (w : Fin k → ℕ)
    (hw : ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) : 2 * (walkEdges w).card ≤ k := by
  have h := Finset.sum_le_sum (f := fun _ => 2) (g := edgeMult w) hw
  rw [sum_edgeMult w (Finset.Subset.refl _)] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

/-- A closed walk of length `k` that traverses each of its edges at least twice visits at most
`k / 2 + 1` vertices. -/
theorem two_mul_card_walkVertices_le (w : Fin k → ℕ)
    (hw : ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) :
    2 * (walkVertices w).card ≤ k + 2 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := card_walkVertices_le_k w
    omega
  · have hV := card_walkVertices_le w hk
    have hE := two_mul_card_walkEdges_le w hw
    omega

/-- A closed walk of length `k` that traverses each of its edges at least twice and visits
exactly `k / 2 + 1` vertices traverses each of its edges exactly twice. -/
theorem edgeMult_eq_two_of_two_mul_card_walkVertices_eq (w : Fin k → ℕ)
    (hw : ∀ p ∈ walkEdges w, 2 ≤ edgeMult w p) (hv : 2 * (walkVertices w).card = k + 2) :
    ∀ p ∈ walkEdges w, edgeMult w p = 2 := by
  intro p hp
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := card_walkVertices_le_k w
    omega
  have hV := card_walkVertices_le w hk
  refine le_antisymm ?_ (hw p hp)
  by_contra! hlt
  have h := Finset.sum_lt_sum (f := fun _ => 2) (g := edgeMult w) hw ⟨p, hp, hlt⟩
  rw [sum_edgeMult w (Finset.Subset.refl _)] at h
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

/-- Two closed walks of length `k` that share an edge, and together traverse each of their edges
at least twice, visit at most `k` vertices. -/
theorem card_walkVertices_union_le (w₁ w₂ : Fin k → ℕ)
    (hshare : (walkEdges w₁ ∩ walkEdges w₂).Nonempty)
    (hmult : ∀ p ∈ walkEdges w₁ ∪ walkEdges w₂, 2 ≤ edgeMult w₁ p + edgeMult w₂ p) :
    (walkVertices w₁ ∪ walkVertices w₂).card ≤ k := by
  obtain ⟨e, he⟩ := hshare
  rw [Finset.mem_inter] at he
  obtain ⟨t₂, ht₂⟩ := mem_walkEdges.mp he.2
  have hk : 0 < k := t₂.pos
  have hs₁ : ∑ p ∈ walkEdges w₁ ∪ walkEdges w₂, edgeMult w₁ p = k :=
    sum_edgeMult w₁ Finset.subset_union_left
  have hs₂ : ∑ p ∈ walkEdges w₁ ∪ walkEdges w₂, edgeMult w₂ p = k :=
    sum_edgeMult w₂ Finset.subset_union_right
  have hsum : ∑ p ∈ walkEdges w₁ ∪ walkEdges w₂, (edgeMult w₁ p + edgeMult w₂ p) = 2 * k := by
    rw [Finset.sum_add_distrib, hs₁, hs₂]
    omega
  -- The vertices of `w₂` outside `w₁` are discovered along edges of `w₂` that are not edges of
  -- `w₁`.
  have hS₂ : ∃ t, w₂ t ∈ walkVertices w₁ := by
    have h := walkEdge_mem_walkVertices he.1
    rw [← ht₂, walkEdge_mem_and_mem_iff] at h
    exact ⟨t₂, h.1⟩
  have hD₂ : (walkVertices w₂ \ walkVertices w₁).card ≤ (walkEdges w₂ \ walkEdges w₁).card := by
    refine (card_sdiff_le w₂ (1, 0) ((edgeMult_one_zero w₂).trans_le zero_le_one) _ hS₂).trans
      (Finset.card_le_card ?_)
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_sdiff]
    exact ⟨hq.1, fun hq₁ => hq.2.2 (walkEdge_mem_walkVertices hq₁)⟩
  have hV : (walkVertices w₁ ∪ walkVertices w₂).card =
      (walkVertices w₂ \ walkVertices w₁).card + (walkVertices w₁).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  have hE : (walkEdges w₁ ∪ walkEdges w₂).card =
      (walkEdges w₂ \ walkEdges w₁).card + (walkEdges w₁).card := by
    rw [Finset.card_sdiff_add_card, Finset.union_comm]
  have hEk : 2 * (walkEdges w₁ ∪ walkEdges w₂).card ≤ 2 * k := by
    have h := Finset.sum_le_sum (f := fun _ => 2)
      (g := fun p => edgeMult w₁ p + edgeMult w₂ p) hmult
    simp only [Finset.sum_const, smul_eq_mul] at h
    omega
  rcases le_or_gt (edgeMult w₁ e) 1 with h1 | h1
  · -- `w₁` traverses `e` once, so it visits at most as many vertices as it has edges.
    have hD₁ := card_sdiff_le_erase w₁ e h1 {w₁ ⟨0, hk⟩} ⟨⟨0, hk⟩, Finset.mem_singleton_self _⟩
    rw [Finset.card_erase_of_mem he.1] at hD₁
    have h1' : (walkVertices w₁).card ≤
        (walkVertices w₁ \ {w₁ ⟨0, hk⟩}).card + ({w₁ ⟨0, hk⟩} : Finset ℕ).card :=
      Finset.card_le_card_sdiff_add_card
    rw [Finset.card_singleton] at h1'
    have hpos : 0 < (walkEdges w₁).card := Finset.card_pos.mpr ⟨e, he.1⟩
    omega
  · -- `e` is traversed at least three times in total, so there are fewer than `k` edges.
    have hm₂ := one_le_edgeMult he.2
    have hlt := Finset.sum_lt_sum (f := fun _ => 2)
      (g := fun p => edgeMult w₁ p + edgeMult w₂ p) hmult
      ⟨e, Finset.mem_union.mpr (Or.inl he.1), show 2 < edgeMult w₁ e + edgeMult w₂ e by omega⟩
    simp only [Finset.sum_const, smul_eq_mul] at hlt
    have hV₁ := card_walkVertices_le w₁ hk
    omega

/-- A map `Fin k → Fin n` with nonempty domain and at most `v` values factors through `Fin v`. -/
private lemma exists_factor {n v : ℕ} (w : Fin k → Fin n) (hk : 0 < k)
    (hw : (univ.image w).card ≤ v) : ∃ f : Fin v → Fin n, ∃ g : Fin k → Fin v, f ∘ g = w := by
  have : Nonempty ↥(univ.image w) :=
    ⟨⟨w ⟨0, hk⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩⟩
  obtain ⟨e⟩ : Nonempty (↥(univ.image w) ↪ Fin v) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact hw)
  refine ⟨fun i => (Function.invFun e i : ↥(univ.image w)),
    fun t => e ⟨w t, Finset.mem_image_of_mem w (Finset.mem_univ t)⟩, ?_⟩
  funext t
  exact congrArg Subtype.val (Function.leftInverse_invFun e.injective
    ⟨w t, Finset.mem_image_of_mem w (Finset.mem_univ t)⟩)

/-- There are at most `(n + 1)^v v^k` maps `Fin k → Fin n` taking at most `v` values. -/
theorem card_filter_card_image_le (k n v : ℕ) :
    (univ.filter fun w : Fin k → Fin n => (univ.image w).card ≤ v).card ≤
      (n + 1) ^ v * v ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · calc _ ≤ (univ : Finset (Fin 0 → Fin n)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ ≤ (n + 1) ^ v * v ^ 0 := by
        rw [pow_zero, mul_one]
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero n))
  · calc _ ≤ ((univ : Finset ((Fin v → Fin n) × (Fin k → Fin v))).image
          fun fg => fg.1 ∘ fg.2).card := by
          apply Finset.card_le_card
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨f, g, hfg⟩ := exists_factor w hk hw.2
          exact Finset.mem_image.mpr ⟨(f, g), Finset.mem_univ _, hfg⟩
      _ ≤ (univ : Finset ((Fin v → Fin n) × (Fin k → Fin v))).card := Finset.card_image_le
      _ = n ^ v * v ^ k := by simp
      _ ≤ (n + 1) ^ v * v ^ k := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) v) le_rfl

end MathlibExt.Probability.WignerSemicircle
