/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Ideal
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Prod

/-!
# Countable atomless Boolean algebras are isomorphic

Any two nontrivial, countable, atomless Boolean algebras are order-isomorphic. The proof is a
back-and-forth construction of finite partial isomorphisms ("matchings" of finite partitions), extended
along the cofinal sets given by each element of either algebra.

## Main declarations

* `nonempty_orderIso_of_countable_atomless_booleanAlgebra`
-/

@[expose] public section

namespace CountableAtomlessBooleanAlgebraIso

variable {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]

private lemma sup_le_sup_iff {ι : Type*} (f : ι → A)
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) (s t : Finset ι) :
    s.sup f ≤ t.sup f ↔ ∀ i ∈ s, i ∉ t → f i = ⊥ := by
  classical
  constructor
  · intro h i hi hit
    have hd' : Disjoint (f i) (t.sup f) := by
      apply Finset.disjoint_sup_right.mpr
      intro j hj
      exact hd (fun hij => hit (hij ▸ hj))
    exact hd'.eq_bot_of_le ((Finset.le_sup hi).trans h)
  · intro h
    apply Finset.sup_le
    intro i hi
    by_cases hit : i ∈ t
    · exact Finset.le_sup hit
    · rw [h i hi hit]
      exact bot_le

private lemma matching_split (hB : ∀ b : B, ¬ IsAtom b) (a₀ a₁ : A) (b : B)
    (hz : a₀ ⊔ a₁ = ⊥ ↔ b = ⊥) :
    ∃ b₀ b₁ : B, b₀ ⊔ b₁ = b ∧ Disjoint b₀ b₁ ∧
      (a₀ = ⊥ ↔ b₀ = ⊥) ∧ (a₁ = ⊥ ↔ b₁ = ⊥) := by
  classical
  by_cases h₀ : a₀ = ⊥
  · refine ⟨⊥, b, bot_sup_eq b, disjoint_bot_left, ?_, ?_⟩
    · exact iff_of_true h₀ rfl
    · simpa only [h₀, bot_sup_eq] using hz
  by_cases h₁ : a₁ = ⊥
  · refine ⟨b, ⊥, sup_bot_eq b, disjoint_bot_right, ?_, ?_⟩
    · simpa only [h₁, sup_bot_eq] using hz
    · exact iff_of_true h₁ rfl
  have hb : b ≠ ⊥ := fun h => h₀ (sup_eq_bot_iff.mp (hz.mpr h)).1
  have hc : ∃ c : B, c < b ∧ c ≠ ⊥ := by
    by_contra hn
    apply hB b
    refine ⟨hb, fun c hcb => ?_⟩
    by_contra hc₀
    exact hn ⟨c, hcb, hc₀⟩
  obtain ⟨c, hcb, hc₀⟩ := hc
  have hd₀ : b ⊓ cᶜ ≠ ⊥ := by
    intro h
    exact hcb.not_ge (disjoint_compl_right_iff.mp (disjoint_iff.mpr h))
  refine ⟨c, b ⊓ cᶜ, ?_, ?_, iff_of_false h₀ hc₀, iff_of_false h₁ hd₀⟩
  · simpa only [inf_eq_right.mpr hcb.le] using (sup_inf_inf_compl (x := b) (y := c))
  · exact disjoint_compl_right.mono_right inf_le_right

private def splitCells {ι : Type*} (u v : ι → A) (i : ι × Bool) : A :=
  if i.2 then u i.1 else v i.1

private lemma splitCells_sup {ι : Type*} (u v : ι → A) (s : Finset ι) :
    (s ×ˢ (Finset.univ : Finset Bool)).sup (splitCells u v) =
      s.sup (fun i => u i ⊔ v i) := by
  classical
  rw [Finset.sup_product_left]
  apply Finset.sup_congr rfl
  intro i hi
  simp [splitCells]

private lemma splitCells_le {ι : Type*} (f u v : ι → A)
    (hs : ∀ i, u i ⊔ v i = f i) (i : ι × Bool) :
    splitCells u v i ≤ f i.1 := by
  rcases i with ⟨i, e⟩
  cases e
  · exact le_sup_right.trans_eq (hs i)
  · exact le_sup_left.trans_eq (hs i)

private lemma splitCells_pairwise {ι : Type*} (f u v : ι → A)
    (hf : Pairwise fun i j => Disjoint (f i) (f j))
    (hs : ∀ i, u i ⊔ v i = f i) (hd : ∀ i, Disjoint (u i) (v i)) :
    Pairwise fun i j => Disjoint (splitCells u v i) (splitCells u v j) := by
  intro ⟨i, e⟩ ⟨j, d⟩ hne
  by_cases hij : i = j
  · subst j
    cases e <;> cases d
    · exact (hne rfl).elim
    · exact (hd i).symm
    · exact hd i
    · exact (hne rfl).elim
  · exact (hf hij).mono (splitCells_le f u v hs _) (splitCells_le f u v hs _)

private structure Matching (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B] where
  Index : Type
  finiteIndex : Fintype Index
  left : Index → A
  right : Index → B
  left_disjoint : Pairwise fun i j => Disjoint (left i) (left j)
  right_disjoint : Pairwise fun i j => Disjoint (right i) (right j)
  left_total : Finset.univ.sup left = ⊤
  right_total : Finset.univ.sup right = ⊤
  zero_iff : ∀ i, left i = ⊥ ↔ right i = ⊥

attribute [instance] Matching.finiteIndex

namespace Matching

private def Maps (p : Matching A B) (a : A) (b : B) : Prop :=
  ∃ s : Finset p.Index, s.sup p.left = a ∧ s.sup p.right = b

private lemma maps_le_iff (p : Matching A B) {a a' : A} {b b' : B}
    (h : p.Maps a b) (h' : p.Maps a' b') : a ≤ a' ↔ b ≤ b' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  rw [sup_le_sup_iff p.left p.left_disjoint, sup_le_sup_iff p.right p.right_disjoint]
  exact forall_congr' fun i => forall_congr' fun _ => imp_congr_right fun _ => p.zero_iff i

private lemma maps_unique (p : Matching A B) {a : A} {b b' : B}
    (h : p.Maps a b) (h' : p.Maps a b') : b = b' :=
  le_antisymm ((p.maps_le_iff h h').mp le_rfl) ((p.maps_le_iff h' h).mp le_rfl)

private instance extensionPreorder : Preorder (Matching A B) where
  le p q := ∀ ⦃a b⦄, p.Maps a b → q.Maps a b
  le_refl _ _ _ h := h
  le_trans _ _ _ hpq hqr _ _ h := hqr (hpq h)

private def comm (p : Matching A B) : Matching B A where
  Index := p.Index
  finiteIndex := p.finiteIndex
  left := p.right
  right := p.left
  left_disjoint := p.right_disjoint
  right_disjoint := p.left_disjoint
  left_total := p.right_total
  right_total := p.left_total
  zero_iff i := (p.zero_iff i).symm

private lemma maps_comm (p : Matching A B) {a : A} {b : B} :
    p.comm.Maps b a ↔ p.Maps a b := by
  constructor
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, ht, hs⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, ht, hs⟩

private def initial (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] : Matching A B where
  Index := Unit
  finiteIndex := inferInstance
  left _ := ⊤
  right _ := ⊤
  left_disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  right_disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  left_total := by simp
  right_total := by simp
  zero_iff _ := iff_of_false top_ne_bot top_ne_bot

private lemma extend_left (hB : ∀ b : B, ¬ IsAtom b) (p : Matching A B) (x : A) :
    ∃ q : Matching A B, p ≤ q ∧ ∃ y : B, q.Maps x y := by
  classical
  let u : p.Index → A := fun i => p.left i ⊓ x
  let v : p.Index → A := fun i => p.left i ⊓ xᶜ
  have hs : ∀ i, u i ⊔ v i = p.left i := fun i => sup_inf_inf_compl
  have hd : ∀ i, Disjoint (u i) (v i) := fun i =>
    disjoint_compl_right.mono inf_le_right inf_le_right
  have hex (i : p.Index) := matching_split hB (u i) (v i) (p.right i)
    ((hs i) ▸ p.zero_iff i)
  choose u' v' hs' hd' hz₀ hz₁ using hex
  let q : Matching A B := {
    Index := p.Index × Bool
    finiteIndex := inferInstance
    left := splitCells u v
    right := splitCells u' v'
    left_disjoint := splitCells_pairwise p.left u v p.left_disjoint hs hd
    right_disjoint := splitCells_pairwise p.right u' v' p.right_disjoint hs' hd'
    left_total := by
      rw [← Finset.univ_product_univ, splitCells_sup]
      simpa only [hs] using p.left_total
    right_total := by
      rw [← Finset.univ_product_univ, splitCells_sup]
      simpa only [hs'] using p.right_total
    zero_iff := by
      rintro ⟨i, e⟩
      cases e
      · exact hz₁ i
      · exact hz₀ i }
  refine ⟨q, ?_, ?_⟩
  · intro a b hab
    obtain ⟨s, ha, hb⟩ := hab
    refine ⟨s ×ˢ Finset.univ, ?_, ?_⟩
    · change (s ×ˢ Finset.univ).sup (splitCells u v) = a
      rw [splitCells_sup]
      simpa only [hs] using ha
    · change (s ×ˢ Finset.univ).sup (splitCells u' v') = b
      rw [splitCells_sup]
      simpa only [hs'] using hb
  · let s : Finset q.Index := Finset.univ.image (fun i : p.Index => (i, true))
    refine ⟨s.sup q.right, s, ?_, rfl⟩
    change (Finset.univ.image (fun i : p.Index => (i, true))).sup (splitCells u v) = x
    rw [Finset.sup_image]
    change Finset.univ.sup (fun i => p.left i ⊓ x) = x
    rw [← Finset.sup_inf_distrib_right, p.left_total, top_inf_eq]

private def leftCofinal (hB : ∀ b : B, ¬ IsAtom b) (a : A) : Order.Cofinal (Matching A B) where
  carrier := {p | ∃ b, p.Maps a b}
  isCofinal p := by
    obtain ⟨q, hpq, hq⟩ := extend_left hB p a
    exact ⟨q, hq, hpq⟩

private def rightCofinal (hA : ∀ a : A, ¬ IsAtom a) (b : B) : Order.Cofinal (Matching A B) where
  carrier := {p | ∃ a, p.Maps a b}
  isCofinal p := by
    obtain ⟨q, hpq, a, hq⟩ := extend_left hA p.comm b
    refine ⟨q.comm, ⟨a, (q.maps_comm).mpr hq⟩, ?_⟩
    intro a' b' hab
    exact (q.maps_comm).mpr (hpq ((p.maps_comm).mpr hab))

end Matching

end CountableAtomlessBooleanAlgebraIso

/-- Any two nontrivial countable atomless Boolean algebras are order-isomorphic. -/
theorem nonempty_orderIso_of_countable_atomless_booleanAlgebra
    (A : Type*) (B : Type*) [BooleanAlgebra A] [BooleanAlgebra B]
    [Nontrivial A] [Nontrivial B] [Countable A] [Countable B]
    (hA : ∀ a : A, ¬ IsAtom a) (hB : ∀ b : B, ¬ IsAtom b) :
    Nonempty (A ≃o B) := by
  classical
  cases nonempty_encodable A
  cases nonempty_encodable B
  let D : A ⊕ B → Order.Cofinal (CountableAtomlessBooleanAlgebraIso.Matching A B) :=
    Sum.elim (CountableAtomlessBooleanAlgebraIso.Matching.leftCofinal hB)
      (CountableAtomlessBooleanAlgebraIso.Matching.rightCofinal hA)
  let I := Order.idealOfCofinals (CountableAtomlessBooleanAlgebraIso.Matching.initial A B) D
  have hleft (a : A) : ∃ b : B, ∃ p ∈ I, p.Maps a b := by
    obtain ⟨p, hp, hpI⟩ := Order.cofinal_meets_idealOfCofinals
      (CountableAtomlessBooleanAlgebraIso.Matching.initial A B) D (Sum.inl a)
    obtain ⟨b, hab⟩ := hp
    exact ⟨b, p, hpI, hab⟩
  have hright (b : B) : ∃ a : A, ∃ p ∈ I, p.Maps a b := by
    obtain ⟨p, hp, hpI⟩ := Order.cofinal_meets_idealOfCofinals
      (CountableAtomlessBooleanAlgebraIso.Matching.initial A B) D (Sum.inr b)
    obtain ⟨a, hab⟩ := hp
    exact ⟨a, p, hpI, hab⟩
  choose f hf using hleft
  have horder (a a' : A) : f a ≤ f a' ↔ a ≤ a' := by
    obtain ⟨p, hp, ha⟩ := hf a
    obtain ⟨q, hq, ha'⟩ := hf a'
    obtain ⟨r, hr, hpr, hqr⟩ := I.directed p hp q hq
    exact (r.maps_le_iff (hpr ha) (hqr ha')).symm
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, p, hp, hab⟩ := hright b
    obtain ⟨q, hq, ha⟩ := hf a
    obtain ⟨r, hr, hpr, hqr⟩ := I.directed p hp q hq
    exact ⟨a, r.maps_unique (hqr ha) (hpr hab)⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f horder) hsurj⟩
