/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Rho

/-!
# Selecting far-apart panels

Balls of the graph distance are small, and a family in which each member conflicts with few
others has a large conflict-free subfamily.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/- **Greedy selection**: if each member conflicts with at most `d` members (itself included),
some conflict-free subfamily has at least a `1/d` share. -/
theorem greedy {ι : Type*} (conf : ι → ι → Prop) [DecidableRel conf]
    (hsymm : ∀ i j, conf i j → conf j i) (d : ℕ) :
    ∀ F : Finset ι, (∀ i ∈ F, (F.filter (conf i)).card ≤ d) → (∀ i ∈ F, conf i i) →
      ∃ G ⊆ F, (∀ i ∈ G, ∀ j ∈ G, i ≠ j → ¬conf i j) ∧ F.card ≤ d * G.card := by
  classical
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hdeg hrefl
    rcases F.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · set F' := F.filter fun j => ¬conf i j
      have hF' : F' ⊂ F := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : i ∈ F' := h ▸ hi
        exact (Finset.mem_filter.mp this).2 (hrefl i hi)
      obtain ⟨G, hG, hfree, hcard⟩ := ih F' hF'
        (fun j hj => le_trans (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.filter_subset _ _))) (hdeg j (Finset.filter_subset _ _ hj)))
        (fun j hj => hrefl j (Finset.filter_subset _ _ hj))
      have hiG : i ∉ G := fun h => (Finset.mem_filter.mp (hG h)).2 (hrefl i hi)
      refine ⟨insert i G, Finset.insert_subset hi (hG.trans (Finset.filter_subset _ _)), ?_, ?_⟩
      · intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact fun h => (Finset.mem_filter.mp (hG hb)).2 h
        · exact fun h => (Finset.mem_filter.mp (hG ha)).2 (hsymm _ _ h)
        · exact hfree a ha b hb hab
      · rw [Finset.card_insert_of_notMem hiG]
        have hsplit := Finset.card_filter_add_card_filter_not (s := F) (conf i)
        have := hdeg i hi
        have hF'c : F'.card = (F.filter fun j => ¬conf i j).card := rfl
        rw [mul_add, mul_one]
        omega

/- Prefixes of `x` longer than its common prefix with `v` lie on the path between them. -/
theorem take_mem_pathE {x v : List Bool} {j : ℕ} (hj1 : (lcp x v).length + 2 ≤ j)
    (hj2 : j ≤ x.length) : x.take j ∈ pathE x v := by
  have hx0 : x ≠ [] := by rintro rfl; simp at hj2; omega
  have hlen : (x.take j).length = j := by simp; omega
  have hin : x.take j ∈ ancE x := (mem_ancE_iff hx0).mpr ⟨List.take_prefix _ _,
    fun h => by rw [h] at hlen; simp at hlen; omega,
    fun h => by rw [h] at hlen; simp at hlen; omega⟩
  have hout : x.take j ∉ ancE v := by
    intro h
    have hv0 : v ≠ [] := by rintro rfl; simp [ancE] at h
    have hp := ((mem_ancE_iff hv0).mp h).1
    have := (prefix_lcp_iff.mpr ⟨List.take_prefix _ _, hp⟩).length_le
    omega
  exact Finset.mem_symmDiff.mpr (Or.inl ⟨hin, hout⟩)

/- Vertices within graph distance `D` share all but `D + 1` levels with each other. -/
theorem len_le_of_gdist {x v : List Bool} : x.length ≤ (lcp x v).length + gdist x v + 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.Icc ((lcp x v).length + 2) x.length).image (x.take ·) ⊆ pathE x v := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_Icc] at hj
    exact take_mem_pathE hj.1 hj.2
  have hinj : Set.InjOn (x.take ·) (Finset.Icc ((lcp x v).length + 2) x.length : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have := congrArg List.length hij
    simp at this; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at this
  unfold gdist at hcon
  omega

theorem lcp_comm (a b : List Bool) : lcp a b = lcp b a := by
  have h1 : lcp a b <+: lcp b a := prefix_lcp_iff.mpr ⟨lcp_prefix_right a b, lcp_prefix_left a b⟩
  have h2 : lcp b a <+: lcp a b := prefix_lcp_iff.mpr ⟨lcp_prefix_right b a, lcp_prefix_left b a⟩
  exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)

/- The candidates for a vertex within graph distance `D` of `x`. -/
def ballSet (x : List Bool) (D : ℕ) : Finset (List Bool) :=
  (Finset.range (D + 2)).biUnion fun j => (allLists (D + 1)).image (x.take (x.length - j) ++ ·)

theorem mem_ballSet {x v : List Bool} {D : ℕ} (h : gdist x v ≤ D) : v ∈ ballSet x D := by
  have h1 := len_le_of_gdist (x := x) (v := v)
  have h2 := len_le_of_gdist (x := v) (v := x)
  rw [gdist_comm, lcp_comm] at h2
  have hm : (lcp x v).length ≤ x.length := (lcp_prefix_left x v).length_le
  simp only [ballSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨x.length - (lcp x v).length, by omega, v.drop (lcp x v).length,
    mem_allLists (by simp; omega), ?_⟩
  rw [show x.length - (x.length - (lcp x v).length) = (lcp x v).length by omega]
  rw [← List.prefix_iff_eq_take.mp (lcp_prefix_left x v)]
  exact List.prefix_iff_eq_append.mp (lcp_prefix_right x v)

theorem card_ballSet (x : List Bool) (D : ℕ) : (ballSet x D).card ≤ (D + 2) * 2 ^ (D + 2) := by
  unfold ballSet
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ j ∈ Finset.range (D + 2),
      ((allLists (D + 1)).image (x.take (x.length - j) ++ ·)).card ≤ 2 ^ (D + 2) :=
    fun j _ => (Finset.card_image_le).trans (by
      have := card_allLists (D + 1)
      rw [show D + 1 + 1 = D + 2 from rfl] at this; omega)
  refine (Finset.sum_le_sum this).trans ?_
  simp

/- Two vertices below a common vertex `e` are within the sum of their depths below `e`. -/
theorem gdist_le_of_prefix {e r r' : List Bool} (h : e <+: r) (h' : e <+: r') :
    gdist r r' ≤ (r.length - e.length) + (r'.length - e.length) := by
  classical
  have side : ∀ {a b : List Bool}, e <+: a → e <+: b →
      ancE a \ ancE b ⊆ (Finset.Ioc e.length a.length).image (a.take ·) := by
    intro a b ha hb p hp
    simp only [Finset.mem_sdiff] at hp
    have ha0 : a ≠ [] := by rintro rfl; simp [ancE] at hp
    obtain ⟨hpa, hp0, hp1⟩ := (mem_ancE_iff ha0).mp hp.1
    simp only [Finset.mem_image, Finset.mem_Ioc]
    refine ⟨p.length, ⟨?_, hpa.length_le⟩, (List.prefix_iff_eq_take.mp hpa).symm⟩
    by_contra hle
    push Not at hle
    have hpe : p <+: e := by
      rcases prefix_or_prefix hpa ha with k | k
      · exact k
      · exact k.eq_of_length (le_antisymm k.length_le hle) ▸ List.prefix_refl _
    have hb0 : b ≠ [] := by rintro rfl; simp only [List.prefix_nil] at hb; subst hb; simp only
        [List.prefix_nil] at hpe; exact hp0 hpe
    exact hp.2 ((mem_ancE_iff hb0).mpr ⟨hpe.trans hb, hp0, hp1⟩)
  unfold gdist pathE
  rw [symmDiff_def]
  refine (Finset.card_union_le _ _).trans ?_
  have k1 := (Finset.card_le_card (side h h')).trans Finset.card_image_le
  have k2 := (Finset.card_le_card (side h' h)).trans Finset.card_image_le
  simp only [Nat.card_Ioc] at k1 k2
  omega

/- An edge of the hat of `r`, or of a short path from `r`, is a prefix of an endpoint close to
it. -/
theorem near_of_hat {γ : ℕ} {r e : List Bool} (he : e ∈ hat γ r) :
    e <+: r ∧ r.length < e.length + γ := by
  simp only [hat, Finset.mem_filter] at he
  have hr0 : r ≠ [] := by rintro rfl; simp [ancE] at he
  exact ⟨((mem_ancE_iff hr0).mp he.1).1, he.2⟩

theorem near_of_path {γ : ℕ} {r r' e : List Bool} (he : e ∈ pathE r r') (hγ : gdist r r' < γ) :
    (e <+: r ∧ r.length < e.length + γ + 1) ∨ (e <+: r' ∧ r'.length < e.length + γ + 1) := by
  have h1 := len_le_of_gdist (x := r) (v := r')
  have h2 := len_le_of_gdist (x := r') (v := r)
  rw [gdist_comm, lcp_comm] at h2
  have long : ∀ {a b : List Bool}, e ∈ ancE a → e ∉ ancE b → e <+: a ∧
      (lcp a b).length < e.length := by
    intro a b ha hb
    have ha0 : a ≠ [] := by rintro rfl; simp [ancE] at ha
    obtain ⟨hpa, hp0, hp1⟩ := (mem_ancE_iff ha0).mp ha
    refine ⟨hpa, ?_⟩
    by_contra hle
    push Not at hle
    have hpe : e <+: lcp a b := by
      rcases prefix_or_prefix hpa (lcp_prefix_left a b) with k | k
      · exact k
      · exact k.eq_of_length (le_antisymm k.length_le hle) ▸ List.prefix_refl _
    have hb0 : b ≠ [] := by
      rintro rfl
      have : lcp a [] = [] := by cases a <;> rfl
      rw [this] at hpe; exact hp0 (List.prefix_nil.mp hpe)
    exact hb ((mem_ancE_iff hb0).mpr ⟨hpe.trans (lcp_prefix_right a b), hp0, hp1⟩)
  rcases Finset.mem_symmDiff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨k1, k2⟩ := long ha hb
    exact Or.inl ⟨k1, by omega⟩
  · obtain ⟨k1, k2⟩ := long ha hb
    rw [lcp_comm] at k2
    exact Or.inr ⟨k1, by omega⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
