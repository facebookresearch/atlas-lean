/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Deletion

/-!
# Short quartets determine a binary tree

Call a tree `W`-good if its leaves can be removed one at a time, each removed leaf `z` forming
a cherry `{x, z}` whose two neighbouring subtrees `B₁`, `B₂` contain leaves `c₁`, `c₂` with
`d(x, z) ≤ W` and `d(c₁, c₂) ≤ W`, until at most three leaves remain. If another tree on the
same labels displays every quartet `ab|cd` of a `W`-good tree with `d(a, b) ≤ W` and
`d(c, d) ≤ W`, the two trees have the same sides.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/-- **Trees reducible by short cherries.** A tree is `W`-good if it has at most three leaves, or it
has a cherry `{x, z}` whose neighbouring subtrees `B₁`, `B₂` have leaves `c₁`, `c₂` with
`d(x, z) ≤ W` and `d(c₁, c₂) ≤ W`, and the tree with `z` deleted is `W`-good. -/
inductive CherryGood (W : ℝ) : UTree X → Prop
  | small {T : UTree X} : T.labels.length ≤ 3 → CherryGood W T
  | step {T T₀ : UTree X} {x z c₁ c₂ : X} {B₁ B₂ : Finset X} :
      x ≠ z → ({x, z} : Finset X) ∈ sideSet T → B₁ ∈ sideSet T → B₂ ∈ sideSet T →
      Disjoint B₁ B₂ → x ∉ B₁ → x ∉ B₂ → z ∉ B₁ → z ∉ B₂ →
      labelSet T = insert x (insert z (B₁ ∪ B₂)) → c₁ ∈ B₁ → c₂ ∈ B₂ →
      edgeDist (utreeEdges T) x z ≤ W → edgeDist (utreeEdges T) c₁ c₂ ≤ W →
      delU z T = some T₀ → CherryGood W T₀ → CherryGood W T

theorem card_labelSet {T : UTree X} (hnd : T.labels.Nodup) :
    (labelSet T).card = T.labels.length := List.toFinset_card_of_nodup hnd

/- With at most three labels, the sides are exactly the nonempty proper subsets. -/
theorem mem_sideSet_of_card_le_three {T : UTree X} (hnd : T.labels.Nodup)
    (h3 : T.labels.length ≤ 3) {S : Finset X} (hSL : S ⊆ labelSet T) (hne : S.Nonempty)
    (hneq : S ≠ labelSet T) : S ∈ sideSet T := by
  have hc := card_labelSet hnd
  by_cases h1 : S.card = 1
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
    exact singleton_mem_sideSet hnd (hSL (Finset.mem_singleton_self y))
  · have hS2 : 2 ≤ S.card := by
      have := hne.card_pos; omega
    have hlt : S.card < (labelSet T).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hSL, hneq⟩)
    have hdiff : (labelSet T \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hSL]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdiff
    have hyL : y ∈ labelSet T := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
    have : S = labelSet T \ {y} := by
      rw [← hy, Finset.sdiff_sdiff_eq_self hSL]
    rw [this]
    exact sdiff_mem_sideSet (singleton_mem_sideSet hnd hyL)

theorem sepQuartet_erase_iff {C : Finset X} {a b c d z : X} (ha : a ≠ z) (hb : b ≠ z)
    (hc : c ≠ z) (hd : d ≠ z) : SepQuartet (C.erase z) a b c d ↔ SepQuartet C a b c d := by
  unfold SepQuartet
  rw [mem_erase_iff_of_ne ha, mem_erase_iff_of_ne hb, mem_erase_iff_of_ne hc,
    mem_erase_iff_of_ne hd]

omit [DecidableEq X] in
theorem sepQuartet_swap_cd' {C : Finset X} {a b c d : X} (h : SepQuartet C a b c d) :
    SepQuartet C a b d c := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2.symm, fun h' => h3 ⟨fun ha => h2.mpr (h'.mp ha), fun hc => h'.mpr (h2.mp hc)⟩⟩

/-- **Short quartets determine the sides.** Let `T` be `W`-good and `T'` an unrooted tree on
the same labels, both with distinct labels. If `T'` displays every quartet `ab|cd` displayed by
`T` with `d_T(a, b) ≤ W` and `d_T(c, d) ≤ W`, then `T'` and `T` have the same sides. Derived
here. -/
theorem sideSet_eq_of_cherryGood {W : ℝ} {T : UTree X} (hG : CherryGood W T) :
    ∀ {T' : UTree X}, T.labels.Nodup → T'.labels.Nodup → labelSet T' = labelSet T →
      (∀ a b c d, a ∈ labelSet T → b ∈ labelSet T → c ∈ labelSet T → d ∈ labelSet T →
        Displays T a b c d → edgeDist (utreeEdges T) a b ≤ W →
        edgeDist (utreeEdges T) c d ≤ W → Displays T' a b c d) →
      sideSet T' = sideSet T := by
  induction hG with
  | small h3 =>
    rename_i T
    intro T' hnd hnd' hL _
    have h3' : T'.labels.length ≤ 3 := by
      rw [← card_labelSet hnd', hL, card_labelSet hnd]; exact h3
    ext S
    constructor
    · intro hS
      obtain ⟨hne, hneq⟩ := nonempty_ne_of_mem_sideSet hnd' hS
      rw [hL] at hneq
      exact mem_sideSet_of_card_le_three hnd h3 (hL ▸ subset_labelSet_of_mem_sideSet hS) hne hneq
    · intro hS
      obtain ⟨hne, hneq⟩ := nonempty_ne_of_mem_sideSet hnd hS
      rw [← hL] at hneq
      exact mem_sideSet_of_card_le_three hnd' h3' (hL ▸ subset_labelSet_of_mem_sideSet hS) hne
        hneq
  | step hxz hxzS hB₁ hB₂ hB₁₂ hx₁ hx₂ hz₁ hz₂ hLeq hc₁ hc₂ hdxz hdc hdel hG₀ ih =>
    rename_i T T₀ x z c₁ c₂ B₁ B₂
    intro T' hnd hnd' hL hyp
    set L := labelSet T with hLdef
    have hxL : x ∈ L := by rw [hLeq]; exact Finset.mem_insert_self _ _
    have hzL : z ∈ L := by rw [hLeq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hB₁L : B₁ ⊆ L := subset_labelSet_of_mem_sideSet hB₁
    have hB₂L : B₂ ⊆ L := subset_labelSet_of_mem_sideSet hB₂
    have hc₁L : c₁ ∈ L := hB₁L hc₁
    have hc₂L : c₂ ∈ L := hB₂L hc₂
    have hc₁x : c₁ ≠ x := fun h => hx₁ (h ▸ hc₁)
    have hc₁z : c₁ ≠ z := fun h => hz₁ (h ▸ hc₁)
    have hc₂x : c₂ ≠ x := fun h => hx₂ (h ▸ hc₂)
    have hc₂z : c₂ ≠ z := fun h => hz₂ (h ▸ hc₂)
    have hc₁₂ : c₁ ≠ c₂ := fun h => Finset.disjoint_left.mp hB₁₂ hc₁ (h ▸ hc₂)
    -- sizes
    have hcard4 : 4 ≤ L.card := by
      have h1 : ({x, z, c₁, c₂} : Finset X) ⊆ L := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      have h2 : ({x, z, c₁, c₂} : Finset X).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair hc₁₂]
        · simp [hc₁z.symm, hc₂z.symm]
        · simp [hxz, hc₁x.symm, hc₂x.symm]
      exact h2 ▸ Finset.card_le_card h1
    have hlen : 3 ≤ T.labels.length := by
      rw [← card_labelSet hnd]; exact (by norm_num : 3 ≤ 4).trans hcard4
    have hlen' : 3 ≤ T'.labels.length := by
      rw [← card_labelSet hnd', hL, card_labelSet hnd]; exact hlen
    have hzT : z ∈ T.labels := mem_labelSet.mp hzL
    have hzT' : z ∈ T'.labels := mem_labelSet.mp (hL ▸ hzL)
    obtain ⟨T₀', hdel', hlab'⟩ := delU_spec hnd' hzT' hlen'
    obtain ⟨T₀'', hdel₀, hlab₀⟩ := delU_spec hnd hzT hlen
    rw [hdel] at hdel₀
    obtain rfl := Option.some.inj hdel₀
    have hnd₀ : T₀.labels.Nodup := hlab₀ ▸ hnd.erase z
    have hnd₀' : T₀'.labels.Nodup := hlab' ▸ hnd'.erase z
    have hL₀ : labelSet T₀ = L.erase z := labelSet_of_labels hnd hlab₀
    have hL₀' : labelSet T₀' = L.erase z := by rw [labelSet_of_labels hnd' hlab', hL]
    have memL₀ : ∀ {w : X}, w ∈ L.erase z ↔ w ≠ z ∧ w ∈ L := by
      intro w; simp [Finset.mem_erase]
    -- the hypothesis passes to the reduced trees
    have hyp₀ : ∀ a b c d, a ∈ labelSet T₀ → b ∈ labelSet T₀ → c ∈ labelSet T₀ →
        d ∈ labelSet T₀ → Displays T₀ a b c d → edgeDist (utreeEdges T₀) a b ≤ W →
        edgeDist (utreeEdges T₀) c d ≤ W → Displays T₀' a b c d := by
      intro a b c d ha hb hc hd hD hab hcd
      rw [hL₀, memL₀] at ha hb hc hd
      obtain ⟨S, hS, hsep⟩ := hD
      obtain ⟨S₀, hS₀, rfl, -, -⟩ := (mem_sideSet_delU hnd hzT hlen hdel S).mp hS
      rw [sepQuartet_erase_iff ha.1 hb.1 hc.1 hd.1] at hsep
      rw [edgeDist_delU hnd hzT hlen hdel (mem_labelSet.mp ha.2) (mem_labelSet.mp hb.2) ha.1
        hb.1] at hab
      rw [edgeDist_delU hnd hzT hlen hdel (mem_labelSet.mp hc.2) (mem_labelSet.mp hd.2) hc.1
        hd.1] at hcd
      obtain ⟨S', hS', hsep'⟩ := hyp a b c d ha.2 hb.2 hc.2 hd.2 ⟨S₀, hS₀, hsep⟩ hab hcd
      refine ⟨S'.erase z, (mem_sideSet_delU hnd' hzT' hlen' hdel' _).mpr
        ⟨S', hS', rfl, ?_, ?_⟩, (sepQuartet_erase_iff ha.1 hb.1 hc.1 hd.1).mpr hsep'⟩
      · by_cases haS : a ∈ S'
        · exact ⟨a, (mem_erase_iff_of_ne ha.1).mpr haS⟩
        · have hcS : c ∈ S' := by
            by_contra hcS; exact hsep'.2.2 ⟨fun h => absurd h haS, fun h => absurd h hcS⟩
          exact ⟨c, (mem_erase_iff_of_ne hc.1).mpr hcS⟩
      · rw [hL₀']
        intro h
        by_cases haS : a ∈ S'
        · have hcS : c ∉ S' := fun hcS => hsep'.2.2 ⟨fun _ => hcS, fun _ => haS⟩
          have : c ∈ S'.erase z := h ▸ memL₀.mpr hc
          exact hcS ((mem_erase_iff_of_ne hc.1).mp this)
        · have : a ∈ S'.erase z := h ▸ memL₀.mpr ha
          exact haS ((mem_erase_iff_of_ne ha.1).mp this)
    have ihr : sideSet T₀' = sideSet T₀ := ih hnd₀ hnd₀' (by rw [hL₀, hL₀']) hyp₀
    -- `T'` displays the cherry quartet
    have hQ : Displays T' x z c₁ c₂ := by
      refine hyp x z c₁ c₂ hxL hzL hc₁L hc₂L ⟨_, hxzS, ?_⟩ hdxz hdc
      refine ⟨by simp, by simp [hc₁x, hc₁z, hc₂x, hc₂z], ?_⟩
      simp [hc₁x, hc₁z]
    obtain ⟨Q, hQS, hQsep⟩ := hQ
    have hcompat' : ∀ {A B : Finset X}, A ∈ sideSet T' → B ∈ sideSet T' → Compatible L A B := by
      intro A B hA hB; rw [← hL]; exact compatible_of_mem_sideSet hnd' hA hB
    have hcompat : ∀ {A B : Finset X}, A ∈ sideSet T → B ∈ sideSet T → Compatible L A B :=
      fun hA hB => compatible_of_mem_sideSet hnd hA hB
    have hB₁₀ : B₁ ∈ sideSet T₀ := by
      refine (mem_sideSet_delU hnd hzT hlen hdel B₁).mpr
        ⟨B₁, hB₁, (Finset.erase_eq_of_notMem hz₁).symm, ⟨c₁, hc₁⟩, ?_⟩
      rw [hL₀]; intro h; exact hx₁ (h ▸ memL₀.mpr ⟨hxz, hxL⟩)
    have hB₂₀ : B₂ ∈ sideSet T₀ := by
      refine (mem_sideSet_delU hnd hzT hlen hdel B₂).mpr
        ⟨B₂, hB₂, (Finset.erase_eq_of_notMem hz₂).symm, ⟨c₂, hc₂⟩, ?_⟩
      rw [hL₀]; intro h; exact hx₂ (h ▸ memL₀.mpr ⟨hxz, hxL⟩)
    -- the key step: a side of `T'` with `x` in it and `z` out of it is a side of `T`
    have wrong : ∀ R ∈ sideSet T', x ∈ R → z ∉ R → R ∈ sideSet T := by
      intro R hR hxR hzR
      have hRL : R ⊆ L := hL ▸ subset_labelSet_of_mem_sideSet hR
      by_cases hRL₀ : R = L.erase z
      · rw [hRL₀, ← Finset.sdiff_singleton_eq_erase]
        exact sdiff_mem_sideSet (singleton_mem_sideSet hnd hzL)
      by_cases hRx : R = {x}
      · rw [hRx]; exact singleton_mem_sideSet hnd hxL
      exfalso
      have hR₀ : R ∈ sideSet T₀ := by
        rw [← ihr]
        refine (mem_sideSet_delU hnd' hzT' hlen' hdel' R).mpr
          ⟨R, hR, (Finset.erase_eq_of_notMem hzR).symm, ⟨x, hxR⟩, ?_⟩
        rwa [hL₀']
      have hRsub : R ⊆ L.erase z := fun w hw =>
        memL₀.mpr ⟨fun h => hzR (h ▸ hw), hRL hw⟩
      have hcomp₀ : ∀ {A B : Finset X}, A ∈ sideSet T₀ → B ∈ sideSet T₀ →
          Compatible (L.erase z) A B := by
        intro A B hA hB; rw [← hL₀]; exact compatible_of_mem_sideSet hnd₀ hA hB
      have hL₀eq : L.erase z = insert x (B₁ ∪ B₂) := by
        rw [hLeq, Finset.erase_insert_of_ne hxz, Finset.erase_insert_eq_erase,
          Finset.erase_eq_of_notMem]
        simp [hz₁, hz₂]
      -- `R` contains `B₁` or `B₂`
      have hBR : B₁ ⊆ R ∨ B₂ ⊆ R := by
        have h1 := hcomp₀ hR₀ hB₁₀
        have h2 := hcomp₀ hR₀ hB₂₀
        rcases h1 with h1 | h1 | h1 | h1
        · rcases h2 with h2 | h2 | h2 | h2
          · exfalso; apply hRx
            refine Finset.Subset.antisymm (fun w hw => ?_) (by simpa using hxR)
            have hw' := hRsub hw
            rw [hL₀eq, Finset.mem_insert, Finset.mem_union] at hw'
            rcases hw' with rfl | hw' | hw'
            · simp
            · exact absurd hw' (Finset.disjoint_left.mp h1 hw)
            · exact absurd hw' (Finset.disjoint_left.mp h2 hw)
          · exact absurd (h2 hxR) hx₂
          · exact Or.inr h2
          · left; intro w hw
            have hw' : w ∈ L.erase z := by rw [hL₀eq]; simp [hw]
            rcases Finset.mem_union.mp (h2 hw') with h | h
            · exact h
            · exact absurd h (Finset.disjoint_left.mp hB₁₂ hw)
        · exact absurd (h1 hxR) hx₁
        · exact Or.inl h1
        · right; intro w hw
          have hw' : w ∈ L.erase z := by rw [hL₀eq]; simp [hw]
          rcases Finset.mem_union.mp (h1 hw') with h | h
          · exact h
          · exact absurd h (Finset.disjoint_right.mp hB₁₂ hw)
      rcases hBR with hBR | hBR
      · -- use the side of `T'` that restricts to `B₂`
        rw [← ihr] at hB₂₀
        obtain ⟨S₂, hS₂, hS₂e, -, -⟩ := (mem_sideSet_delU hnd' hzT' hlen' hdel' B₂).mp hB₂₀
        have hS₂cases : S₂ = B₂ ∨ S₂ = insert z B₂ := by
          by_cases hzS : z ∈ S₂
          · right; rw [hS₂e, Finset.insert_erase hzS]
          · left; rw [hS₂e, Finset.erase_eq_of_notMem hzS]
        rcases hS₂cases with rfl | rfl
        · -- `R` is disjoint from `B₂`, hence separates `x c₁ | z c₂`
          have hcRB := hcompat' hR hS₂
          rcases hcRB with h | h | h | h
          · refine not_sepQuartet_of_compatible hxL hzL hc₁L hc₂L (hcompat' hQS hR) hQsep ?_
            refine ⟨⟨fun _ => hBR hc₁, fun _ => hxR⟩, ⟨fun hz => absurd hz hzR,
              fun hc => absurd hc₂ (Finset.disjoint_left.mp h hc)⟩, fun h' => hzR (h'.mp hxR)⟩
          · exact hx₂ (h hxR)
          · exact hRL₀ (Finset.Subset.antisymm hRsub (by
              rw [hL₀eq]; intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw
              · exact hxR
              · rcases Finset.mem_union.mp hw with hw | hw
                · exact hBR hw
                · exact h hw))
          · exact absurd (h hzL) (by simp [hzR, hz₂])
        · refine not_sepQuartet_of_compatible hxL hzL hc₁L hc₂L (hcompat' hQS hS₂) hQsep ?_
          refine ⟨⟨fun hx => absurd hx (by simp [hxz, hx₂]),
              fun hc => absurd hc (by simp [hc₁z, Finset.disjoint_left.mp hB₁₂ hc₁])⟩,
            ⟨fun _ => by simp [hc₂], fun _ => by simp⟩, fun h' => ?_⟩
          have : x ∈ insert z B₂ := h'.mpr (by simp)
          simp [hxz, hx₂] at this
      · -- use the side of `T'` that restricts to `B₁`
        rw [← ihr] at hB₁₀
        obtain ⟨S₁, hS₁, hS₁e, -, -⟩ := (mem_sideSet_delU hnd' hzT' hlen' hdel' B₁).mp hB₁₀
        have hS₁cases : S₁ = B₁ ∨ S₁ = insert z B₁ := by
          by_cases hzS : z ∈ S₁
          · right; rw [hS₁e, Finset.insert_erase hzS]
          · left; rw [hS₁e, Finset.erase_eq_of_notMem hzS]
        have hQsep' := sepQuartet_swap_cd' hQsep
        rcases hS₁cases with rfl | rfl
        · have hcRB := hcompat' hR hS₁
          rcases hcRB with h | h | h | h
          · refine not_sepQuartet_of_compatible hxL hzL hc₂L hc₁L (hcompat' hQS hR) hQsep' ?_
            refine ⟨⟨fun _ => hBR hc₂, fun _ => hxR⟩, ⟨fun hz => absurd hz hzR,
              fun hc => absurd hc (Finset.disjoint_right.mp h hc₁)⟩,
              fun h' => hzR (h'.mp hxR)⟩
          · exact hx₁ (h hxR)
          · exact hRL₀ (Finset.Subset.antisymm hRsub (by
              rw [hL₀eq]; intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw
              · exact hxR
              · rcases Finset.mem_union.mp hw with hw | hw
                · exact h hw
                · exact hBR hw))
          · exact absurd (h hzL) (by simp [hzR, hz₁])
        · refine not_sepQuartet_of_compatible hxL hzL hc₂L hc₁L (hcompat' hQS hS₁) hQsep' ?_
          refine ⟨⟨fun hx => absurd hx (by simp [hxz, hx₁]),
              fun hc => absurd hc (by simp [hc₂z, Finset.disjoint_right.mp hB₁₂ hc₂])⟩,
            ⟨fun _ => by simp [hc₁], fun _ => by simp⟩, fun h' => ?_⟩
          have : x ∈ insert z B₁ := h'.mpr (by simp)
          simp [hxz, hx₁] at this
    -- every side of `T'` is a side of `T`
    have hsub : sideSet T' ⊆ sideSet T := by
      intro S' hS'
      have hS'L : S' ⊆ L := hL ▸ subset_labelSet_of_mem_sideSet hS'
      obtain ⟨hne', hneq'⟩ := nonempty_ne_of_mem_sideSet hnd' hS'
      rw [hL] at hneq'
      by_cases hsep : (x ∈ S' ↔ z ∈ S')
      · -- `x` and `z` on the same side
        have hne₀ : (S'.erase z).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
          rcases h with h | h
          · exact (Finset.not_nonempty_iff_eq_empty.mpr h) hne'
          · have : x ∈ S' := hsep.mpr (h ▸ Finset.mem_singleton_self z)
            rw [h] at this; exact hxz (Finset.mem_singleton.mp this)
        have hneq₀ : S'.erase z ≠ L.erase z := by
          intro h
          have hx' : x ∈ S' := (mem_erase_iff_of_ne hxz).mp (h ▸ memL₀.mpr ⟨hxz, hxL⟩)
          apply hneq'
          refine Finset.Subset.antisymm hS'L (fun w hw => ?_)
          by_cases hwz : w = z
          · rw [hwz]; exact hsep.mp hx'
          · exact (mem_erase_iff_of_ne hwz).mp (h ▸ memL₀.mpr ⟨hwz, hw⟩)
        have hmem : S'.erase z ∈ sideSet T₀ := by
          rw [← ihr]
          exact (mem_sideSet_delU hnd' hzT' hlen' hdel' _).mpr
            ⟨S', hS', rfl, hne₀, by rwa [hL₀']⟩
        obtain ⟨S₀, hS₀, hSS, -, -⟩ := (mem_sideSet_delU hnd hzT hlen hdel _).mp hmem
        have hxS : x ∈ S' ↔ x ∈ S₀ := by
          rw [← mem_erase_iff_of_ne hxz, hSS, mem_erase_iff_of_ne hxz]
        by_cases hsep₀ : (x ∈ S₀ ↔ z ∈ S₀)
        · have : S' = S₀ := by
            ext w
            by_cases hwz : w = z
            · rw [hwz]; exact hsep.symm.trans (hxS.trans hsep₀)
            · rw [← mem_erase_iff_of_ne hwz, hSS, mem_erase_iff_of_ne hwz]
          rw [this]; exact hS₀
        · -- `S₀` separates `x` from `z`: it is `{x}`, `{z}` or a complement of one of them
          have hc := hcompat hS₀ hxzS
          have hS₀L : S₀ ⊆ L := subset_labelSet_of_mem_sideSet hS₀
          by_cases hx₀ : x ∈ S₀
          · have hz₀ : z ∉ S₀ := fun h => hsep₀ ⟨fun _ => h, fun _ => hx₀⟩
            have hx' : x ∈ S' := hxS.mpr hx₀
            have hz' : z ∈ S' := hsep.mp hx'
            rcases hc with h | h | h | h
            · exact absurd (Finset.mem_insert_self x {z}) (Finset.disjoint_left.mp h hx₀)
            · -- `S₀ = {x}`, so `S' = {x, z}`
              have : S' = {x, z} := by
                ext w
                by_cases hwz : w = z
                · simp [hwz, hz']
                · rw [← mem_erase_iff_of_ne hwz, hSS, mem_erase_iff_of_ne hwz]
                  constructor
                  · intro hw; have := h hw; simp at this ⊢; tauto
                  · intro hw
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl
                    · exact hx₀
                    · exact absurd rfl hwz
              rw [this]; exact hxzS
            · exact absurd (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))) hz₀
            · -- `S₀ = L \ {z}`, so `S' \ {z} = L \ {z}`
              exfalso; apply hneq₀
              rw [hSS]
              ext w
              simp only [Finset.mem_erase]
              constructor
              · rintro ⟨hwz, hw⟩; exact ⟨hwz, hS₀L hw⟩
              · rintro ⟨hwz, hw⟩
                refine ⟨hwz, ?_⟩
                rcases Finset.mem_union.mp (h hw) with h' | h'
                · exact h'
                · simp only [Finset.mem_insert, Finset.mem_singleton] at h'
                  rcases h' with rfl | rfl
                  · exact hx₀
                  · exact absurd rfl hwz
          · have hz₀ : z ∈ S₀ := by
              by_contra h; exact hsep₀ ⟨fun h' => absurd h' hx₀, fun h' => absurd h' h⟩
            have hx' : x ∉ S' := fun h => hx₀ (hxS.mp h)
            have hz' : z ∉ S' := fun h => hx' (hsep.mpr h)
            rcases hc with h | h | h | h
            · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
                (Finset.disjoint_left.mp h hz₀)
            · -- `S₀ = {z}`: then `S' \ {z}` is empty
              exfalso
              obtain ⟨w, hw⟩ := hne₀
              rw [hSS, Finset.mem_erase] at hw
              have := h hw.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl
              · exact hx₀ hw.2
              · exact hw.1 rfl
            · exact absurd (h (Finset.mem_insert_self x {z})) hx₀
            · -- `S₀ = L \ {x}`, so `S' = L \ {x, z}`
              have : S' = L \ {x, z} := by
                ext w
                by_cases hwz : w = z
                · simp [hwz, hz']
                · rw [← mem_erase_iff_of_ne hwz, hSS, mem_erase_iff_of_ne hwz]
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hwz,
                    or_false]
                  constructor
                  · intro hw; exact ⟨hS₀L hw, fun h' => hx₀ (h' ▸ hw)⟩
                  · rintro ⟨hw, hwx⟩
                    rcases Finset.mem_union.mp (h hw) with h' | h'
                    · exact h'
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at h'
                      rcases h' with rfl | rfl
                      · exact absurd rfl hwx
                      · exact absurd rfl hwz
              rw [this]; exact sdiff_mem_sideSet hxzS
      · -- `x` and `z` on different sides
        by_cases hxS' : x ∈ S'
        · exact wrong S' hS' hxS' (fun h => hsep ⟨fun _ => h, fun _ => hxS'⟩)
        · have hzS' : z ∈ S' := by
            by_contra h; exact hsep ⟨fun h' => absurd h' hxS', fun h' => absurd h' h⟩
          have hc' : L \ S' ∈ sideSet T' := by rw [← hL]; exact sdiff_mem_sideSet hS'
          have := wrong (L \ S') hc' (Finset.mem_sdiff.mpr ⟨hxL, hxS'⟩)
            (fun h => (Finset.mem_sdiff.mp h).2 hzS')
          have h2 := sdiff_mem_sideSet this
          rwa [Finset.sdiff_sdiff_eq_self hS'L] at h2
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_sideSet hnd, card_sideSet hnd', ← card_labelSet hnd, ← card_labelSet hnd', hL]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
