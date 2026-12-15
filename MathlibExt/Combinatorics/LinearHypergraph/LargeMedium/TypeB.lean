/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.TypeA

/-!
# Assembling a Type B colouring (Theorem 6.1, case 2.2)

In the case of the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618,
that ends with a Type B colouring, the edges are split into a part `P` coloured by Lemma 5.1
(every colour on at most two edges), a part `Q` of large edges with an ordering in which every
edge has at most $(1 - 2\sigma) n$ earlier neighbours in `Q` or neighbours in `P`, and a part
`R` containing the medium edges with an ordering in which every edge has at most
$\gamma_2 n/2$ earlier neighbours in `R` or neighbours in $P \cup Q$. Colouring `Q` and `R`
greedily from lists (Proposition 6.9) gives a Type B colouring (`typeB_of_split`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

/-- A set of at most two edges, each with at most $M$ vertices, covers at most $2M$ vertices. -/
private theorem card_covered_le_of_card_le_two {X : Finset (Finset V)} (h : #X ≤ 2) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ e ∈ X, (#e : ℝ) ≤ M) : (#(covered id X) : ℝ) ≤ 2 * M := by
  have h1 : (#(covered id X) : ℝ) ≤ ∑ e ∈ X, (#e : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 := sum_le_card_nsmul X (fun e => (#e : ℝ)) M hM
  rw [nsmul_eq_mul] at h2
  have h3 : (#X : ℝ) ≤ 2 := by exact_mod_cast h
  nlinarith

-- Type B colouring from a split of the edges: let $H$ be split into `P`, `Q`, `R` with
-- the huge edges in `P`, the medium edges in `R`, `Q` large, every edge of $H$ smaller than
-- $\delta n/2$ and the FPP-extremal edges of volume at least $1 - \delta$. If `P` has a proper
-- colouring with values in `Fin n` and at most two edges of each colour, `Q` has an ordering in
-- which every edge has, together, at most $(1 - 2\sigma) n$ earlier neighbours in `Q` and
-- neighbours in `P`, and `R` has an ordering in which every edge has, together, at most
-- $\gamma_2 n/2$ earlier neighbours in `R` and neighbours in $P \cup Q$, then under the numerical
-- conditions below $H$ has a Type B colouring.
theorem typeB_of_split [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ : ℕ}
    {β γ₁ δ γ₂ σ : ℝ} (hβ : 0 < β) (hγ₁ : 0 < γ₁) (hσ : 0 < σ) (hr₁ : 1 ≤ r₁)
    (hr₀ : 1 ≤ r₀) (hβγ : β ≤ γ₁ / 2)
    (hvol : 1 - δ ≤ vol (extremalEdges H δ))
    {P Q R : Finset (Finset V)} (hPQR : P ∪ (Q ∪ R) = H) (hPQ : Disjoint P Q)
    (hPR : Disjoint P R) (hQR : Disjoint Q R) (hhuge : hugeEdges H β ⊆ P)
    (hmed : mediumEdges H r₁ r₀ ⊆ R) (hQsize : ∀ e ∈ Q, r₀ + 1 ≤ #e)
    (hRsize : ∀ e ∈ R, r₁ + 1 ≤ #e) (hsmall : ∀ e ∈ H, (#e : ℝ) < δ * Fintype.card V / 2)
    (φ₁ : Finset V → Fin (Fintype.card V)) (hφ₁p : IsProperEdgeColoring P φ₁)
    (hφ₁c : ∀ i, #(colorClass P φ₁ i) ≤ 2)
    {rkQ rkR : Finset V → ℕ} (hrkQ : Set.InjOn rkQ Q) (hrkR : Set.InjOn rkR R)
    (hdegQ : ∀ e ∈ Q, (predDeg Q rkQ e : ℝ) + #(P.filter fun f => (f ∩ e).Nonempty) ≤
      (1 - 2 * σ) * Fintype.card V)
    (hdegR : ∀ e ∈ R, (predDeg R rkR e : ℝ) + #((P ∪ Q).filter fun f => (f ∩ e).Nonempty) ≤
      γ₂ / 2 * Fintype.card V)
    (hroomQ : (#(hugeEdges H β) : ℝ) + #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) < 2 * σ * Fintype.card V)
    (hroomR : (#(H.filter fun e => γ₁ / 2 * Fintype.card V / 2 < #e) : ℝ) +
      Fintype.card V / (γ₁ / 2 / 2 * (r₁ : ℝ)) + 1 < γ₂ / 2 * Fintype.card V)
    (hCmed : γ₂ * Fintype.card V + #(hugeEdges H β) ≤ Fintype.card V) (hγ₂ : 0 ≤ γ₂) :
    ∃ c, IsTypeBColoring H r₁ r₀ β γ₁ δ γ₂ c := by
  classical
  have hn0 : (0 : ℝ) < Fintype.card V := by
    have h1 : (0 : ℝ) ≤ #(hugeEdges H β) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) := by
      rcases le_or_gt (Fintype.card V) 0 with h | h
      · have : (Fintype.card V : ℝ) = 0 := le_antisymm (by exact_mod_cast h) (Nat.cast_nonneg _)
        rw [this, zero_div]
      · positivity
    by_contra h
    simp only [not_lt] at h
    nlinarith
  have hnN : 0 < Fintype.card V := by exact_mod_cast hn0
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, hnN⟩⟩
  have hPH : P ⊆ H := hPQR ▸ subset_union_left
  have hQH : Q ⊆ H := hPQR ▸ (subset_union_left.trans subset_union_right)
  have hRH : R ⊆ H := hPQR ▸ (subset_union_right.trans subset_union_right)
  set Chuge := (hugeEdges H β).image φ₁ with hChuge
  have hChc : #Chuge ≤ #(hugeEdges H β) := card_image_le
  -- the medium colours
  have hCsize : ⌊γ₂ * Fintype.card V⌋₊ ≤ #((univ : Finset (Fin (Fintype.card V))) \ Chuge) := by
    rw [card_univ_sdiff, Fintype.card_fin]
    have : (⌊γ₂ * Fintype.card V⌋₊ : ℝ) + #Chuge ≤ Fintype.card V := by
      have h1 := Nat.floor_le (mul_nonneg hγ₂ hn0.le)
      have h2 : (#Chuge : ℝ) ≤ #(hugeEdges H β) := by exact_mod_cast hChc
      linarith
    have : ⌊γ₂ * Fintype.card V⌋₊ + #Chuge ≤ Fintype.card V := by exact_mod_cast this
    omega
  obtain ⟨Cmed, hCmedsub, hCmedcard⟩ := exists_subset_card_eq hCsize
  -- colouring `Q`
  set listsQ : Finset V → Finset (Fin (Fintype.card V)) := fun e =>
    ((univ : Finset (Fin (Fintype.card V))) \ Chuge) \
      (P.filter fun f => (f ∩ e).Nonempty).image φ₁ with hlQ
  obtain ⟨φ₂, hφ₂p, hφ₂L, hφ₂b⟩ := exists_isBoundedColoring_of_lists (hH.mono hQH) hrkQ
    (r := r₀ + 1) (by omega) hQsize (by positivity : 0 < β / 5) listsQ fun e he => by
      have h1 : (Fintype.card V : ℝ) - #(hugeEdges H β) - #(P.filter fun f => (f ∩ e).Nonempty) ≤
          #(listsQ e) := by
        have h2 : #((univ : Finset (Fin (Fintype.card V))) \ Chuge) -
            #((P.filter fun f => (f ∩ e).Nonempty).image φ₁) ≤ #(listsQ e) := le_card_sdiff _ _
        have h3 : #(univ : Finset (Fin (Fintype.card V))) - #Chuge ≤
            #((univ : Finset (Fin (Fintype.card V))) \ Chuge) :=
          le_card_sdiff _ _
        have h5 : #((P.filter fun f => (f ∩ e).Nonempty).image φ₁) ≤
            #(P.filter fun f => (f ∩ e).Nonempty) := card_image_le
        rw [card_univ, Fintype.card_fin] at h3
        have : Fintype.card V ≤
            #(listsQ e) + #(hugeEdges H β) + #(P.filter fun f => (f ∩ e).Nonempty) := by
          omega
        have : (Fintype.card V : ℝ) ≤ #(listsQ e) + #(hugeEdges H β) +
            #(P.filter fun f => (f ∩ e).Nonempty) := by exact_mod_cast this
        linarith
      have hbig : (#(Q.filter fun e => β / 5 * Fintype.card V / 2 < #e) : ℝ) ≤
          #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hQH)
      have hdg := hdegQ e he
      have hr : ((r₀ + 1 - 1 : ℕ) : ℝ) = r₀ := by simp
      rw [hr]
      linarith
  set φ₁₂ := glue P φ₁ φ₂ with hφ₁₂
  -- colouring `R`
  set listsR : Finset V → Finset (Fin (Fintype.card V)) := fun e =>
    Cmed \ ((P ∪ Q).filter fun f => (f ∩ e).Nonempty).image φ₁₂ with hlR
  obtain ⟨φ₃, hφ₃p, hφ₃L, hφ₃b⟩ := exists_isBoundedColoring_of_lists (hH.mono hRH) hrkR
    (r := r₁ + 1) (by omega) hRsize (by positivity : 0 < γ₁ / 2) listsR fun e he => by
      have h1 : (⌊γ₂ * Fintype.card V⌋₊ : ℝ) - #((P ∪ Q).filter fun f => (f ∩ e).Nonempty) ≤
          #(listsR e) := by
        have h2 : #Cmed - #(((P ∪ Q).filter fun f => (f ∩ e).Nonempty).image φ₁₂) ≤
            #(listsR e) := le_card_sdiff _ _
        have h5 : #(((P ∪ Q).filter fun f => (f ∩ e).Nonempty).image φ₁₂) ≤
            #((P ∪ Q).filter fun f => (f ∩ e).Nonempty) := card_image_le
        rw [hCmedcard] at h2
        have : ⌊γ₂ * Fintype.card V⌋₊ ≤
            #(listsR e) + #((P ∪ Q).filter fun f => (f ∩ e).Nonempty) := by
          omega
        have : (⌊γ₂ * Fintype.card V⌋₊ : ℝ) ≤
            #(listsR e) + #((P ∪ Q).filter fun f => (f ∩ e).Nonempty) := by
          exact_mod_cast this
        linarith
      have hfl : γ₂ * Fintype.card V - 1 ≤ (⌊γ₂ * Fintype.card V⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (γ₂ * Fintype.card V)
        linarith
      have hbig : (#(R.filter fun e => γ₁ / 2 * Fintype.card V / 2 < #e) : ℝ) ≤
          #(H.filter fun e => γ₁ / 2 * Fintype.card V / 2 < #e) := by
        exact_mod_cast card_le_card (filter_subset_filter _ hRH)
      have hdg := hdegR e he
      have hr : ((r₁ + 1 - 1 : ℕ) : ℝ) = r₁ := by simp
      rw [hr]
      linarith
  set c := glue P φ₁ (glue Q φ₂ φ₃) with hc
  have hcP : ∀ e ∈ P, c e = φ₁ e := fun e he => glue_of_mem he
  have hcQ : ∀ e ∈ Q, c e = φ₂ e := fun e he => by
    rw [hc, glue_of_notMem (disjoint_right.1 hPQ he), glue_of_mem he]
  have hcR : ∀ e ∈ R, c e = φ₃ e := fun e he => by
    rw [hc, glue_of_notMem (disjoint_right.1 hPR he), glue_of_notMem (disjoint_right.1 hQR he)]
  have h12 : ∀ f ∈ P ∪ Q, φ₁₂ f = c f := fun f hf => by
    rcases mem_union.1 hf with hfP | hfQ
    · rw [hcP f hfP, hφ₁₂, glue_of_mem hfP]
    · rw [hcQ f hfQ, hφ₁₂, glue_of_notMem (disjoint_right.1 hPQ hfQ)]
  have hQL : ∀ e ∈ Q, φ₂ e ∉ Chuge ∧
      φ₂ e ∉ (P.filter fun f => (f ∩ e).Nonempty).image φ₁ := fun e he => by
    have := hφ₂L e he
    rw [hlQ, mem_sdiff, mem_sdiff] at this
    exact ⟨this.1.2, this.2⟩
  have hRL : ∀ e ∈ R, φ₃ e ∈ Cmed ∧
      φ₃ e ∉ ((P ∪ Q).filter fun f => (f ∩ e).Nonempty).image φ₁₂ := fun e he => by
    have := hφ₃L e he
    rw [hlR, mem_sdiff] at this
    exact this
  have hCdisj : ∀ i ∈ Cmed, i ∉ Chuge := fun i hi => (mem_sdiff.1 (hCmedsub hi)).2
  -- properness
  have hinner : IsProperEdgeColoring (Q ∪ R) (glue Q φ₂ φ₃) :=
    IsProperEdgeColoring.glue hφ₂p hφ₃p fun a ha b hb hint h => by
      refine (hRL b hb).2 (mem_image.2 ⟨a, mem_filter.2 ⟨mem_union_right _ ha, hint⟩, ?_⟩)
      rw [h12 a (mem_union_right _ ha), hcQ a ha, h]
  have hcp : IsProperEdgeColoring H c := by
    rw [← hPQR]
    refine IsProperEdgeColoring.glue hφ₁p hinner fun a ha b hb hint h => ?_
    rcases mem_union.1 hb with hbQ | hbR
    · rw [glue_of_mem hbQ] at h
      exact (hQL b hbQ).2 (mem_image.2 ⟨a, mem_filter.2 ⟨ha, hint⟩, h⟩)
    · rw [glue_of_notMem (disjoint_right.1 hQR hbR)] at h
      refine (hRL b hbR).2 (mem_image.2 ⟨a, mem_filter.2 ⟨mem_union_left _ ha, hint⟩, ?_⟩)
      rw [h12 a (mem_union_left _ ha), hcP a ha, h]
  have hmemH : ∀ e ∈ H, e ∈ P ∨ e ∈ Q ∨ e ∈ R := fun e he => by
    rw [← hPQR] at he
    rcases mem_union.1 he with h | h
    · exact Or.inl h
    · exact Or.inr (mem_union.1 h)
  have hnothuge : ∀ e ∈ H, e ∉ hugeEdges H β → (#e : ℝ) ≤ β * Fintype.card V / 4 :=
      fun e he hnh => by
    by_contra hlt
    exact hnh (mem_filter.2 ⟨he, (not_le.1 hlt).le⟩)
  -- class decomposition
  have hsub3 : ∀ i, colorClass H c i ⊆
      colorClass P φ₁ i ∪ (colorClass Q φ₂ i ∪ colorClass R φ₃ i) := fun i e he => by
    rw [mem_colorClass] at he
    rcases hmemH e he.1 with h | h | h
    · exact mem_union_left _ (mem_colorClass.2 ⟨h, (hcP e h) ▸ he.2⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_colorClass.2 ⟨h, (hcQ e h) ▸ he.2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_colorClass.2 ⟨h, (hcR e h) ▸ he.2⟩))
  have hcov3 : ∀ i, (#(covered id (colorClass H c i)) : ℝ) ≤
      #(covered id (colorClass P φ₁ i)) + #(covered id (colorClass Q φ₂ i)) +
        #(covered id (colorClass R φ₃ i)) := fun i => by
    have h1 := card_le_card (biUnion_subset_biUnion_of_subset_left id (hsub3 i))
    have h2 := card_covered_union_le (colorClass P φ₁ i) (colorClass Q φ₂ i ∪ colorClass R φ₃ i)
    have h3 := card_covered_union_le (colorClass Q φ₂ i) (colorClass R φ₃ i)
    have : #(covered id (colorClass H c i)) ≤ #(covered id (colorClass P φ₁ i)) +
        #(covered id (colorClass Q φ₂ i)) + #(covered id (colorClass R φ₃ i)) := by
      unfold covered at *
      omega
    exact_mod_cast this
  -- bounds on the parts of a class all of whose edges are not huge
  have hPpart : ∀ i, (∀ e ∈ colorClass P φ₁ i, e ∉ hugeEdges H β) →
      (#(covered id (colorClass P φ₁ i)) : ℝ) ≤ β * Fintype.card V / 2 := fun i hi => by
    have := card_covered_le_of_card_le_two (hφ₁c i) (by positivity) fun e he =>
      hnothuge e (hPH (mem_colorClass.1 he).1) (hi e he)
    linarith
  have hQpart : ∀ i, (#(covered id (colorClass Q φ₂ i)) : ℝ) ≤ β * Fintype.card V / 4 := fun i => by
    rcases hφ₂b i with h | h
    · exact card_covered_le_of_card_le_one h (by positivity) fun e he =>
        hnothuge e (hQH (mem_colorClass.1 he).1)
          fun hh => disjoint_left.1 hPQ (hhuge hh) (mem_colorClass.1 he).1
    · linarith
  have hRpart : ∀ i, (#(covered id (colorClass R φ₃ i)) : ℝ) ≤ γ₁ * Fintype.card V / 2 :=
      fun i => by
    rcases hφ₃b i with h | h
    · have := card_covered_le_of_card_le_one h (by positivity) fun e he =>
        hnothuge e (hRH (mem_colorClass.1 he).1)
          fun hh => disjoint_left.1 hPR (hhuge hh) (mem_colorClass.1 he).1
      nlinarith
    · linarith
  refine ⟨c, hvol, hcp, fun e he => ?_, Cmed, ?_, fun e he => ?_, fun i hi => ?_,
    fun i hi hnh => ?_⟩
  · -- (i)
    have heP := hhuge he
    have hce : c e ∈ Chuge := (hcP e heP) ▸ mem_image_of_mem φ₁ he
    have hsub : colorClass H c (c e) ⊆ colorClass P φ₁ (c e) := fun f hf => by
      rw [mem_colorClass] at hf
      rcases hmemH f hf.1 with h | h | h
      · exact mem_colorClass.2 ⟨h, (hcP f h) ▸ hf.2⟩
      · exact absurd (hcQ f h ▸ hf.2 ▸ hce) (hQL f h).1
      · exact absurd (hcR f h ▸ hf.2 ▸ hce) (hCdisj _ (hRL f h).1)
    have h1 : (#(covered id (colorClass H c (c e))) : ℝ) ≤
        #(covered id (colorClass P φ₁ (c e))) := by
      exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)
    have h2 := card_covered_le_of_card_le_two (hφ₁c (c e))
      (le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg _) (hsmall e (mem_filter.1 he).1))) fun f hf =>
      (hsmall f (hPH (mem_colorClass.1 hf).1)).le
    linarith
  · rw [hCmedcard]
    exact Nat.floor_le (mul_nonneg hγ₂ hn0.le)
  · rw [hcR e (hmed he)]
    exact (hRL e (hmed he)).1
  · -- colours in `Cmed`
    have hP := hPpart i fun e he hh => hCdisj i hi
      ((mem_colorClass.1 he).2 ▸ mem_image_of_mem φ₁ hh)
    have := hcov3 i
    have := hQpart i
    have := hRpart i
    nlinarith
  · -- other colours
    have hR0 : colorClass R φ₃ i = ∅ := filter_eq_empty_iff.2 fun e he h =>
      hi (h ▸ (hRL e he).1)
    have hP := hPpart i fun e he hh => hnh e hh (by
      rw [hcP e (mem_colorClass.1 he).1]
      exact (mem_colorClass.1 he).2)
    have hcv := hcov3 i
    have := hQpart i
    have h0 : (#(covered id (colorClass R φ₃ i)) : ℝ) = 0 := by
      rw [hR0]
      simp [covered]
    linarith

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
