/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Bounded
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools

/-!
# Greedy bounded colouring from lists (Proposition 6.9)

Proposition 6.9 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698): if every
edge $e$ of a linear hypergraph with all edges of size at least $r$ has a list of at least
$d^{\preceq}(e) + \alpha_1 n$ colours, there is an $\alpha_2$-bounded proper colouring from the
lists.

## Proof

The few edges of size more than $\alpha_2 n/2$ (at most $4/\alpha_2$ by (2.2)) get distinct
colours first. The other edges are coloured in the order $\preceq$, avoiding the colours of
already coloured neighbours and the colours whose classes already cover more than
$\alpha_2 n/2$ vertices; by Proposition 6.8 (i) there are at most $2n/(\alpha_2 (r - 1))$ of the
latter.

## Main results

* `exists_isBoundedColoring_of_lists`: the deterministic core, with an explicit room condition.
* `prop_6_9_of_nonempty`, `prop_6_9`: Proposition 6.9 in the form of `Prop69Statement`, which
  assumes a nonempty colour type: for an empty colour type and the empty hypergraph there is no
  map into the colour type.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Filter Topology

variable {V : Type*} [DecidableEq V]

/-- The invariant of the greedy colouring: proper, from the lists, and $\alpha$-bounded. -/
private def GoodOn [Fintype V] {κ : Type*} [DecidableEq κ] (L : Finset V → Finset κ) (α : ℝ)
    (X : Finset (Finset V)) (c : Finset V → κ) : Prop :=
  IsProperEdgeColoring X c ∧ (∀ e ∈ X, c e ∈ L e) ∧ IsBoundedColoring X c α

private lemma colorClass_insert_update {κ : Type*} [DecidableEq κ] {X : Finset (Finset V)}
    {a : Finset V} (ha : a ∉ X) (c : Finset V → κ) (y i : κ) :
    colorClass (insert a X) (Function.update c a y) i =
      if y = i then insert a (colorClass X c i) else colorClass X c i := by
  have : X.filter (fun e => Function.update c a y e = i) = X.filter fun e => c e = i :=
    filter_congr fun e he => by rw [Function.update_of_ne (fun h : e = a => ha (h ▸ he))]
  simp only [colorClass, filter_insert, Function.update_self, this]

omit [DecidableEq V] in
/-- Phase one: distinct colours from the lists on a small set of edges. -/
private lemma exists_injOn_of_lists {κ : Type*} [Nonempty κ]
    (L : Finset V → Finset κ) (B : Finset (Finset V)) (hroom : ∀ e ∈ B, #B < #(L e)) :
    ∀ B' ⊆ B, ∃ c : Finset V → κ, Set.InjOn c B' ∧ ∀ e ∈ B', c e ∈ L e := by
  classical
  intro B'
  induction B' using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => Classical.arbitrary κ, by simp, by simp⟩
  | insert a s ha ih =>
    intro hsub
    obtain ⟨c, hinj, hL⟩ := ih ((subset_insert a s).trans hsub)
    have haB := hsub (mem_insert_self a s)
    have hlt : #(s.image c) < #(L a) :=
      (card_image_le.trans (card_le_card ((subset_insert a s).trans hsub))).trans_lt
        (hroom a haB)
    obtain ⟨y, hyL, hyc⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hupd : ∀ e ∈ s, Function.update c a y e = c e := fun e he =>
      Function.update_of_ne (fun h : e = a => ha (h ▸ he)) _ _
    refine ⟨Function.update c a y, fun x hx z hz hxz => ?_, fun e he => ?_⟩
    · rw [coe_insert, Set.mem_insert_iff] at hx hz
      rcases hx with rfl | hx <;> rcases hz with rfl | hz
      · rfl
      · rw [Function.update_self, hupd z hz] at hxz
        exact absurd (mem_image.2 ⟨z, hz, hxz.symm⟩) hyc
      · rw [Function.update_self, hupd x hx] at hxz
        exact absurd (mem_image.2 ⟨x, hx, hxz⟩) hyc
      · rw [hupd x hx, hupd z hz] at hxz
        exact hinj hx hz hxz
    · rcases mem_insert.1 he with rfl | he
      · rw [Function.update_self]
        exact hyL
      · rw [hupd e he]
        exact hL e he

/-- Phase two: extending a good colouring of `B` along the order `rk` to edges of size at most
$\alpha n/2$. -/
private lemma extend_goodOn [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H)
    {rk : Finset V → ℕ} (hinj : Set.InjOn rk H) {r : ℕ} (hr : 2 ≤ r)
    (hsize : ∀ e ∈ H, r ≤ #e) {α : ℝ} (hα : 0 < α) {κ : Type*} [DecidableEq κ]
    (L : Finset V → Finset κ) (B : Finset (Finset V)) (hBH : B ⊆ H) (c₀ : Finset V → κ)
    (hc₀ : GoodOn L α B c₀) :
    ∀ D : Finset (Finset V), D ⊆ H → Disjoint B D →
      (∀ e ∈ D, (#e : ℝ) ≤ α * Fintype.card V / 2) →
      (∀ e ∈ D, (predDeg H rk e : ℝ) + #B +
        Fintype.card V / (α / 2 * ((r - 1 : ℕ) : ℝ)) < #(L e)) →
      ∃ c, GoodOn L α (B ∪ D) c := by
  intro D
  induction D using Finset.induction_on_max_value rk with
  | empty => exact fun _ _ _ _ => ⟨c₀, by rwa [union_empty]⟩
  | insert a s ha hmax ih =>
    intro hsub hdisj hsmall hroom
    obtain ⟨c, hcP, hcL, hcB⟩ := ih ((subset_insert a s).trans hsub)
      (disjoint_of_subset_right (subset_insert a s) hdisj)
      (fun e he => hsmall e (mem_insert_of_mem he)) (fun e he => hroom e (mem_insert_of_mem he))
    have haH := hsub (mem_insert_self a s)
    have haB : a ∉ B := fun h => disjoint_left.1 hdisj h (mem_insert_self a s)
    have haD : a ∉ B ∪ s := fun h => (mem_union.1 h).elim haB ha
    have hDH : B ∪ s ⊆ H := union_subset hBH ((subset_insert a s).trans hsub)
    set D₀ := B ∪ s with hD₀
    set F1 := (D₀.filter fun g => (a ∩ g).Nonempty).image c with hF1
    set F2 := (D₀.image c).filter
      (fun i => α * Fintype.card V / 2 < #((colorClass D₀ c i).biUnion id)) with hF2
    have hF1card : (#F1 : ℝ) ≤ #B + predDeg H rk a := by
      have h1 : D₀.filter (fun g => (a ∩ g).Nonempty) ⊆
          B ∪ H.filter fun g => g ≠ a ∧ (g ∩ a).Nonempty ∧ rk g < rk a := by
        intro g hg
        rw [mem_filter] at hg
        rcases mem_union.1 hg.1 with hgB | hgs
        · exact mem_union_left _ hgB
        · have hga : g ≠ a := fun h => ha (h ▸ hgs)
          refine mem_union_right _ (mem_filter.2 ⟨hDH hg.1, hga, ?_, ?_⟩)
          · rw [inter_comm]
            exact hg.2
          · exact lt_of_le_of_ne (hmax g hgs) fun h => hga (hinj (hDH hg.1) haH h)
      have : #F1 ≤ #B + predDeg H rk a :=
        card_image_le.trans ((card_le_card h1).trans (card_union_le _ _))
      exact_mod_cast this
    have hn : 0 < Fintype.card V := lt_of_lt_of_le (by omega)
      ((hsize a haH).trans (card_le_univ a))
    have hF2card : (#F2 : ℝ) ≤ Fintype.card V / (α / 2 * ((r - 1 : ℕ) : ℝ)) :=
      card_le_of_pairwiseDisjoint_matchings (hH.mono hDH) (r := r - 1) (by omega)
        (fun e he => by have := hsize e (hDH he); omega) (by positivity) hn F2 (colorClass D₀ c)
        (fun i _ => ⟨filter_subset _ _, IsProperEdgeColoring.pairwiseDisjoint_colorClass hcP i⟩)
        (pairwiseDisjoint_colorClass D₀ c _)
        (fun i hi => by have := (mem_filter.1 hi).2; linarith)
    have hlt : #(F1 ∪ F2) < #(L a) := by
      have h1 : (#(F1 ∪ F2) : ℝ) ≤ #F1 + #F2 := by exact_mod_cast card_union_le F1 F2
      have h2 := hroom a (mem_insert_self a s)
      have : (#(F1 ∪ F2) : ℝ) < #(L a) := by linarith
      exact_mod_cast this
    obtain ⟨y, hyL, hyF⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hyF1 : y ∉ F1 := fun h => hyF (mem_union_left _ h)
    have hyF2 : y ∉ F2 := fun h => hyF (mem_union_right _ h)
    have hupd : ∀ e ∈ D₀, Function.update c a y e = c e := fun e he =>
      Function.update_of_ne (fun h : e = a => haD (h ▸ he)) _ _
    refine ⟨Function.update c a y, ?_⟩
    rw [union_insert]
    refine ⟨fun e he f hf hne hint => ?_, fun e he => ?_, fun i => ?_⟩
    · by_cases hea : e = a <;> by_cases hfa : f = a
      · exact absurd (hea.trans hfa.symm) hne
      · have hfD : f ∈ D₀ := (mem_insert.1 hf).resolve_left hfa
        rw [hea] at hint ⊢
        rw [Function.update_self, hupd f hfD]
        exact fun h => hyF1 (mem_image.2 ⟨f, mem_filter.2 ⟨hfD, hint⟩, h.symm⟩)
      · have heD : e ∈ D₀ := (mem_insert.1 he).resolve_left hea
        rw [hfa] at hint ⊢
        rw [Function.update_self, hupd e heD]
        intro h
        refine hyF1 (mem_image.2 ⟨e, mem_filter.2 ⟨heD, ?_⟩, h⟩)
        rw [inter_comm]
        exact hint
      · have heD : e ∈ D₀ := (mem_insert.1 he).resolve_left hea
        have hfD : f ∈ D₀ := (mem_insert.1 hf).resolve_left hfa
        rw [hupd e heD, hupd f hfD]
        exact hcP e heD f hfD hne hint
    · rcases mem_insert.1 he with rfl | he
      · rw [Function.update_self]
        exact hyL
      · rw [hupd e he]
        exact hcL e he
    · rw [colorClass_insert_update haD]
      split_ifs with hyi
      · subst hyi
        right
        change ((((insert a (colorClass D₀ c y)).biUnion id).card : ℕ) : ℝ) ≤
          α * (Fintype.card V : ℝ)
        have hcov : (#((colorClass D₀ c y).biUnion id) : ℝ) ≤ α * Fintype.card V / 2 := by
          by_cases hyim : y ∈ D₀.image c
          · by_contra h
            exact hyF2 (mem_filter.2 ⟨hyim, not_le.1 h⟩)
          · have : colorClass D₀ c y = ∅ := filter_eq_empty_iff.2 fun e he h =>
              hyim (mem_image.2 ⟨e, he, h⟩)
            rw [this, biUnion_empty, card_empty, Nat.cast_zero]
            positivity
        have h1 : #((insert a (colorClass D₀ c y)).biUnion id) ≤
            #a + #((colorClass D₀ c y).biUnion id) := by
          rw [biUnion_insert]
          exact card_union_le _ _
        have h1R : (#((insert a (colorClass D₀ c y)).biUnion id) : ℝ) ≤
            #a + #((colorClass D₀ c y).biUnion id) := by exact_mod_cast h1
        have h2 := hsmall a (mem_insert_self a s)
        linarith
      · exact hcB i

/-- **Greedy bounded colouring from lists, explicit form.** Let $H$ be a linear hypergraph on a
finite set of $n$ vertices all of whose edges have at least $r \ge 2$ vertices, let
$\mathrm{rk}$ be a rank function on edges injective on $H$ (an order $\preceq$ of the edges), let
$\alpha > 0$, and let $B$ be the set of edges of $H$ with more than $\alpha n/2$ vertices. If
every edge $e$ of $H$ has a finite list $L(e)$ of colours from a nonempty colour set with
$|L(e)| > d^{\preceq}(e) + |B| + n/((\alpha/2)(r - 1))$, then $H$ has an $\alpha$-bounded
proper edge colouring $c$ with $c(e) \in L(e)$ for every edge $e$.

Here $H$ is linear if any two distinct edges share at most one vertex; for a rank function
$\mathrm{rk}$ on edges, $d^{\preceq}(e)$ is the number of edges $f \ne e$ of $H$ with
$f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$; an edge colouring is proper if
distinct intersecting edges get distinct colours, and $\alpha$-bounded if every colour is
assigned to at most one edge of $H$ or the edges of $H$ of that colour together cover at most
$\alpha n$ vertices.

This explicit form is derived here; Proposition 6.9 follows from it.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.9. -/
theorem exists_isBoundedColoring_of_lists [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H)
    {rk : Finset V → ℕ} (hinj : Set.InjOn rk H) {r : ℕ} (hr : 2 ≤ r)
    (hsize : ∀ e ∈ H, r ≤ #e) {α : ℝ} (hα : 0 < α) {κ : Type*} [DecidableEq κ] [Nonempty κ]
    (L : Finset V → Finset κ)
    (hroom : ∀ e ∈ H, (predDeg H rk e : ℝ) +
      #(H.filter fun e => α * Fintype.card V / 2 < #e) +
      Fintype.card V / (α / 2 * ((r - 1 : ℕ) : ℝ)) < #(L e)) :
    ∃ c : Finset V → κ, IsProperEdgeColoring H c ∧ (∀ e ∈ H, c e ∈ L e) ∧
      IsBoundedColoring H c α := by
  set B := H.filter fun e => α * Fintype.card V / 2 < #e with hB
  have hBH : B ⊆ H := filter_subset _ _
  have hnn : (0 : ℝ) ≤ Fintype.card V / (α / 2 * ((r - 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨c₀, hinj₀, hL₀⟩ := exists_injOn_of_lists L B (fun e he => by
    have h1 := hroom e (hBH he)
    have h2 : (0 : ℝ) ≤ predDeg H rk e := Nat.cast_nonneg _
    have : (#B : ℝ) < #(L e) := by linarith
    exact_mod_cast this) B subset_rfl
  have hc₀ : GoodOn L α B c₀ := by
    refine ⟨fun e he f hf hne _ h => hne (hinj₀ he hf h), hL₀, fun i => Or.inl ?_⟩
    rw [card_le_one]
    intro e he f hf
    rw [mem_colorClass] at he hf
    exact hinj₀ he.1 hf.1 (he.2.trans hf.2.symm)
  obtain ⟨c, hc⟩ := extend_goodOn hH hinj hr hsize hα L B hBH c₀ hc₀ (H \ B) sdiff_subset
    disjoint_sdiff (fun e he => by
      rw [Finset.mem_sdiff, hB, mem_filter] at he
      exact not_lt.1 fun h => he.2 ⟨he.1, h⟩)
    (fun e he => hroom e (mem_sdiff.1 he).1)
  rw [union_sdiff_of_subset hBH] at hc
  exact ⟨c, hc⟩

/-- **Proposition 6.9 for a nonempty colour set.** Let $\alpha_1, \alpha_2 \in (0, 1)$. For every
sufficiently large $r$ and then every sufficiently large $n$: let $H$ be a linear hypergraph on a
finite set of $n$ vertices all of whose edges have at least $r$ vertices, let $\preceq$ be a linear
order of its edges, given by a rank function $\mathrm{rk}$ injective on $H$, and let every edge $e$
have a finite list $C(e)$ of colours from a nonempty colour set with $|C(e)| \ge d^{\preceq}(e) +
\alpha_1 n$. Then $H$ has an $\alpha_2$-bounded proper edge colouring $\varphi$ with $\varphi(e) \in
C(e)$ for every edge $e$ (hierarchy $0 < 1/n_0 \ll 1/r \ll \alpha_1, \alpha_2 < 1$).

Here $H$ is linear if any two distinct edges share at most one vertex; for a rank function
$\mathrm{rk}$ on edges, $d^{\preceq}(e)$ is the number of edges $f \ne e$ of $H$ with
$f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$; an edge colouring is proper if
distinct intersecting edges get distinct colours, and $\alpha$-bounded if every colour is
assigned to at most one edge of $H$ or the edges of $H$ of that colour together cover at most
$\alpha n$ vertices. The colour set is assumed nonempty, as a colouring is a map into it: for an
empty colour set the statement fails even for the empty hypergraph.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.9. -/
theorem prop_6_9_of_nonempty :
    ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ r in atTop, ∀ᶠ n in atTop,
    ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
    ∀ (H : Finset (Finset V)) (rk : Finset V → ℕ), IsLinear H → Set.InjOn rk H →
      (∀ e ∈ H, r ≤ e.card) → ∀ (κ : Type) [DecidableEq κ] [Nonempty κ]
      (L : Finset V → Finset κ),
      (∀ e ∈ H, (predDeg H rk e : ℝ) + α₁ * n ≤ ((L e).card : ℝ)) →
    ∃ c : Finset V → κ, IsProperEdgeColoring H c ∧ (∀ e ∈ H, c e ∈ L e) ∧
      IsBoundedColoring H c α₂ := by
  intro α₁ hα₁ α₂ hα₂
  have hev := eq22 (α₂ / 2) ⟨by linarith [hα₂.1], by linarith [hα₂.2]⟩
  have hA : 0 < α₁ * α₂ := mul_pos hα₁.1 hα₂.1
  filter_upwards [eventually_ge_atTop (⌈8 / (α₁ * α₂)⌉₊ + 2)] with r hr
  filter_upwards [hev, eventually_ge_atTop (⌈8 / (α₁ * α₂)⌉₊ + 1)] with n h22 hn V _ _ hV H rk
    hH hinj hsize κ _ _ L hL
  subst hV
  have hr2 : 2 ≤ r := by omega
  have hceil : 8 / (α₁ * α₂) ≤ (⌈8 / (α₁ * α₂)⌉₊ : ℝ) := Nat.le_ceil _
  have hnR : 8 / (α₁ * α₂) + 1 ≤ (Fintype.card V : ℝ) := by
    have : ((⌈8 / (α₁ * α₂)⌉₊ + 1 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    push_cast at this
    linarith
  have hr1R : 8 / (α₁ * α₂) ≤ ((r - 1 : ℕ) : ℝ) := by
    have : ((⌈8 / (α₁ * α₂)⌉₊ + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈8 / (α₁ * α₂)⌉₊ + 1 ≤ r - 1)
    push_cast at this
    linarith
  have hn0 : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hnR
  have h8 : 0 < 8 / (α₁ * α₂) := by positivity
  have hBcard : (#(H.filter fun e => α₂ * Fintype.card V / 2 < #e) : ℝ) ≤ 2 / (α₂ / 2) := by
    refine le_trans ?_ (h22 V rfl H hH)
    exact_mod_cast card_le_card fun e he => by
      rw [mem_filter] at he ⊢
      exact ⟨he.1, by linarith [he.2]⟩
  have hBsmall : 2 / (α₂ / 2) < α₁ * Fintype.card V / 2 := by
    have e1 : 2 / (α₂ / 2) = 4 / α₂ := by rw [div_div_eq_mul_div]; ring
    have hk : 8 + α₁ * α₂ ≤ α₁ * α₂ * Fintype.card V := by
      have := mul_le_mul_of_nonneg_left hnR hA.le
      rw [mul_add, mul_div_cancel₀ _ hA.ne', mul_one] at this
      exact this
    rw [e1, div_lt_iff₀ hα₂.1]
    linarith
  have hheavy : (Fintype.card V : ℝ) / (α₂ / 2 * ((r - 1 : ℕ) : ℝ)) ≤
      α₁ * Fintype.card V / 4 := by
    have hr1pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := lt_of_lt_of_le h8 hr1R
    rw [div_le_iff₀ (mul_pos (by linarith [hα₂.1]) hr1pos)]
    have h1 : 8 / (α₁ * α₂) * (α₁ * α₂) = 8 := div_mul_cancel₀ _ hA.ne'
    have hk : 8 ≤ ((r - 1 : ℕ) : ℝ) * (α₁ * α₂) := by
      linarith [mul_le_mul_of_nonneg_right hr1R hA.le]
    have := mul_le_mul_of_nonneg_right hk hn0.le
    linarith
  exact exists_isBoundedColoring_of_lists hH hinj hr2 hsize hα₂.1 L fun e he => by
    have := hL e he
    linarith

/-- **Proposition 6.9 (greedy colouring from lists).** Let $\alpha_1, \alpha_2 \in (0, 1)$. For
every sufficiently large $r$ and then every sufficiently large $n$: let $H$ be a linear hypergraph
on a finite set of $n$ vertices all of whose edges have at least $r$ vertices, let $\preceq$ be a
linear order of its edges, given by a rank function $\mathrm{rk}$ injective on $H$, and let every
edge $e$ have a finite list $C(e)$ of colours from a nonempty colour set with $|C(e)| \ge
d^{\preceq}(e) + \alpha_1 n$. Then $H$ has an $\alpha_2$-bounded proper edge colouring $\varphi$
with $\varphi(e) \in C(e)$ for every edge $e$ (hierarchy $0 < 1/n_0 \ll 1/r \ll \alpha_1, \alpha_2 <
1$).

Here $H$ is linear if any two distinct edges share at most one vertex; for a rank function
$\mathrm{rk}$ on edges, $d^{\preceq}(e)$ is the number of edges $f \ne e$ of $H$ with
$f \cap e \ne \emptyset$ and $\mathrm{rk}(f) < \mathrm{rk}(e)$; an edge colouring is proper if
distinct intersecting edges get distinct colours, and $\alpha$-bounded if every colour is
assigned to at most one edge of $H$ or the edges of $H$ of that colour together cover at most
$\alpha n$ vertices. The colour set is assumed nonempty, as a colouring is a map into it: for an
empty colour set the statement fails even for the empty hypergraph.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.9. -/
theorem prop_6_9 : Prop69Statement := prop_6_9_of_nonempty

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
