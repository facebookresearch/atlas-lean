/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import MathlibExt.Combinatorics.SimpleGraph.DegeneracyColoring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Chromatic numbers of complementary graphs

Two optimal colorings distinguish every vertex by its pair of colors. For the sum upper bound,
find large minimum-degree subgraphs in the graph and its complement. If their vertex sets meet,
the degrees of a shared vertex add to the order minus one; if not, their orders add to at most
the order. For the converse, fill part of a rectangle of colors, retaining one full row and one
full column. This realizes every feasible pair without assuming regularity or connectedness.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V]

private lemma product_lower (G : SimpleGraph V) : Fintype.card V ≤
    G.chromaticNumber.toNat * Gᶜ.chromaticNumber.toNat := by
  obtain ⟨c⟩ := colorable_chromaticNumber (colorable_of_fintype G)
  obtain ⟨d⟩ := colorable_chromaticNumber (colorable_of_fintype Gᶜ)
  have hinj : Function.Injective (fun v => (c v, d v)) := by
    intro u v he
    by_contra h
    by_cases huv : G.Adj u v
    · exact c.valid huv (congrArg Prod.fst he)
    · exact d.valid ((G.compl_adj u v).2 ⟨h, huv⟩) (congrArg Prod.snd he)
  simpa using Fintype.card_le_of_injective _ hinj

-- Failure of (k+1)-colorability forces a nonempty induced subgraph of minimum degree ≥ k+1.
private lemma large_core (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (h : k + 2 ≤ G.chromaticNumber.toNat) :
    ∃ S : Set V, k + 2 ≤ S.ncard ∧ ∀ v ∈ S, k + 1 ≤ G.degree v := by
  have hnd : ¬G.IsDegenerate k := by
    intro hd
    have hle := ENat.toNat_le_toNat hd.colorable.chromaticNumber_le (ENat.natCast_ne_top _)
    simp only [ENat.toNat_natCast] at hle
    omega
  unfold IsDegenerate IsDegenerateOn at hnd
  push Not at hnd
  obtain ⟨S, ⟨v, hv⟩, _, hS⟩ := hnd
  refine ⟨S, ?_, fun u hu => ?_⟩
  · have hlt : G.neighborSet v ∩ S ⊂ S :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,
        fun e => (G.loopless.irrefl v) ((e.symm ▸ hv : v ∈ G.neighborSet v ∩ S).1)⟩
    have := Set.ncard_lt_ncard hlt
    have := hS v hv
    omega
  · rw [← ncard_neighborSet]
    exact (hS u hu).trans_le (Set.ncard_le_ncard Set.inter_subset_left)

private lemma sum_upper (G : SimpleGraph V) :
    G.chromaticNumber.toNat + Gᶜ.chromaticNumber.toNat ≤ Fintype.card V + 1 := by
  classical
  have hcard (F : SimpleGraph V) : F.chromaticNumber.toNat ≤ Fintype.card V := by
    simpa using ENat.toNat_le_toNat F.chromaticNumber_le_card (ENat.natCast_ne_top _)
  by_cases ha : G.chromaticNumber.toNat ≤ 1
  · have := hcard Gᶜ; omega
  by_cases hb : Gᶜ.chromaticNumber.toNat ≤ 1
  · have := hcard G; omega
  obtain ⟨S, hS, hs⟩ := large_core G (G.chromaticNumber.toNat - 2) (by omega)
  obtain ⟨T, hT, ht⟩ := large_core Gᶜ (Gᶜ.chromaticNumber.toNat - 2) (by omega)
  by_cases hd : Disjoint S T
  · have h := (S ∪ T).ncard_le_card
    rw [Set.ncard_union_eq hd, Nat.card_eq_fintype_card] at h
    omega
  · obtain ⟨v, hvs, hvt⟩ := Set.not_disjoint_iff.mp hd
    have h₁ := hs v hvs
    have h₂ := ht v hvt
    rw [degree_compl] at h₂
    have := G.degree_lt_card_verts v
    omega

/-- **Nordhaus–Gaddum bounds for the chromatic number.** For a finite simple graph on $n$
vertices, write $a$ and $b$ for the chromatic numbers of the graph and its complement. Then
$2\sqrt n\le a+b\le n+1$ and $n\le ab\le (n+1)^2/4$.

Source: E. A. Nordhaus and J. W. Gaddum, *On complementary graphs* (1956), with the product
upper bound due to A. A. Zykov (1949), as stated in K. L. Collins and A. Trenk,
[Theorem 1.1, p. 2](https://arxiv.org/pdf/1203.5765v1#page=2). -/
public theorem nordhausGaddum_chromaticNumber (G : SimpleGraph V) :
    let n : ℝ := Fintype.card V
    let a : ℝ := G.chromaticNumber.toNat
    let b : ℝ := Gᶜ.chromaticNumber.toNat
    (2 * Real.sqrt n ≤ a + b ∧ a + b ≤ n + 1) ∧ (n ≤ a * b ∧ a * b ≤ (n + 1)^2 / 4) := by
  dsimp only
  set n := (Fintype.card V : ℝ)
  set a := (G.chromaticNumber.toNat : ℝ)
  set b := (Gᶜ.chromaticNumber.toNat : ℝ)
  have hs : a + b ≤ n + 1 := by
    dsimp [a, b, n]; exact_mod_cast sum_upper G
  have hp : n ≤ a * b := by
    dsimp [a, b, n]; exact_mod_cast product_lower G
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have h₁ : 2 * Real.sqrt n ≤ a + b := by
    by_contra! h
    have := mul_self_lt_mul_self (add_nonneg ha hb) h
    nlinarith [Real.sq_sqrt hn, sq_nonneg (a - b)]
  refine ⟨⟨h₁, hs⟩, hp, ?_⟩
  nlinarith [sq_nonneg (a - b), mul_self_le_mul_self (add_nonneg ha hb) hs]

-- Keep the coordinate axes in an a-by-b grid and add arbitrary cells up to order n.
-- Rows are independent and columns are cliques in the complete multipartite graph on the cells.
private lemma realize {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b ≤ n + 1) (hp : n ≤ a * b) :
    ∃ G : SimpleGraph (Fin n), G.chromaticNumber = a ∧ Gᶜ.chromaticNumber = b := by
  classical
  let i₀ : Fin a := ⟨0, ha⟩
  let j₀ : Fin b := ⟨0, hb⟩
  let col := (univ : Finset (Fin a)) ×ˢ {j₀}
  let row := {i₀} ×ˢ (univ.erase j₀)
  have hd : Disjoint col row := disjoint_product.mpr (Or.inr (by simp))
  have hc : (col ∪ row).card ≤ n := by
    rw [card_union_of_disjoint hd]
    simp only [col, row, card_product, card_singleton, mul_one, one_mul,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hsize⟩ := (col ∪ row).exists_superset_card_eq hc (by simpa using hp)
  let e := T.equivFinOfCardEq hsize
  let x (v : Fin n) := (e.symm v).val.1
  let y (v : Fin n) := (e.symm v).val.2
  let G := (⊤ : SimpleGraph (Fin a)).comap x
  have hcol (i : Fin a) : (i, j₀) ∈ T := hT (mem_union_left _ (by simp [col]))
  have hrow (j : Fin b) : (i₀, j) ∈ T := by
    by_cases hj : j = j₀
    · simpa [hj] using hcol i₀
    · exact hT (mem_union_right _ (by simp [row, hj]))
  have hpair {u v : Fin n} (hx : x u = x v) (hy : y u = y v) : u = v :=
    e.symm.injective (Subtype.ext (Prod.ext hx hy))
  refine ⟨G, le_antisymm (chromaticNumber_le_iff_colorable.mpr ⟨Hom.comap x _⟩) ?_,
    le_antisymm (chromaticNumber_le_iff_colorable.mpr ?_) ?_⟩
  · apply le_chromaticNumber_of_pairwise_adj (ι := Fin a) (by simp)
      (fun i => e ⟨(i, j₀), hcol i⟩)
    intro i i' h
    simpa only [G, comap_adj, top_adj, x, Equiv.symm_apply_apply] using h
  · refine ⟨Coloring.mk y fun {u v} huv hy => ?_⟩
    have h := (G.compl_adj u v).mp huv
    exact h.1 (hpair (not_not.mp h.2) hy)
  · apply le_chromaticNumber_of_pairwise_adj (ι := Fin b) (by simp)
      (fun j => e ⟨(i₀, j), hrow j⟩)
    intro j j' h
    refine (G.compl_adj _ _).2 ⟨fun he => h ?_, ?_⟩
    · simpa only [y, Equiv.symm_apply_apply] using congrArg y he
    · simp [G, x]

/-- **Realizing both chromatic numbers at a prescribed order.** For positive integers $a,b$ and
an order $n$, an $n$-vertex simple graph whose chromatic number is $a$ and whose complement has
chromatic number $b$ exists exactly when $a+b\le n+1$ and $n\le ab$.

Source: Sunny Joseph Kalayathankal and Susanth C,
[Theorem 1.3, p. 2](https://arxiv.org/pdf/1404.1698v2#page=2), where the realization is stated
with four numerical bounds at positive order; this equivalent two-constraint form also treats
order zero. -/
public theorem exists_chromaticNumber_compl_eq_iff {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ G : SimpleGraph (Fin n), G.chromaticNumber = a ∧ Gᶜ.chromaticNumber = b) ↔
      a + b ≤ n + 1 ∧ n ≤ a * b := by
  refine ⟨?_, fun ⟨hs, hp⟩ => realize ha hb hs hp⟩
  rintro ⟨G, hG, hC⟩
  simpa only [hG, hC, ENat.toNat_natCast, Fintype.card_fin] using
    And.intro (sum_upper G) (product_lower G)

end SimpleGraph
