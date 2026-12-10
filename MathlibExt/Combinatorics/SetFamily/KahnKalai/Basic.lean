/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Covers, costs and minimal fragments

Finite-set definitions for the Park–Pham proof of the Kahn–Kalai conjecture, in the
formulation of B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai
conjecture* (arXiv:2306.12576v1), §1 (Definitions 2–3) and §2 (Definitions 4–5), for a single
sampling probability.

* `KahnKalai.IsCover`, `KahnKalai.ecost`, `KahnKalai.cost`: covers and the `q`-cost.
* `KahnKalai.fragments`, `KahnKalai.minFragments`, `KahnKalai.largeFragments`,
  `KahnKalai.smallFragments`: fragments and minimal fragments.
* `KahnKalai.bweight`, `KahnKalai.upProb`: the `p`-biased product measure on subsets of a
  finite type, as finite sums.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*}

/-- **Covers.** A family $G$ of finite sets covers a family $H$ if every member of $H$ contains
a member of $G$: $\forall S \in H,\ \exists T \in G,\ T \subseteq S$. -/
def IsCover (G H : Finset (Finset X)) : Prop :=
  ∀ S ∈ H, ∃ T ∈ G, T ⊆ S

instance instDecidableIsCover [DecidableEq X] (G H : Finset (Finset X)) :
    Decidable (IsCover G H) :=
  inferInstanceAs (Decidable (∀ S ∈ H, ∃ T ∈ G, T ⊆ S))

/-- **Expected count.** For a real $q$ and a family $G$ of finite sets,
$e_q(G) = \sum_{T \in G} q^{|T|}$. -/
def ecost (q : ℝ) (G : Finset (Finset X)) : ℝ :=
  ∑ T ∈ G, q ^ T.card

/-- **The `q`-cost.** For a real $q$ and a family $H$ of subsets of a finite type $X$,
$c_q(H) = \min \{ e_q(G) : G \subseteq 2^X,\ G \text{ covers } H \}$, where
$e_q(G) = \sum_{T \in G} q^{|T|}$; the minimum exists since $H$ covers itself and there are
finitely many families. -/
noncomputable def cost [Fintype X] [DecidableEq X] (q : ℝ) (H : Finset (Finset X)) : ℝ :=
  ((univ : Finset (Finset (Finset X))).filter (fun G => IsCover G H)).inf'
    ⟨H, mem_filter.2 ⟨mem_univ _, fun S hS => ⟨S, hS, subset_rfl⟩⟩⟩ (ecost q)

/-- **Fragments.** For a family $H$ of finite sets and a finite set $W$, the fragments of $H$
and $W$ are the sets $S \setminus W$ with $S \in H$. -/
def fragments [DecidableEq X] (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  H.image (· \ W)

/-- **Minimal fragments.** The inclusion-minimal fragments of $H$ and $W$: the fragments $T$
such that every fragment $T' \subseteq T$ equals $T$. -/
def minFragments [DecidableEq X] (H : Finset (Finset X)) (W : Finset X) : Finset (Finset X) :=
  (fragments H W).filter (fun T => ∀ T' ∈ fragments H W, T' ⊆ T → T' = T)

/-- **Large minimal fragments.** $\mathcal L_m(H, W)$, the minimal fragments of $H$ and $W$
with at least $m$ elements. -/
def largeFragments [DecidableEq X] (m : ℕ) (H : Finset (Finset X)) (W : Finset X) :
    Finset (Finset X) :=
  (minFragments H W).filter (fun T => m ≤ T.card)

/-- **Small minimal fragments.** $\mathcal S_m(H, W)$, the minimal fragments of $H$ and $W$
with fewer than $m$ elements. -/
def smallFragments [DecidableEq X] (m : ℕ) (H : Finset (Finset X)) (W : Finset X) :
    Finset (Finset X) :=
  (minFragments H W).filter (fun T => T.card < m)

/-- **The `p`-biased weight.** For a real $p$ and a subset $W$ of a finite type $X$,
$w_p(W) = p^{|W|} (1 - p)^{|X \setminus W|}$, the probability that a random subset of $X$
containing each element independently with probability $p \in [0, 1]$ equals $W$. -/
def bweight [Fintype X] [DecidableEq X] (p : ℝ) (W : Finset X) : ℝ :=
  p ^ W.card * (1 - p) ^ Wᶜ.card

/-- **Probability of containing a member.** For a real $p$ and a family $H$ of subsets of a
finite type $X$, $\sum_{W \supseteq S \text{ for some } S \in H} w_p(W)$ with
$w_p(W) = p^{|W|}(1-p)^{|X \setminus W|}$: for $p \in [0, 1]$ the probability that a
$p$-biased random subset of $X$ contains a member of $H$. -/
def upProb [Fintype X] [DecidableEq X] (p : ℝ) (H : Finset (Finset X)) : ℝ :=
  ∑ W ∈ univ.filter (fun W => ∃ S ∈ H, S ⊆ W), bweight p W

/-- Expected counts are nonnegative for `0 ≤ q`. -/
theorem ecost_nonneg {q : ℝ} (hq : 0 ≤ q) (G : Finset (Finset X)) : 0 ≤ ecost q G := by
  exact sum_nonneg fun T _ => pow_nonneg hq _

section Costs

variable [Fintype X] [DecidableEq X]

/-! ### Costs -/

/-- The `q`-cost of a family is at most the expected count of any cover. -/
theorem cost_le_ecost {q : ℝ} {G H : Finset (Finset X)} (h : IsCover G H) :
    cost q H ≤ ecost q G := by
  have hG : G ∈ (univ : Finset (Finset (Finset X))).filter (fun G => IsCover G H) :=
    mem_filter.2 ⟨mem_univ _, h⟩
  exact inf'_le _ hG

/-- The `q`-cost is attained by some cover. -/
theorem exists_isCover_ecost_eq_cost (q : ℝ) (H : Finset (Finset X)) :
    ∃ G, IsCover G H ∧ ecost q G = cost q H := by
  obtain ⟨G, hG, he⟩ := exists_mem_eq_inf' (f := ecost q)
    (⟨H, mem_filter.2 ⟨mem_univ _, fun S hS => ⟨S, hS, subset_rfl⟩⟩⟩ :
      ((univ : Finset (Finset (Finset X))).filter (fun G => IsCover G H)).Nonempty)
  exact ⟨G, (mem_filter.1 hG).2, he.symm⟩

/-- A lower bound for the expected count of every cover bounds the `q`-cost. -/
theorem le_cost {q c : ℝ} {H : Finset (Finset X)} (h : ∀ G, IsCover G H → c ≤ ecost q G) :
    c ≤ cost q H := by
  exact le_inf' _ _ fun G hG => h G (mem_filter.1 hG).2

/-- The `q`-cost is nonnegative for `0 ≤ q`. -/
theorem cost_nonneg {q : ℝ} (hq : 0 ≤ q) (H : Finset (Finset X)) : 0 ≤ cost q H := by
  obtain ⟨G, -, he⟩ := exists_isCover_ecost_eq_cost q H
  exact he ▸ ecost_nonneg hq G

/-- For `0 ≤ q`, the empty family has `q`-cost `0`. -/
theorem cost_empty {q : ℝ} (hq : 0 ≤ q) : cost q (∅ : Finset (Finset X)) = 0 := by
  refine le_antisymm ?_ (cost_nonneg hq _)
  exact (cost_le_ecost (G := ∅) fun S hS => absurd hS (notMem_empty S)).trans_eq (by simp [ecost])

/-- **Subadditivity of the `q`-cost.** $c_q(H_1 \cup H_2) \le c_q(H_1) + c_q(H_2)$. -/
theorem cost_union_le {q : ℝ} (hq : 0 ≤ q) (H₁ H₂ : Finset (Finset X)) :
    cost q (H₁ ∪ H₂) ≤ cost q H₁ + cost q H₂ := by
  obtain ⟨G₁, h₁, e₁⟩ := exists_isCover_ecost_eq_cost q H₁
  obtain ⟨G₂, h₂, e₂⟩ := exists_isCover_ecost_eq_cost q H₂
  rw [← e₁, ← e₂]
  refine (cost_le_ecost (G := G₁ ∪ G₂) fun S hS => ?_).trans ?_
  · rcases mem_union.1 hS with hS | hS
    · obtain ⟨T, hT, hTS⟩ := h₁ S hS
      exact ⟨T, mem_union_left _ hT, hTS⟩
    · obtain ⟨T, hT, hTS⟩ := h₂ S hS
      exact ⟨T, mem_union_right _ hT, hTS⟩
  · rw [ecost, ecost, ecost, ← sum_union_inter]
    exact le_add_of_nonneg_right (ecost_nonneg hq _)

/-- If `H'` covers `H`, every cover of `H'` covers `H`, so $c_q(H) \le c_q(H')$. -/
theorem cost_le_cost_of_isCover {q : ℝ} {H H' : Finset (Finset X)} (h : IsCover H' H) :
    cost q H ≤ cost q H' := by
  obtain ⟨G, hG, he⟩ := exists_isCover_ecost_eq_cost q H'
  rw [← he]
  refine cost_le_ecost fun S hS => ?_
  obtain ⟨T, hT, hTS⟩ := h S hS
  obtain ⟨U, hU, hUT⟩ := hG T hT
  exact ⟨U, hU, hUT.trans hTS⟩

end Costs

section Fragments

variable [DecidableEq X]

/-! ### Fragments -/

/-- Fragments are disjoint from the set they are taken against. -/
theorem disjoint_of_mem_fragments {H : Finset (Finset X)} {W T : Finset X}
    (h : T ∈ fragments H W) : Disjoint T W := by
  obtain ⟨S, -, rfl⟩ := mem_image.1 h
  exact sdiff_disjoint

/-- The minimal fragments of `H` and `W` cover `H`. -/
theorem isCover_minFragments (H : Finset (Finset X)) (W : Finset X) :
    IsCover (minFragments H W) H := by
  intro S hS
  have hne : ((fragments H W).filter (· ⊆ S \ W)).Nonempty :=
    ⟨S \ W, mem_filter.2 ⟨mem_image_of_mem _ hS, subset_rfl⟩⟩
  obtain ⟨T, hT, he⟩ := exists_mem_eq_inf' hne card
  rw [mem_filter] at hT
  refine ⟨T, mem_filter.2 ⟨hT.1, fun T' hT' hT'T => ?_⟩, hT.2.trans sdiff_subset⟩
  have hT'm : T' ∈ (fragments H W).filter (· ⊆ S \ W) :=
    mem_filter.2 ⟨hT', Subset.trans hT'T hT.2⟩
  have hle := inf'_le card hT'm
  rw [he] at hle
  exact eq_of_subset_of_card_le hT'T hle

/-- The minimal fragments split into the small and the large ones. -/
theorem minFragments_eq_union (m : ℕ) (H : Finset (Finset X)) (W : Finset X) :
    minFragments H W = smallFragments m H W ∪ largeFragments m H W := by
  ext T
  simp only [smallFragments, largeFragments, mem_union, mem_filter]
  have := lt_or_ge T.card m
  tauto

/-- Small minimal fragments have fewer than `m` elements. -/
theorem card_lt_of_mem_smallFragments {m : ℕ} {H : Finset (Finset X)} {W T : Finset X}
    (h : T ∈ smallFragments m H W) : T.card < m := by
  exact (mem_filter.1 h).2

/-- A set `B` containing a small minimal fragment of `H` and `W` gives a member of `H` inside
`W ∪ B`. -/
theorem exists_subset_union_of_mem_smallFragments {m : ℕ} {H : Finset (Finset X)}
    {W T B : Finset X} (h : T ∈ smallFragments m H W) (hTB : T ⊆ B) :
    ∃ S ∈ H, S ⊆ W ∪ B := by
  obtain ⟨S, hS, rfl⟩ := mem_image.1 (mem_filter.1 (mem_filter.1 h).1).1
  exact ⟨S, hS, sdiff_le_iff.1 hTB⟩

/-- A minimal fragment `T` of `H` and `W` lies inside every member `S` of `H` with
`S ⊆ W ∪ T`. -/
theorem subset_of_mem_minFragments {H : Finset (Finset X)} {W T S : Finset X}
    (hT : T ∈ minFragments H W) (hS : S ∈ H) (hSWT : S ⊆ W ∪ T) : T ⊆ S := by
  have h := (mem_filter.1 hT).2 (S \ W) (mem_image_of_mem _ hS) (sdiff_le_iff.2 hSWT)
  exact h ▸ sdiff_subset

/-- Large minimal fragments are minimal fragments. -/
theorem mem_minFragments_of_mem_largeFragments {m : ℕ} {H : Finset (Finset X)}
    {W T : Finset X} (h : T ∈ largeFragments m H W) : T ∈ minFragments H W := by
  exact (mem_filter.1 h).1

/-- Large minimal fragments have at least `m` elements. -/
theorem le_card_of_mem_largeFragments {m : ℕ} {H : Finset (Finset X)} {W T : Finset X}
    (h : T ∈ largeFragments m H W) : m ≤ T.card := by
  exact (mem_filter.1 h).2

/-- Minimal fragments are fragments. -/
theorem mem_fragments_of_mem_minFragments {H : Finset (Finset X)} {W T : Finset X}
    (h : T ∈ minFragments H W) : T ∈ fragments H W := by
  exact (mem_filter.1 h).1

/-- Membership in the fragments. -/
theorem mem_fragments {H : Finset (Finset X)} {W T : Finset X} :
    T ∈ fragments H W ↔ ∃ S ∈ H, S \ W = T := by
  exact mem_image

end Fragments

section FragmentCosts

variable [Fintype X] [DecidableEq X]

/-- $c_q(H) \le c_q(\mathcal S_m(H, W)) + c_q(\mathcal L_m(H, W))$. -/
theorem cost_le_small_add_large {q : ℝ} (hq : 0 ≤ q) (m : ℕ) (H : Finset (Finset X))
    (W : Finset X) :
    cost q H ≤ cost q (smallFragments m H W) + cost q (largeFragments m H W) := by
  calc cost q H ≤ cost q (minFragments H W) := cost_le_cost_of_isCover (isCover_minFragments H W)
    _ ≤ _ := by rw [minFragments_eq_union m]; exact cost_union_le hq _ _

end FragmentCosts

end KahnKalai
