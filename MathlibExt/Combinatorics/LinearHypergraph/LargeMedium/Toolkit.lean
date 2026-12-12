/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Bounded
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Tools for the proof of Theorem 6.1

Volumes of disjoint edge sets, concatenation of orderings, relabelling and gluing of edge
colourings, used in the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618.

## Main results

* `vol_union`, `vol_mono`, `vol_nonneg`: elementary facts about `vol`.
* `predDeg_mono`: backward degrees grow with the hypergraph.
* `appendRank`: the ordering of $A \cup B$ that puts $A$ first.
* `exists_relabel`: recolouring with colours in a prescribed interval, with the same classes.
* `IsProperEdgeColoring.glue`: gluing proper colourings of two edge sets.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Volume is additive.** For disjoint $A, B$, $\mathrm{vol}(A \cup B) = \mathrm{vol}(A) +
\mathrm{vol}(B)$. -/
theorem vol_union [Fintype V] {A B : Finset (Finset V)} (h : Disjoint A B) :
    vol (A ∪ B) = vol A + vol B := by
  unfold vol
  rw [sum_union h, add_div]

omit [DecidableEq V] in
/-- **Volume is monotone.** -/
theorem vol_mono [Fintype V] {A B : Finset (Finset V)} (h : A ⊆ B) : vol A ≤ vol B := by
  unfold vol
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _

omit [DecidableEq V] in
/-- **Volume is nonnegative.** -/
theorem vol_nonneg [Fintype V] (A : Finset (Finset V)) : 0 ≤ vol A :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Backward degrees grow with the hypergraph.** -/
theorem predDeg_mono {H₁ H₂ : Finset (Finset V)} (h : H₁ ⊆ H₂) (rk : Finset V → ℕ)
    (e : Finset V) : predDeg H₁ rk e ≤ predDeg H₂ rk e :=
  card_le_card (filter_subset_filter _ h)

/-- **Concatenated ordering.** The rank function that orders the edges of `A` by `rkA` and puts
every other edge after them, ordered by `rkB`. -/
def appendRank (A : Finset (Finset V)) (rkA rkB : Finset V → ℕ) (e : Finset V) : ℕ :=
  if e ∈ A then rkA e else A.sup rkA + 1 + rkB e

theorem appendRank_of_mem {A : Finset (Finset V)} {rkA rkB : Finset V → ℕ} {e : Finset V}
    (he : e ∈ A) : appendRank A rkA rkB e = rkA e := by simp [appendRank, he]

theorem appendRank_of_notMem {A : Finset (Finset V)} {rkA rkB : Finset V → ℕ} {e : Finset V}
    (he : e ∉ A) : appendRank A rkA rkB e = A.sup rkA + 1 + rkB e := by simp [appendRank, he]

/-- Edges of `A` come before all other edges in `appendRank`. -/
theorem appendRank_lt {A : Finset (Finset V)} {rkA rkB : Finset V → ℕ} {a b : Finset V}
    (ha : a ∈ A) (hb : b ∉ A) : appendRank A rkA rkB a < appendRank A rkA rkB b := by
  rw [appendRank_of_mem ha, appendRank_of_notMem hb]
  have := le_sup (f := rkA) ha
  omega

/-- `appendRank` is injective on $A \cup B$ when `rkA` is injective on `A` and `rkB` on `B`. -/
theorem appendRank_injOn {A B : Finset (Finset V)} {rkA rkB : Finset V → ℕ}
    (hA : Set.InjOn rkA A) (hB : Set.InjOn rkB B) :
    Set.InjOn (appendRank A rkA rkB) (A ∪ B : Finset (Finset V)) := by
  intro x hx y hy hxy
  rw [coe_union, Set.mem_union] at hx hy
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · rw [appendRank_of_mem hxA, appendRank_of_mem hyA] at hxy
    exact hA hxA hyA hxy
  · exact absurd hxy (appendRank_lt hxA hyA).ne
  · exact absurd hxy (appendRank_lt hyA hxA).ne'
  · rw [appendRank_of_notMem hxA, appendRank_of_notMem hyA] at hxy
    exact hB (hx.resolve_left hxA) (hy.resolve_left hyA) (by omega)

/-- Backward degrees of edges of `A` in the concatenated ordering. -/
theorem predDeg_appendRank_of_mem {A B : Finset (Finset V)} {rkA rkB : Finset V → ℕ}
    {a : Finset V} (ha : a ∈ A) :
    predDeg (A ∪ B) (appendRank A rkA rkB) a ≤ predDeg A rkA a := by
  unfold predDeg
  refine card_le_card fun g hg => ?_
  rw [mem_filter] at hg ⊢
  obtain ⟨hgAB, hne, hint, hlt⟩ := hg
  by_cases hgA : g ∈ A
  · rw [appendRank_of_mem hgA, appendRank_of_mem ha] at hlt
    exact ⟨hgA, hne, hint, hlt⟩
  · exact absurd hlt (not_lt.2 (appendRank_lt ha hgA).le)

/-- Backward degrees of the other edges in the concatenated ordering. -/
theorem predDeg_appendRank_of_notMem {A B : Finset (Finset V)} {rkA rkB : Finset V → ℕ}
    {b : Finset V} (hb : b ∉ A) :
    predDeg (A ∪ B) (appendRank A rkA rkB) b ≤
      #(A.filter fun g => g ≠ b ∧ (g ∩ b).Nonempty) + predDeg B rkB b := by
  unfold predDeg
  refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hg
  obtain ⟨hgAB, hne, hint, hlt⟩ := hg
  by_cases hgA : g ∈ A
  · exact mem_union_left _ (mem_filter.2 ⟨hgA, hne, hint⟩)
  · rw [appendRank_of_notMem hgA, appendRank_of_notMem hb] at hlt
    exact mem_union_right _ (mem_filter.2 ⟨(mem_union.1 hgAB).resolve_left hgA, hne, hint,
      by omega⟩)

omit [DecidableEq V] in
/-- **Relabelling a colouring.** Every colouring `c` of `H` can be replaced by a colouring with
values in $[o, o + |c(H)|)$ that has the same colour classes on `H`. -/
theorem exists_relabel {α : Type*} [DecidableEq α] (H : Finset (Finset V)) (c : Finset V → α)
    (o : ℕ) : ∃ c' : Finset V → ℕ, (∀ e ∈ H, o ≤ c' e ∧ c' e < o + #(H.image c)) ∧
      ∀ e ∈ H, ∀ f ∈ H, (c' e = c' f ↔ c e = c f) := by
  classical
  set S := H.image c
  refine ⟨fun e => if h : c e ∈ S then o + (S.equivFin ⟨c e, h⟩ : ℕ) else 0, fun e he => ?_,
    fun e he f hf => ?_⟩
  · have h : c e ∈ S := mem_image_of_mem c he
    simp only [h, ↓reduceDIte]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (S.equivFin ⟨c e, h⟩).isLt o⟩
  · have he' : c e ∈ S := mem_image_of_mem c he
    have hf' : c f ∈ S := mem_image_of_mem c hf
    simp only [he', hf', ↓reduceDIte]
    constructor
    · intro h
      have h2 : S.equivFin ⟨c e, he'⟩ = S.equivFin ⟨c f, hf'⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (S.equivFin.injective h2)
    · intro h
      simp only [h]

omit [DecidableEq V] in
/-- **Colour classes under the same partition.** If two colourings induce the same equality of
colours on `H`, every colour class of the second lies in a colour class of the first. -/
theorem colorClass_subset_of_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Finset (Finset V)} {c : Finset V → α} {c' : Finset V → β}
    (h : ∀ e ∈ H, ∀ f ∈ H, (c' e = c' f ↔ c e = c f)) (j : β) {e₀ : Finset V}
    (he₀ : e₀ ∈ colorClass H c' j) : colorClass H c' j ⊆ colorClass H c (c e₀) := by
  intro e he
  rw [mem_colorClass] at he he₀ ⊢
  exact ⟨he.1, (h e he.1 e₀ he₀.1).1 (he.2.trans he₀.2.symm)⟩

/-- Properness transfers along colourings with the same equality of colours. -/
theorem IsProperEdgeColoring.of_iff {α β : Type*} {H : Finset (Finset V)} {c : Finset V → α}
    {c' : Finset V → β} (hc : IsProperEdgeColoring H c)
    (h : ∀ e ∈ H, ∀ f ∈ H, (c' e = c' f ↔ c e = c f)) : IsProperEdgeColoring H c' :=
  fun e he f hf hne hint heq => hc e he f hf hne hint ((h e he f hf).1 heq)

/-- Boundedness transfers along colourings with the same equality of colours. -/
theorem IsBoundedColoring.of_iff [Fintype V] {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : Finset (Finset V)} {c : Finset V → α} {c' : Finset V → β} {a : ℝ}
    (hc : IsBoundedColoring H c a) (h : ∀ e ∈ H, ∀ f ∈ H, (c' e = c' f ↔ c e = c f)) :
    IsBoundedColoring H c' a := by
  intro j
  rcases (colorClass H c' j).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · left
    rw [hemp, card_empty]
    exact zero_le_one
  have hsub := colorClass_subset_of_iff h j he₀
  rcases hc (c e₀) with h1 | h1
  · exact Or.inl ((card_le_card hsub).trans h1)
  · right
    refine le_trans ?_ h1
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)

/-- The colouring that agrees with `cA` on `A` and with `cB` elsewhere. -/
def glue (A : Finset (Finset V)) {α : Type*} (cA cB : Finset V → α) (e : Finset V) : α :=
  if e ∈ A then cA e else cB e

theorem glue_of_mem {A : Finset (Finset V)} {α : Type*} {cA cB : Finset V → α} {e : Finset V}
    (he : e ∈ A) : glue A cA cB e = cA e := by simp [glue, he]

theorem glue_of_notMem {A : Finset (Finset V)} {α : Type*} {cA cB : Finset V → α}
    {e : Finset V} (he : e ∉ A) : glue A cA cB e = cB e := by simp [glue, he]

/-- **Gluing proper colourings.** Proper colourings of `A` and `B` that differ on intersecting
edges of `A` and `B` glue to a proper colouring of $A \cup B$. -/
theorem IsProperEdgeColoring.glue {α : Type*} {A B : Finset (Finset V)} {cA cB : Finset V → α}
    (hA : IsProperEdgeColoring A cA) (hB : IsProperEdgeColoring B cB)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).Nonempty → cA a ≠ cB b) :
    IsProperEdgeColoring (A ∪ B) (ErdosFaberLovasz.glue A cA cB) := by
  intro e he f hf hne hint
  by_cases heA : e ∈ A <;> by_cases hfA : f ∈ A
  · rw [glue_of_mem heA, glue_of_mem hfA]
    exact hA e heA f hfA hne hint
  · rw [glue_of_mem heA, glue_of_notMem hfA]
    exact hAB e heA f ((mem_union.1 hf).resolve_left hfA) hint
  · rw [glue_of_notMem heA, glue_of_mem hfA]
    refine (hAB f hfA e ((mem_union.1 he).resolve_left heA) ?_).symm
    rw [inter_comm]
    exact hint
  · rw [glue_of_notMem heA, glue_of_notMem hfA]
    exact hB e ((mem_union.1 he).resolve_left heA) f ((mem_union.1 hf).resolve_left hfA) hne
      hint

/-- Colour classes of a glued colouring. -/
theorem colorClass_glue_subset {α : Type*} [DecidableEq α] (A B : Finset (Finset V))
    (cA cB : Finset V → α) (i : α) :
    colorClass (A ∪ B) (ErdosFaberLovasz.glue A cA cB) i ⊆
      colorClass A cA i ∪ colorClass B cB i := by
  intro e he
  rw [mem_colorClass] at he
  by_cases heA : e ∈ A
  · rw [glue_of_mem heA] at he
    exact mem_union_left _ (mem_colorClass.2 ⟨heA, he.2⟩)
  · rw [glue_of_notMem heA] at he
    exact mem_union_right _ (mem_colorClass.2 ⟨(mem_union.1 he.1).resolve_left heA, he.2⟩)

/-- The vertex set of a union of two edge sets has at most the sum of their sizes. -/
theorem card_covered_union_le (A B : Finset (Finset V)) :
    #(covered id (A ∪ B)) ≤ #(covered id A) + #(covered id B) := by
  unfold covered
  rw [union_biUnion]
  exact card_union_le _ _

/-- **Few large edges** in the form of (2.2): for $a > 0$ and $n \ge (2 + a)/a^2$, at most
$2/a$ edges of a linear hypergraph have more than $a n$ vertices. -/
theorem IsLinear.card_filter_lt_le [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H)
    {a : ℝ} (ha : 0 < a) (hn : 2 + a ≤ a ^ 2 * Fintype.card V) :
    (#(H.filter fun e => a * Fintype.card V < #e) : ℝ) ≤ 2 / a := by
  refine le_trans ?_ (hH.card_filter_le_two_div ha hn)
  exact_mod_cast card_le_card fun e he => by
    rw [mem_filter] at he ⊢
    exact ⟨he.1, he.2.le⟩

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
