/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Reordering.Neighbourhood
import MathlibExt.Combinatorics.LinearHypergraph.Counting
import Mathlib.Data.Nat.Choose.Cast

/-!
# Bounded colourings (Proposition 6.8)

Proposition 6.8 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698). A proper
edge colouring is $\alpha$-bounded (`IsBoundedColoring`) if every colour class is a single edge or
covers at most $\alpha n$ vertices.

## Main results

* `card_le_of_pairwiseDisjoint_matchings`: Proposition 6.8 (i), for $n \ge 1$.
* `exists_isBoundedColoring_of_edgeColorable`: Proposition 6.8 (ii).
* `prop_6_8_of_pos`, `prop_6_8`: Proposition 6.8 in the form of `Prop68Statement`, which
  assumes $n \ge 1$: part (i) fails for the empty vertex type ($t = 1$ empty matchings cover
  $0 \ge \alpha \cdot 0$ vertices).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

-- Colour classes are matchings: every colour class of a proper edge colouring is a set of
-- pairwise disjoint edges.
theorem IsProperEdgeColoring.pairwiseDisjoint_colorClass {α : Type*} [DecidableEq α]
    {H : Finset (Finset V)} {c : Finset V → α} (hc : IsProperEdgeColoring H c) (i : α) :
    ((colorClass H c i : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  intro e he f hf hne
  rw [mem_coe, mem_colorClass] at he hf
  change Disjoint e f
  exact disjoint_left.2 fun v hve hvf =>
    hc e he.1 f hf.1 hne ⟨v, mem_inter.2 ⟨hve, hvf⟩⟩ (he.2.trans hf.2.symm)

-- Distinct colour classes are disjoint.
omit [DecidableEq V] in
theorem pairwiseDisjoint_colorClass {α : Type*} [DecidableEq α] (H : Finset (Finset V))
    (c : Finset V → α) (S : Set α) : S.PairwiseDisjoint (colorClass H c) := by
  intro i _ j _ hij
  exact disjoint_left.2 fun e hi hj =>
    hij ((mem_colorClass.1 hi).2.symm.trans (mem_colorClass.1 hj).2)

/-- **Few large edge-disjoint matchings.** Let $\alpha > 0$, let $r \ge 1$ be an integer, and let
$H$ be a linear hypergraph (any two distinct edges share at most one vertex) on a finite set of $n
\ge 1$ vertices all of whose edges have at least $r + 1$ vertices. Let $S$ be a finite index set
and, for $i \in S$, let $M_i \subseteq H$ be a matching (a set of pairwise disjoint edges), such
that $M_i \cap M_j = \emptyset$ for distinct $i, j \in S$ and each $M_i$ covers at least $\alpha n$
vertices. Then $|S| \le n/(\alpha r)$.

This is part (i) of Proposition 6.8 of Kang, Kelly, Kühn, Methuku and Osthus.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.8 (i). -/
theorem card_le_of_pairwiseDisjoint_matchings [Fintype V] {H : Finset (Finset V)}
    (hH : IsLinear H) {r : ℕ} (hr : 1 ≤ r) (hsize : ∀ e ∈ H, r + 1 ≤ #e) {α : ℝ} (hα : 0 < α)
    (hn : 0 < Fintype.card V) {ι : Type*} (S : Finset ι) (M : ι → Finset (Finset V))
    (hM : ∀ i ∈ S, M i ⊆ H ∧ (M i : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : (S : Set ι).PairwiseDisjoint M)
    (hcov : ∀ i ∈ S, α * Fintype.card V ≤ #((M i).biUnion id)) :
    (#S : ℝ) ≤ Fintype.card V / (α * r) := by
  have hU : S.biUnion M ⊆ H := biUnion_subset.2 fun i hi => (hM i hi).1
  have h1 := (hH.mono hU).sum_choose_two_le
  rw [sum_biUnion hdisj] at h1
  have h1R : ((∑ i ∈ S, ∑ e ∈ M i, (#e).choose 2 : ℕ) : ℝ) ≤
      (((Fintype.card V).choose 2 : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_choose_two] at h1R
  push_cast at h1R
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hper : ∀ i ∈ S, r * (α * Fintype.card V) / 2 ≤
      ∑ e ∈ M i, ((#e).choose 2 : ℝ) := by
    intro i hi
    have hcard : (#((M i).biUnion id) : ℝ) = ∑ e ∈ M i, (#e : ℝ) := by
      rw [card_biUnion (hM i hi).2]
      push_cast
      rfl
    calc r * (α * Fintype.card V) / 2 ≤ r * (#((M i).biUnion id) : ℝ) / 2 := by
          have := hcov i hi
          have h0 : (0 : ℝ) ≤ r := by positivity
          nlinarith
      _ = ∑ e ∈ M i, r * (#e : ℝ) / 2 := by
          rw [hcard, mul_sum]
          simp only [div_eq_mul_inv, sum_mul]
      _ ≤ ∑ e ∈ M i, ((#e).choose 2 : ℝ) := sum_le_sum fun e he => by
          have : (r : ℝ) + 1 ≤ #e := by exact_mod_cast hsize e ((hM i hi).1 he)
          rw [Nat.cast_choose_two]
          nlinarith
  have hsum : (#S : ℝ) * (r * (α * Fintype.card V) / 2) ≤
      ∑ i ∈ S, ∑ e ∈ M i, ((#e).choose 2 : ℝ) := by
    have := card_nsmul_le_sum S (fun i => ∑ e ∈ M i, ((#e).choose 2 : ℝ)) _ hper
    rwa [nsmul_eq_mul] at this
  rw [le_div_iff₀ (by positivity)]
  have h2 : (#S : ℝ) * (α * r) * Fintype.card V ≤ Fintype.card V * Fintype.card V := by
    nlinarith
  exact le_of_mul_le_mul_right (by linarith) hnR

omit [DecidableEq V] in
/-- **Splitting a set of edges into light parts.** For $A > 0$, every finite set $M$ of edges can
be split by a labelling $g$ with labels below $m$ into parts that are a single edge or have total
size at most $A$, where $(m - 1) A/2 \le \sum_{e \in M} |e|$. -/
private theorem exists_bins (M : Finset (Finset V)) {A : ℝ} (hA : 0 < A) :
    ∃ (m : ℕ) (g : Finset V → ℕ), (∀ e ∈ M, g e < m) ∧
      (∀ j, #(M.filter fun e => g e = j) ≤ 1 ∨
        ∑ e ∈ M.filter (fun e => g e = j), (#e : ℝ) ≤ A) ∧
      ((m : ℝ) - 1) * (A / 2) ≤ ∑ e ∈ M, (#e : ℝ) := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => 0, by simp, fun j => Or.inl (by simp), ?_⟩
    simp only [Nat.cast_zero, zero_sub, sum_empty]
    linarith
  | insert a M ha ih =>
    obtain ⟨m, g, hlt, hcls, hbd⟩ := ih
    have hsum_ins : ∑ e ∈ insert a M, (#e : ℝ) = #a + ∑ e ∈ M, (#e : ℝ) := sum_insert ha
    have ha0 : (0 : ℝ) ≤ #a := Nat.cast_nonneg _
    have hfilt : ∀ j j', (insert a M).filter (fun e => Function.update g a j e = j') =
        if j = j' then insert a (M.filter fun e => g e = j') else M.filter fun e => g e = j' := by
      intro j j'
      have : M.filter (fun e => Function.update g a j e = j') = M.filter fun e => g e = j' :=
        filter_congr fun e he => by rw [Function.update_of_ne (fun h : e = a => ha (h ▸ he))]
      simp only [filter_insert, Function.update_self, this]
    by_cases hfit : ∃ j < m, ∑ e ∈ M.filter (fun e => g e = j), (#e : ℝ) + #a ≤ A
    · obtain ⟨j, hj, hjA⟩ := hfit
      refine ⟨m, Function.update g a j, fun e he => ?_, fun j' => ?_, ?_⟩
      · rcases mem_insert.1 he with rfl | he
        · rw [Function.update_self]
          exact hj
        · rw [Function.update_of_ne (fun h : e = a => ha (h ▸ he))]
          exact hlt e he
      · rw [hfilt]
        split_ifs with hjj
        · subst hjj
          right
          rw [sum_insert (fun h => ha (mem_filter.1 h).1)]
          linarith
        · exact hcls j'
      · rw [hsum_ins]
        linarith
    · simp only [not_exists, not_and, not_le] at hfit
      refine ⟨m + 1, Function.update g a m, fun e he => ?_, fun j' => ?_, ?_⟩
      · rcases mem_insert.1 he with rfl | he
        · rw [Function.update_self]
          omega
        · rw [Function.update_of_ne (fun h : e = a => ha (h ▸ he))]
          have := hlt e he
          omega
      · rw [hfilt]
        split_ifs with hjj
        · subst hjj
          left
          have : M.filter (fun e => g e = m) = ∅ :=
            filter_eq_empty_iff.2 fun e he h => by
              have := hlt e he
              omega
          rw [this]
          simp
        · exact hcls j'
      · rw [hsum_ins]
        push_cast
        rcases le_or_gt (A / 2) (#a : ℝ) with h | h
        · nlinarith
        · have hfib : ∑ j ∈ range m, ∑ e ∈ M.filter (fun e => g e = j), (#e : ℝ) =
              ∑ e ∈ M, (#e : ℝ) :=
            sum_fiberwise_of_maps_to (fun e he => mem_range.2 (hlt e he)) _
          have hlow : (m : ℝ) * (A / 2) ≤
              ∑ j ∈ range m, ∑ e ∈ M.filter (fun e => g e = j), (#e : ℝ) := by
            have := card_nsmul_le_sum (range m)
              (fun j => ∑ e ∈ M.filter (fun e => g e = j), (#e : ℝ)) (A / 2) fun j hj => by
                have := hfit j (mem_range.1 hj)
                linarith
            rwa [nsmul_eq_mul, card_range] at this
          linarith

private lemma nat_lex_eq {a b i j B : ℕ} (hi : i < B) (hj : j < B) (h : a * B + i = b * B + j) :
    a = b ∧ i = j := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    have : (a + 1) * B ≤ b * B := Nat.mul_le_mul_right _ hab
    nlinarith
  · exact ⟨rfl, by omega⟩
  · exfalso
    have : (b + 1) * B ≤ a * B := Nat.mul_le_mul_right _ hab
    nlinarith

/-- **Bounded colouring from an edge colouring.** Let $\alpha > 0$, let $r \ge 1$ be an integer, and
let $H$ be a linear hypergraph (any two distinct edges share at most one vertex) on a finite set of
$n$ vertices all of whose edges have at least $r + 1$ vertices. If $H$ has a proper edge colouring
with $k$ colours, then $H$ has an $\alpha$-bounded proper edge colouring $c$ with natural-number
colours that uses at most $k + 2n/(\alpha^2 r)$ colours on $H$.

Here an edge colouring $c$ is proper if distinct intersecting edges get distinct colours,
and $\alpha$-bounded if every colour is assigned to at most one edge of $H$ or the edges of $H$
of that colour together cover at most $\alpha n$ vertices.

This is part (ii) of Proposition 6.8 of Kang, Kelly, Kühn, Methuku and Osthus, which states it
with $k = \chi'(H)$; here neither $\alpha < 1$ nor $n \ge 1$ is assumed.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.8 (ii). -/
theorem exists_isBoundedColoring_of_edgeColorable [Fintype V] {H : Finset (Finset V)}
    (hH : IsLinear H) {r : ℕ} (hr : 1 ≤ r) (hsize : ∀ e ∈ H, r + 1 ≤ #e) {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : EdgeColorable H k) :
    ∃ c : Finset V → ℕ, IsProperEdgeColoring H c ∧ IsBoundedColoring H c α ∧
      ((H.image c).card : ℝ) ≤ k + 2 * Fintype.card V / (α ^ 2 * r) := by
  obtain ⟨c, hc⟩ := hk
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn
  · have hHe : H = ∅ := eq_empty_of_forall_notMem fun e he => by
      have h1 := hsize e he
      have h2 := card_le_univ e
      omega
    subst hHe
    refine ⟨fun _ => 0, fun e he => absurd he (notMem_empty e), fun i => Or.inl ?_, ?_⟩
    · simp [colorClass]
    · simp only [image_empty, card_empty, Nat.cast_zero]
      positivity
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hA : 0 < α * n := mul_pos hα hnR
  set C' := (univ : Finset (Fin k)).filter
    (fun i => α * n < #((colorClass H c i).biUnion id)) with hC'_def
  have hC' : (#C' : ℝ) ≤ n / (α * r) :=
    card_le_of_pairwiseDisjoint_matchings hH hr hsize hα hn C' (colorClass H c)
      (fun i _ => ⟨filter_subset _ _, IsProperEdgeColoring.pairwiseDisjoint_colorClass hc i⟩)
      (pairwiseDisjoint_colorClass H c _)
      (fun i hi => (mem_filter.1 hi).2.le)
  have hb : ∀ i : Fin k, ∃ (m : ℕ) (g : Finset V → ℕ), (∀ e ∈ colorClass H c i, g e < m) ∧
      (∀ j, #((colorClass H c i).filter fun e => g e = j) ≤ 1 ∨
        ∑ e ∈ (colorClass H c i).filter (fun e => g e = j), (#e : ℝ) ≤ α * n) ∧
      ((m : ℝ) - 1) * (α * n / 2) ≤ ∑ e ∈ colorClass H c i, (#e : ℝ) :=
    fun i => exists_bins _ hA
  choose m g hglt hgcls hgbd using hb
  have hmle : ∀ i, (m i : ℝ) ≤ 1 + 2 / α := by
    intro i
    have h1 := hgbd i
    have h2 : ∑ e ∈ colorClass H c i, (#e : ℝ) ≤ n := by
      have : (#((colorClass H c i).biUnion id) : ℝ) = ∑ e ∈ colorClass H c i, (#e : ℝ) := by
        rw [card_biUnion (IsProperEdgeColoring.pairwiseDisjoint_colorClass hc i)]
        push_cast
        rfl
      rw [← this, hn_def]
      exact_mod_cast card_le_univ _
    have h3 : ((m i : ℝ) - 1) * (α * n / 2) ≤ n := h1.trans h2
    have h4 : (m i : ℝ) - 1 ≤ 2 / α := by
      rw [le_div_iff₀ hα]
      nlinarith
    linarith
  set Bd := ⌊1 + 2 / α⌋₊ with hBd_def
  have hgB : ∀ i, ∀ e ∈ colorClass H c i, g i e < Bd := fun i e he =>
    lt_of_lt_of_le (hglt i e he) (Nat.le_floor (hmle i))
  let c' : Finset V → ℕ := fun e => if c e ∈ C' then k + (c e : ℕ) * Bd + g (c e) e else c e
  have hc'in : ∀ e, c e ∈ C' → c' e = k + (c e : ℕ) * Bd + g (c e) e := fun e h => by
    simp [c', h]
  have hc'out : ∀ e, c e ∉ C' → c' e = c e := fun e h => by simp [c', h]
  have hgmem : ∀ e ∈ H, g (c e) e < Bd := fun e he => hgB (c e) e (mem_colorClass.2 ⟨he, rfl⟩)
  refine ⟨c', ?_, ?_, ?_⟩
  · intro e he f hf hne hint heq
    have hcef := hc e he f hf hne hint
    by_cases h1 : c e ∈ C' <;> by_cases h2 : c f ∈ C'
    · rw [hc'in e h1, hc'in f h2] at heq
      have := nat_lex_eq (a := (c e : ℕ)) (b := (c f : ℕ)) (hgmem e he) (hgmem f hf) (by omega)
      exact hcef (Fin.ext this.1)
    · rw [hc'in e h1, hc'out f h2] at heq
      have := (c f).isLt
      omega
    · rw [hc'out e h1, hc'in f h2] at heq
      have := (c e).isLt
      omega
    · rw [hc'out e h1, hc'out f h2] at heq
      exact hcef (Fin.ext heq)
  · intro y
    rcases (colorClass H c' y).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · left
      rw [hemp, card_empty]
      exact zero_le_one
    rw [mem_colorClass] at he₀
    by_cases h0 : c e₀ ∈ C'
    · have hsub : colorClass H c' y ⊆
          (colorClass H c (c e₀)).filter fun e => g (c e₀) e = g (c e₀) e₀ := by
        intro e he
        rw [mem_colorClass] at he
        have hce : c e ∈ C' := by
          by_contra h
          have h1 := he.2
          rw [hc'out e h, ← he₀.2, hc'in e₀ h0] at h1
          have := (c e).isLt
          omega
        have h1 := he.2
        rw [← he₀.2, hc'in e hce, hc'in e₀ h0] at h1
        have := nat_lex_eq (a := (c e : ℕ)) (b := (c e₀ : ℕ)) (hgmem e he.1) (hgmem e₀ he₀.1)
          (by omega)
        have hceq : c e = c e₀ := Fin.ext this.1
        refine mem_filter.2 ⟨mem_colorClass.2 ⟨he.1, hceq⟩, ?_⟩
        have h2 := this.2
        rw [hceq] at h2
        exact h2
      rcases hgcls (c e₀) (g (c e₀) e₀) with h | h
      · exact Or.inl ((card_le_card hsub).trans h)
      · right
        calc (#((colorClass H c' y).biUnion id) : ℝ) ≤ ∑ e ∈ colorClass H c' y, (#e : ℝ) := by
              exact_mod_cast card_biUnion_le
          _ ≤ ∑ e ∈ (colorClass H c (c e₀)).filter (fun e => g (c e₀) e = g (c e₀) e₀),
                (#e : ℝ) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
          _ ≤ α * n := h
    · right
      have hsub : colorClass H c' y ⊆ colorClass H c (c e₀) := by
        intro e he
        rw [mem_colorClass] at he ⊢
        refine ⟨he.1, ?_⟩
        have h1 := he.2
        rw [← he₀.2, hc'out e₀ h0] at h1
        by_cases hce : c e ∈ C'
        · rw [hc'in e hce] at h1
          have := (c e₀).isLt
          omega
        · rw [hc'out e hce] at h1
          exact Fin.ext h1
      have h1 : ¬ α * n < #((colorClass H c (c e₀)).biUnion id) := fun h =>
        h0 (mem_filter.2 ⟨mem_univ _, h⟩)
      calc (#((colorClass H c' y).biUnion id) : ℝ) ≤ #((colorClass H c (c e₀)).biUnion id) := by
            exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left _ hsub)
        _ ≤ α * n := not_lt.1 h1
  · have hsub : H.image c' ⊆ ((univ \ C').image fun i : Fin k => (i : ℕ)) ∪
        C'.biUnion fun i => (range (m i)).image fun j => k + (i : ℕ) * Bd + j := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.1 hy
      by_cases h : c e ∈ C'
      · refine mem_union_right _ (mem_biUnion.2 ⟨c e, h, mem_image.2 ⟨g (c e) e,
          mem_range.2 (hglt (c e) e (mem_colorClass.2 ⟨he, rfl⟩)), (hc'in e h).symm⟩⟩)
      · exact mem_union_left _ (mem_image.2 ⟨c e, mem_sdiff.2 ⟨mem_univ _, h⟩, (hc'out e h).symm⟩)
    have hcard : #(H.image c') ≤ (k - #C') + ∑ i ∈ C', m i := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      · refine card_image_le.trans ?_
        rw [card_univ_sdiff, Fintype.card_fin]
      · refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
        exact card_image_le.trans (card_range _).le
    have hCk : #C' ≤ k := (card_le_univ C').trans (Fintype.card_fin k).le
    have hcardR : (#(H.image c') : ℝ) ≤ (k - #C' : ℝ) + ∑ i ∈ C', (m i : ℝ) := by
      have := Nat.cast_le (α := ℝ) |>.2 hcard
      push_cast [Nat.cast_sub hCk] at this
      exact this
    have hsumm : ∑ i ∈ C', (m i : ℝ) ≤ #C' * (1 + 2 / α) := by
      have := sum_le_card_nsmul C' (fun i => (m i : ℝ)) (1 + 2 / α) fun i _ => hmle i
      rwa [nsmul_eq_mul] at this
    have hfin : (#C' : ℝ) * (2 / α) ≤ 2 * n / (α ^ 2 * r) := by
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      calc (#C' : ℝ) * (2 / α) ≤ n / (α * r) * (2 / α) :=
            mul_le_mul_of_nonneg_right hC' (by positivity)
        _ = 2 * n / (α ^ 2 * r) := by
            field_simp
    nlinarith

/-- **Proposition 6.8 for a nonempty vertex set.** Let $\alpha > 0$, let $r \ge 1$ be an integer,
and let $H$ be a linear hypergraph (any two distinct edges share at most one vertex) on a finite set
of $n \ge 1$ vertices all of whose edges have at least $r + 1$ vertices.

(i) If $M_1, \dots, M_t$ are matchings of $H$ (sets of pairwise disjoint edges of $H$) that are
pairwise edge-disjoint ($M_i \cap M_j = \emptyset$ for $i \ne j$) and each cover at least
$\alpha n$ vertices, then $t \le n/(\alpha r)$.

(ii) If $\alpha < 1$ and $H$ has a proper edge colouring with $k$ colours, then $H$ has an
$\alpha$-bounded proper edge colouring $c$ with natural-number colours that uses at most
$k + 2n/(\alpha^2 r)$ colours on $H$.

Here an edge colouring $c$ is proper if distinct intersecting edges get distinct colours, and
$\alpha$-bounded if every colour is assigned to at most one edge of $H$ or the edges of $H$ of that
colour together cover at most $\alpha n$ vertices. The paper states (ii) with $k = \chi'(H)$. The
hypothesis $n \ge 1$ is needed: for $n = 0$, part (i) fails with $t = 1$ and $M_1 = \emptyset$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.8. -/
theorem prop_6_8_of_pos : ∀ α : ℝ, 0 < α → ∀ r : ℕ, 1 ≤ r →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    0 < Fintype.card V → (∀ e ∈ H, r + 1 ≤ e.card) →
    (∀ (t : ℕ) (M : Fin t → Finset (Finset V)),
        (∀ i, M i ⊆ H ∧ (M i : Set (Finset V)).PairwiseDisjoint id) →
        Pairwise (fun i j => Disjoint (M i) (M j)) →
        (∀ i, α * Fintype.card V ≤ (((M i).biUnion id).card : ℝ)) →
        (t : ℝ) ≤ Fintype.card V / (α * r)) ∧
    (α < 1 → ∀ k : ℕ, EdgeColorable H k →
      ∃ c : Finset V → ℕ, IsProperEdgeColoring H c ∧ IsBoundedColoring H c α ∧
        ((H.image c).card : ℝ) ≤ k + 2 * Fintype.card V / (α ^ 2 * r)) := by
  intro α hα r hr V _ _ H hH hn hsize
  refine ⟨fun t M hM hdisj hcov => ?_, fun _ k hk =>
    exists_isBoundedColoring_of_edgeColorable hH hr hsize hα hk⟩
  have := card_le_of_pairwiseDisjoint_matchings hH hr hsize hα hn (univ : Finset (Fin t)) M
    (fun i _ => hM i) (fun i _ j _ hij => hdisj hij) (fun i _ => hcov i)
  rwa [card_univ, Fintype.card_fin] at this

/-- **Proposition 6.8 (bounded colourings).** Let $\alpha > 0$, let $r \ge 1$ be an integer, and let
$H$ be a linear hypergraph (any two distinct edges share at most one vertex) on a finite set of $n
\ge 1$ vertices all of whose edges have at least $r + 1$ vertices.

(i) If $M_1, \dots, M_t$ are matchings of $H$ (sets of pairwise disjoint edges of $H$) that are
pairwise edge-disjoint ($M_i \cap M_j = \emptyset$ for $i \ne j$) and each cover at least
$\alpha n$ vertices, then $t \le n/(\alpha r)$.

(ii) If $\alpha < 1$ and $H$ has a proper edge colouring with $k$ colours, then $H$ has an
$\alpha$-bounded proper edge colouring $c$ with natural-number colours that uses at most
$k + 2n/(\alpha^2 r)$ colours on $H$.

Here an edge colouring $c$ is proper if distinct intersecting edges get distinct colours, and
$\alpha$-bounded if every colour is assigned to at most one edge of $H$ or the edges of $H$ of that
colour together cover at most $\alpha n$ vertices. The paper states (ii) with $k = \chi'(H)$. The
hypothesis $n \ge 1$ is needed: for $n = 0$, part (i) fails with $t = 1$ and $M_1 = \emptyset$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Proposition 6.8. -/
theorem prop_6_8 : Prop68Statement := prop_6_8_of_pos

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
