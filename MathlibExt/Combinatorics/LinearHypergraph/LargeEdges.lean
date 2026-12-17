/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges.Useful
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Prod

/-!
# Colouring FPP-extremal and larger edges

Section 5 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 proves the Erdős–Faber–Lovász
bound for linear hypergraphs all of whose edges are FPP-extremal or larger:

**Lemma 5.1.** Let `0 < 1/n₀ ≪ δ ≪ 1` and `n ≥ n₀`. If `H` is an `n`-vertex linear hypergraph
in which every edge `e` satisfies `|e| ≥ (1 - δ) √n`, then `H` admits a proper edge colouring with
`n` colours in which each colour is assigned to at most two edges.

Since the hypothesis only weakens as `δ` grows, proving it for all sufficiently small `δ > 0` is
the same as proving it for some `δ > 0`; we prove the statement with `δ = 1/1000` and
`n₀ = 10¹⁴`.

## Proof outline

Let `k` be the positive integer with `(k - 1)² + k + 1 ≤ n ≤ k² + k + 1`, and split `H` into the
edges `A⁻` of size less than `k`, the edges `A⁺` of size exactly `k`, and the rest. Counting pairs
of vertices bounds `t = |H| - n`. By `exists_coloring_of_clique_pairs` it suffices to find `t`
useful pairs inside every large clique of the line graph; these come from Proposition 5.5
(`IsLinear.card_commonNeighbors_add_two_le`), in three cases: few edges in `A⁻` (pairs from
`A⁻ ∪ A⁺`), `t` small compared with `|A⁻|` (pairs from `A⁻`), and otherwise (pairs from `A⁺`
meeting at a vertex in few edges of `A⁻`, found by averaging).

## Main results

* `exists_coloring_of_forall_sqrt_le_card`: Lemma 5.1 of the paper.
* `edgeColorable_of_forall_sqrt_le_card`: in particular such hypergraphs are `n`-edge-colourable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

open Finset

universe u

variable {V : Type*} [DecidableEq V]

section Arithmetic

private lemma exists_nat_sq_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ k, 1 ≤ k ∧ k * k + 2 ≤ n + k ∧ n ≤ k * k + k + 1 := by
  classical
  have hex : ∃ k, n ≤ k * k + k + 1 := ⟨n, by nlinarith⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    have h0 : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h0] at this
    omega
  · have hk0 : 1 ≤ Nat.find hex := by
      by_contra h
      have h0 : Nat.find hex = 0 := by omega
      have := Nat.find_spec hex
      rw [h0] at this
      omega
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    generalize Nat.find hex = k at hk0 hmin ⊢
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, not_le] at hmin
    nlinarith

private lemma vol_aux (n N Y : ℕ) (hn : 1 ≤ n)
    (h : N * (1000 * (n - 1)) ≤ 1000 * (n * n - n) + Y) : (n - 1) * (1000 * (N - n)) ≤ Y := by
  rcases le_or_gt N n with hN | hN
  · simp [Nat.sub_eq_zero_of_le hN]
  · zify [hn, Nat.le_mul_self n, hN.le] at h ⊢
    nlinarith

private lemma arith_kt (n k t am ap : ℤ) (hk : 10 ^ 6 ≤ k) (ht : 100 ≤ t)
    (hn₁ : k * k + 2 ≤ n + k) (hn₂ : n ≤ k * k + k + 1) (ham : am ≤ 4 * t + 1)
    (h : (n - 1) * (1000 * t) ≤ 2 * (n - 1) * am + 2000 * k * ap) : k * t ≤ 3 * ap := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (n - 1) * am ≤ (n - 1) * (4 * t + 1) :=
    mul_le_mul_of_nonneg_left ham (by nlinarith)
  have h3 : 2000 * k * (3 * ap) < 2000 * k * (k * t) :=
    mul_lt_mul_of_pos_left hc (by positivity)
  have h4 : (k * k - k + 1) * t ≤ (n - 1) * t :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : 100 * (k * k) ≤ t * (k * k) := mul_le_mul_of_nonneg_right ht (by positivity)
  have h6 : 10 ^ 6 * (k * t) ≤ k * (k * t) := mul_le_mul_of_nonneg_right hk (by positivity)
  have h7 : k ≤ k * k := by nlinarith
  nlinarith

private lemma arith_final (n k t ap as s S : ℤ) (hk : 10 ^ 6 ≤ k) (ht : 100 ≤ t)
    (hn : n ≤ k * k + k + 1) (A1 : k * t ≤ 3 * ap) (A2 : 100 * as ≤ (k + 3) * (4 * t + 1))
    (A3 : ap < s + 4 * t + as) (A5 : 3 * k * s ≤ 4 * S) : n < S := by
  have s1 : 1000 * t ≤ 3 * ap := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1000 : ℤ) ≤ k by linarith)
      (show (0 : ℤ) ≤ t by linarith)]
  have s2 : 100 * k ≤ 3 * ap := by
    nlinarith [mul_le_mul_of_nonneg_left ht (show (0 : ℤ) ≤ k by linarith)]
  have s3 : 100 * as ≤ 12 * ap + k + 12 * t + 3 := by nlinarith
  have s6 : 8 * ap ≤ 10 * s := by linarith
  have s7 : 3 * k * (8 * ap) ≤ 3 * k * (10 * s) :=
    mul_le_mul_of_nonneg_left s6 (by linarith)
  have s8 : k * (100 * k) ≤ k * (3 * ap) := mul_le_mul_of_nonneg_left s2 (by linarith)
  nlinarith

end Arithmetic

omit [DecidableEq V] in
private lemma card_mul_le_sum_add_sum (H : Finset (Finset V)) (a : ℕ) (W D : Finset V → ℕ)
    (h : ∀ g ∈ H, a ≤ W g + D g) : #H * a ≤ ∑ g ∈ H, W g + ∑ g ∈ H, D g := by
  rw [← sum_add_distrib, ← sum_const_nat (s := H) (f := fun _ => a) fun _ _ => rfl]
  exact sum_le_sum h

omit [DecidableEq V] in
private lemma sum_ite_const (H : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p]
    (c : ℕ) : ∑ g ∈ H, (if p g then c else 0) = #(H.filter p) * c := by
  rw [← sum_filter, sum_const_nat fun _ _ => rfl]

variable [Fintype V]

/-- Pairs counting in a linear hypergraph, in the form used here:
$\sum_{e \in H} (|e|^2 - |e|) \le n^2 - n$, where $n = |V|$. -/
private lemma IsLinear.sum_card_mul_self_sub_le' {H : Finset (Finset V)} (hH : IsLinear H) :
    ∑ g ∈ H, (#g * #g - #g) ≤ Fintype.card V * Fintype.card V - Fintype.card V := by
  have hdisj : (H : Set (Finset V)).PairwiseDisjoint fun g => g.offDiag := by
    intro g hg g' hg' hne
    rw [Function.onFun, disjoint_left]
    rintro ⟨a, b⟩ hab hab'
    rw [mem_offDiag] at hab hab'
    exact hab.2.2 (hH.eq_of_mem_inter hg hg' hne hab.1 hab'.1 hab.2.1 hab'.2.1)
  calc ∑ g ∈ H, (#g * #g - #g) = ∑ g ∈ H, #g.offDiag :=
        sum_congr rfl fun g _ => (offDiag_card (s := g)).symm
    _ = #(H.biUnion fun g => g.offDiag) := (card_biUnion hdisj).symm
    _ ≤ #(univ : Finset V).offDiag := card_le_card (biUnion_subset.2 fun g _ =>
        offDiag_mono (subset_univ g))
    _ = Fintype.card V * Fintype.card V - Fintype.card V := by rw [offDiag_card, card_univ]

/-- **Colouring FPP-extremal and larger edges, explicit constants**
(Kang–Kelly–Kühn–Methuku–Osthus, Lemma 5.1). Let $V$ be a finite vertex set with
$n = |V| \ge 10^{14}$, and let $H$ be a linear hypergraph on $V$ in which every edge $e$ satisfies
$|e| \ge (1 - 1/1000)\sqrt{n}$. Then $H$ admits a proper edge colouring with colours in
$[n] = \{0, \dots, n-1\}$ in which every colour is used on at most two edges of $H$.

The paper assumes $0 < 1/n_0 \ll \delta \ll 1$ and $|e| \ge (1 - \delta)\sqrt{n}$ for $n \ge n_0$;
this version fixes $\delta = 1/1000$ and $n_0 = 10^{14}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 5.1)][kang2023efl]. -/
theorem exists_coloring_of_forall_sqrt_le_card_aux {n : ℕ} (hn : 10 ^ 14 ≤ n)
    (hcard : Fintype.card V = n) {H : Finset (Finset V)} (hH : IsLinear H)
    (hsize : ∀ e ∈ H, (1 - 1 / 1000 : ℝ) * Real.sqrt n ≤ #e) :
    ∃ c : Finset V → Fin n, IsProperEdgeColoring H c ∧
      ∀ i : Fin n, #(H.filter fun e => c e = i) ≤ 2 := by
  classical
  obtain ⟨k, hk0, hk2, hk1⟩ := exists_nat_sq_le n (by omega)
  have hk : 10 ^ 6 ≤ k := by
    by_contra h
    rw [not_le] at h
    have : k ≤ 999999 := by omega
    nlinarith
  -- Consequences of the lower bound on edge sizes.
  set r := Real.sqrt (n : ℝ) with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r * r = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hnR : (10 : ℝ) ^ 14 ≤ n := by exact_mod_cast hn
  have hrbig : (10 : ℝ) ^ 6 ≤ r := by nlinarith
  have hk2R : (k : ℝ) * k + 2 ≤ n + k := by exact_mod_cast hk2
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hrk : (k : ℝ) - 1 ≤ r := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_self_lt_mul_self hr0 h]
  have hmin : ∀ g ∈ H, 999 * k ≤ 1000 * #g + 999 := fun g hg => by
    have h := hsize g hg
    have : (999 : ℝ) * k ≤ 1000 * #g + 999 := by linarith
    exact_mod_cast this
  have hvol : ∀ g ∈ H, 998 * (n - 1) ≤ 1000 * (#g * #g - #g) := fun g hg => by
    have h := hsize g hg
    have hx : (998 : ℝ) * (n - 1) ≤ 1000 * ((#g : ℝ) * #g - #g) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h)
        (show (0 : ℝ) ≤ (#g : ℝ) + (1 - 1 / 1000) * r - 1 by nlinarith),
        mul_nonneg hr0 (show (0 : ℝ) ≤ r / 1000 - 999 by linarith)]
    have h1 : 1 ≤ n := by omega
    have h2 : #g ≤ #g * #g := Nat.le_mul_self _
    have : ((998 * (n - 1) : ℕ) : ℝ) ≤ ((1000 * (#g * #g - #g) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      linarith
    exact_mod_cast this
  have hbig : ∀ x : ℕ, k < x → n - 1 ≤ x * x - x := fun x hx => by
    have h1 : (k + 1) * k ≤ x * (x - 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_sub_one] at h1
    have h2 : (k + 1) * k = k * k + k := by ring
    generalize x * x - x = W at h1 ⊢
    generalize (k + 1) * k = Q at h1 h2
    generalize k * k = K at h2 hk1
    omega
  have hkk : k ≤ k * k := Nat.le_mul_self k
  -- Pairs counting.
  have hpairs := hH.sum_card_mul_self_sub_le'
  rw [hcard] at hpairs
  set A := H.filter fun g => #g ≤ k with hA_def
  set Am := H.filter fun g => #g < k with hAm_def
  set Ap := H.filter fun g => #g = k with hAp_def
  have hvolA : 1000 * (#H - n) ≤ 2 * #A := by
    have h := card_mul_le_sum_add_sum H (1000 * (n - 1)) (fun g => 1000 * (#g * #g - #g))
      (fun g => if #g ≤ k then 2 * (n - 1) else 0) fun g hg => by
        by_cases hgk : #g ≤ k
        · simp only [hgk, ↓reduceIte]; have := hvol g hg; omega
        · simp only [hgk, ↓reduceIte]; have := hbig #g (by omega); omega
    rw [← mul_sum, sum_ite_const] at h
    have h' := vol_aux n #H (#A * (2 * (n - 1))) (by omega) (h.trans (by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hpairs) _))
    rw [show #A * (2 * (n - 1)) = (n - 1) * (2 * #A) by ring] at h'
    exact Nat.le_of_mul_le_mul_left h' (by omega)
  refine exists_coloring_of_clique_pairs (by omega) H fun R hRH hclique hRcard => ?_
  set t := #H - n with ht_def
  have hHR : #(H \ R) < 2 * t := by
    rw [card_sdiff_of_subset hRH]
    have := card_le_card hRH
    omega
  -- `F ⊆ H` has `#F < #(F ∩ R) + 2t`.
  have hpart : ∀ F ⊆ H, #F < #(F.filter fun g => g ∈ R) + 2 * t := fun F hF => by
    have h1 : #F ≤ #(F.filter fun g => g ∈ R) + #(F.filter fun g => g ∉ R) :=
      (card_filter_add_card_filter_not _).ge
    have h2 : #(F.filter fun g => g ∉ R) ≤ #(H \ R) := card_le_card fun g hg => by
      rw [mem_filter] at hg
      exact mem_sdiff.2 ⟨hF hg.1, hg.2⟩
    omega
  have huseful := fun {e f : Finset V} (he : e ∈ H) (hf : f ∈ H) (hef : e ≠ f) (hek : #e ≤ k)
      (hfk : #f ≤ k) {w : V} (hwe : w ∈ e) (hwf : w ∈ f)
      (hsmall : #e < k ∨ #f < k ∨ #(H.filter fun g => w ∈ g ∧ #g < k) ≤ 400) =>
    hH.card_commonNeighbors_add_two_le hcard (by omega) hk2 hk1 hmin he hf hef hek hfk hwe hwf
      hsmall
  -- Output pairs from a subset `S₀` of `R`.
  have hout : ∀ S₀ ⊆ R, (∀ S ⊆ S₀, #S₀ < #S + 2 * t →
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ #(commonNeighbors H u v) + 2 ≤ n) →
      ∃ x y : Fin t → Finset V, (∀ i, x i ∈ R) ∧ (∀ i, y i ∈ R) ∧ Function.Injective x ∧
        Function.Injective y ∧ (∀ i j, x i ≠ y j) ∧
        ∀ i, #(commonNeighbors H (x i) (y i)) + 2 ≤ n := fun S₀ hS₀ h => by
    obtain ⟨x, y, hx, hy, hxi, hyi, hxy, hP⟩ := exists_pairs_of_forall _ S₀ t h
    exact ⟨x, y, fun i => hS₀ (hx i), fun i => hS₀ (hy i), hxi, hyi, hxy, hP⟩
  by_cases hI : #Am ≤ 400
  · -- Case 1: few edges of size less than `k`.
    refine hout (A.filter fun g => g ∈ R) (fun g hg => (mem_filter.1 hg).2) fun S hS hlt => ?_
    have hA := hpart A (filter_subset _ _)
    have hSS := card_le_card hS
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < #S by omega)
    have hu' := mem_filter.1 (hS hu)
    have hv' := mem_filter.1 (hS hv)
    obtain ⟨w, hw⟩ := hclique u hu'.2 v hv'.2 huv
    rw [mem_inter] at hw
    refine ⟨u, hu, v, hv, huv, huseful (hRH hu'.2) (hRH hv'.2) huv (mem_filter.1 hu'.1).2
      (mem_filter.1 hv'.1).2 hw.1 hw.2 (Or.inr (Or.inr ((card_le_card fun g hg => ?_).trans hI)))⟩
    rw [mem_filter] at hg ⊢
    exact ⟨hg.1, hg.2.2⟩
  by_cases hII : 4 * t + 2 ≤ #Am
  · -- Case 2: `t` is small compared with the number of edges of size less than `k`.
    refine hout (Am.filter fun g => g ∈ R) (fun g hg => (mem_filter.1 hg).2) fun S hS hlt => ?_
    have hA := hpart Am (filter_subset _ _)
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < #S by omega)
    have hu' := mem_filter.1 (hS hu)
    have hv' := mem_filter.1 (hS hv)
    obtain ⟨w, hw⟩ := hclique u hu'.2 v hv'.2 huv
    rw [mem_inter] at hw
    have hus := (mem_filter.1 hu'.1).2
    exact ⟨u, hu, v, hv, huv, huseful (hRH hu'.2) (hRH hv'.2) huv hus.le
      (mem_filter.1 hv'.1).2.le hw.1 hw.2 (Or.inl hus)⟩
  -- Case 3: pairs of edges of size `k` through a vertex in few edges of size less than `k`.
  rw [not_le] at hI hII
  have ht100 : 100 ≤ t := by omega
  have hHt : #H = n + t := by omega
  have hvol3 : (n - 1) * (1000 * t) ≤ 2 * (n - 1) * #Am + 2000 * k * #Ap := by
    have h := card_mul_le_sum_add_sum H (1000 * (n - 1)) (fun g => 1000 * (#g * #g - #g))
      (fun g => (if #g < k then 2 * (n - 1) else 0) + (if #g = k then 2000 * k else 0))
      fun g hg => by
        by_cases hgk : #g < k
        · simp only [hgk, show #g ≠ k by omega, ↓reduceIte]
          have := hvol g hg; omega
        by_cases hgk' : #g = k
        · simp only [hgk', ↓reduceIte, lt_irrefl]
          generalize k * k = K at hkk hk1 ⊢
          omega
        · simp only [hgk, hgk', ↓reduceIte]; have := hbig #g (by omega); omega
    rw [← mul_sum, sum_add_distrib, sum_ite_const, sum_ite_const] at h
    have h' := vol_aux n #H (#Am * (2 * (n - 1)) + #Ap * (2000 * k)) (by omega) (h.trans (by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 1000 hpairs) _))
    calc (n - 1) * (1000 * t) ≤ #Am * (2 * (n - 1)) + #Ap * (2000 * k) := h'
      _ = 2 * (n - 1) * #Am + 2000 * k * #Ap := by ring
  have hA1 : k * t ≤ 3 * #Ap := by
    have h1 : (((n - 1) * (1000 * t) : ℕ) : ℤ) ≤ ((2 * (n - 1) * #Am + 2000 * k * #Ap : ℕ) : ℤ) :=
      by exact_mod_cast hvol3
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h1
    have := arith_kt n k t #Am #Ap (by exact_mod_cast hk) (by exact_mod_cast ht100)
      (by exact_mod_cast hk2) (by exact_mod_cast hk1) (by exact_mod_cast (show #Am ≤ 4 * t + 1 by
        omega)) h1
    exact_mod_cast this
  -- Bad vertices lie in at least 400 edges of size less than `k`.
  set Vbad := (univ : Finset V).filter fun x => 400 ≤ #(Am.filter fun g => x ∈ g) with hVbad_def
  have hdc : ∀ (s : Finset (Finset V)) (T : Finset V),
      ∑ x ∈ T, #(s.filter fun g => x ∈ g) = ∑ g ∈ s, #(g ∩ T) := fun s T => by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := T)
      (r := fun g x => x ∈ g)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [← this]
    refine sum_congr rfl fun g _ => ?_
    rw [filter_mem_eq_inter, inter_comm]
  have hVbad : 400 * #Vbad ≤ k * #Am := by
    have h1 := card_nsmul_le_sum Vbad (fun x => #(Am.filter fun g => x ∈ g)) 400
      fun x hx => (mem_filter.1 hx).2
    have h2 : ∑ x ∈ Vbad, #(Am.filter fun g => x ∈ g) ≤
        ∑ x ∈ (univ : Finset V), #(Am.filter fun g => x ∈ g) :=
      sum_le_sum_of_subset (filter_subset _ _)
    rw [hdc Am univ] at h2
    have h3 : ∑ g ∈ Am, #(g ∩ univ) ≤ ∑ g ∈ Am, k := sum_le_sum fun g hg => by
      rw [inter_univ]; exact (mem_filter.1 hg).2.le
    rw [sum_const_nat fun _ _ => rfl] at h3
    simp only [smul_eq_mul] at h1
    calc 400 * #Vbad = #Vbad * 400 := by ring
      _ ≤ #Am * k := h1.trans (h2.trans h3)
      _ = k * #Am := by ring
  -- Edges of size `k` through one vertex.
  have hdeg : ∀ x, #(Ap.filter fun g => x ∈ g) ≤ k + 3 := fun x => by
    have hG : Ap.filter (fun g => x ∈ g) ⊆ H := (filter_subset _ _).trans (filter_subset _ _)
    have hstar := hH.sum_card_sub_one_le_of_forall_mem hG (fun g hg => (mem_filter.1 hg).2)
      (univ.erase x) fun g _ => erase_subset_erase x (subset_univ g)
    rw [card_erase_of_mem (mem_univ x), card_univ, hcard,
      sum_const_nat (m := k - 1) fun g hg => by rw [(mem_filter.1 (mem_filter.1 hg).1).2]]
      at hstar
    by_contra hc
    rw [not_le] at hc
    have h1 : (k + 4) * (k - 1) ≤ n - 1 :=
      (Nat.mul_le_mul_right (k - 1) (show k + 4 ≤ _ by omega)).trans hstar
    zify [show 1 ≤ k by omega, show 1 ≤ n by omega] at h1
    have hk1' : (n : ℤ) ≤ k * k + k + 1 := by exact_mod_cast hk1
    have hk' : (10 : ℤ) ^ 6 ≤ k := by exact_mod_cast hk
    nlinarith
  set Astar := Ap.filter fun g => k ≤ 4 * #(g ∩ Vbad) with hAstar_def
  have hAstar : k * #Astar ≤ 4 * (k + 3) * #Vbad := by
    have h1 := card_nsmul_le_sum Astar (fun g => 4 * #(g ∩ Vbad)) k
      fun g hg => (mem_filter.1 hg).2
    have h2 : ∑ g ∈ Astar, 4 * #(g ∩ Vbad) ≤ ∑ g ∈ Ap, 4 * #(g ∩ Vbad) :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h2' : ∑ g ∈ Ap, 4 * #(g ∩ Vbad) = 4 * ∑ x ∈ Vbad, #(Ap.filter fun g => x ∈ g) := by
      rw [← mul_sum, hdc]
    rw [h2'] at h2
    have h3 : ∑ x ∈ Vbad, #(Ap.filter fun g => x ∈ g) ≤ ∑ x ∈ Vbad, (k + 3) :=
      sum_le_sum fun x _ => hdeg x
    rw [sum_const_nat fun _ _ => rfl] at h3
    simp only [smul_eq_mul] at h1
    calc k * #Astar = #Astar * k := by ring
      _ ≤ 4 * (#Vbad * (k + 3)) := h1.trans (h2.trans (Nat.mul_le_mul_left 4 h3))
      _ = 4 * (k + 3) * #Vbad := by ring
  have hA2 : 100 * #Astar ≤ (k + 3) * (4 * t + 1) := by
    have h1 : k * (100 * #Astar) ≤ k * ((k + 3) * #Am) := by
      calc k * (100 * #Astar) = 100 * (k * #Astar) := by ring
        _ ≤ 100 * (4 * (k + 3) * #Vbad) := Nat.mul_le_mul_left 100 hAstar
        _ = (k + 3) * (400 * #Vbad) := by ring
        _ ≤ (k + 3) * (k * #Am) := Nat.mul_le_mul_left _ hVbad
        _ = k * ((k + 3) * #Am) := by ring
    exact (Nat.le_of_mul_le_mul_left h1 (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
  refine hout (R.filter fun g => #g = k ∧ g ∉ Astar) (filter_subset _ _) fun S hS hlt => ?_
  -- Every edge of `S` has more than `3k/4` vertices outside `Vbad`.
  have hSprop : ∀ g ∈ S, g ∈ H ∧ #g = k ∧ 3 * k ≤ 4 * #(g \ Vbad) := fun g hg => by
    have hg' := mem_filter.1 (hS hg)
    have hgH := hRH hg'.1
    have hgAp : g ∈ Ap := mem_filter.2 ⟨hgH, hg'.2.1⟩
    have hlt' : 4 * #(g ∩ Vbad) < k := by
      by_contra h
      exact hg'.2.2 (mem_filter.2 ⟨hgAp, not_lt.1 h⟩)
    have := card_sdiff_add_card_inter g Vbad
    exact ⟨hgH, hg'.2.1, by omega⟩
  have hScard : #Ap < #S + 4 * t + #Astar := by
    have h1 : #Ap ≤ #(R.filter fun g => #g = k ∧ g ∉ Astar) + #(H \ R) + #Astar := by
      calc #Ap ≤ #((R.filter fun g => #g = k ∧ g ∉ Astar) ∪ (H \ R) ∪ Astar) :=
            card_le_card fun g hg => by
              have hg' := mem_filter.1 hg
              simp only [mem_union, mem_filter, mem_sdiff]
              by_cases hgR : g ∈ R
              · by_cases hgA : g ∈ Astar
                · exact Or.inr hgA
                · exact Or.inl (Or.inl ⟨hgR, hg'.2, hgA⟩)
              · exact Or.inl (Or.inr ⟨hg'.1, hgR⟩)
        _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    omega
  have hsumS : 3 * k * #S ≤ 4 * ∑ g ∈ S, #(g \ Vbad) := by
    have := card_nsmul_le_sum S (fun g => 4 * #(g \ Vbad)) (3 * k)
      fun g hg => (hSprop g hg).2.2
    rw [mul_sum]
    simp only [smul_eq_mul] at this
    linarith
  have hbigsum : n < ∑ g ∈ S, #(g \ Vbad) := by
    have h := arith_final n k t #Ap #Astar #S (∑ g ∈ S, #(g \ Vbad)) (by exact_mod_cast hk)
      (by exact_mod_cast ht100) (by exact_mod_cast hk1) (by exact_mod_cast hA1)
      (by exact_mod_cast hA2) (by exact_mod_cast hScard) (by exact_mod_cast hsumS)
    exact_mod_cast h
  by_contra hno
  have hdisj : (S : Set (Finset V)).PairwiseDisjoint fun g => g \ Vbad := by
    intro g hg g' hg' hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    rw [mem_sdiff] at hx hx'
    have hgS := hSprop g hg
    have hgS' := hSprop g' hg'
    refine hno ⟨g, hg, g', hg', hne, huseful hgS.1 hgS'.1 hne hgS.2.1.le hgS'.2.1.le hx.1 hx'.1
      (Or.inr (Or.inr ?_))⟩
    have hxV : ¬400 ≤ #(Am.filter fun g => x ∈ g) := fun h =>
      hx.2 (mem_filter.2 ⟨mem_univ x, h⟩)
    refine le_trans (card_le_card fun f hf => ?_) (by omega : #(Am.filter fun g => x ∈ g) ≤ 400)
    rw [mem_filter] at hf ⊢
    exact ⟨mem_filter.2 ⟨hf.1, hf.2.2⟩, hf.2.1⟩
  have := card_biUnion hdisj
  have hle : #(S.biUnion fun g => g \ Vbad) ≤ n := hcard ▸ card_le_univ _
  omega

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 5.1.** There are a real number $\delta > 0$ and a
natural number $n_0$ for which the following holds for every $n \ge n_0$. Let $V$ be a finite
vertex set with $|V| = n$, and let $H$ be a linear hypergraph on $V$ in which every edge $e$
satisfies $|e| \ge (1 - \delta)\sqrt{n}$. Then $H$ admits a proper edge colouring with colours in
$[n] = \{0, \dots, n-1\}$ in which every colour is used on at most two edges of $H$.

The paper states this for every sufficiently small $\delta > 0$ ($0 < 1/n_0 \ll \delta \ll 1$);
this version asserts one such $\delta$, and its proof takes $\delta = 1/1000$ and
$n_0 = 10^{14}$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 5.1)][kang2023efl]. -/
theorem exists_coloring_of_forall_sqrt_le_card :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ H : Finset (Finset W), IsLinear H →
        (∀ e ∈ H, (1 - δ) * Real.sqrt n ≤ #e) →
        ∃ c : Finset W → Fin n, IsProperEdgeColoring H c ∧
          ∀ i : Fin n, #(H.filter fun e => c e = i) ≤ 2 :=
  ⟨1 / 1000, by norm_num, 10 ^ 14, fun _ hn _ _ _ hcard _ hH hsize =>
    exists_coloring_of_forall_sqrt_le_card_aux hn hcard hH hsize⟩

/-- **Chromatic index of linear hypergraphs with large edges** (Kang–Kelly–Kühn–Methuku–Osthus,
Lemma 5.1). There are a real number $\delta > 0$ and a natural number $n_0$ such that for every
$n \ge n_0$, every linear hypergraph $H$ on a finite vertex set $V$ with $|V| = n$ in which every
edge $e$ satisfies $|e| \ge (1 - \delta)\sqrt{n}$ is $n$-edge-colourable: it admits a proper edge
colouring with colours in $[n] = \{0, \dots, n-1\}$, so $\chi'(H) \le n$. This is Lemma 5.1
without the bound of two edges per colour.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 5.1)][kang2023efl]. -/
theorem edgeColorable_of_forall_sqrt_le_card :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (W : Type u) [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ H : Finset (Finset W), IsLinear H →
        (∀ e ∈ H, (1 - δ) * Real.sqrt n ≤ #e) → EdgeColorable H n := by
  obtain ⟨δ, hδ, n₀, h⟩ := exists_coloring_of_forall_sqrt_le_card.{u}
  exact ⟨δ, hδ, n₀, fun n hn W _ _ hcard H hH hsize =>
    let ⟨c, hc, _⟩ := h n hn W hcard H hH hsize; ⟨c, hc⟩⟩

end MathlibExt.Combinatorics.LinearHypergraph
