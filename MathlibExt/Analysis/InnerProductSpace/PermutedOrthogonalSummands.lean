/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Rational times from permuted orthogonal summands

Let `U` be a strongly continuous one-parameter group of unitaries on a complex inner product space,
and let `V i` be finitely many nonzero, closed, pairwise orthogonal subspaces. If `U a` and `U b`
each permute the subspaces `V i`, and at least one of the two permutations is nontrivial, then
`a / b` is rational. Otherwise the times `a` and `b` generate a dense subgroup of `ℝ`, so a vector of
one summand would stay in a single summand for all times, contradicting the nontrivial permutation.

## Main declarations

* `exists_rat_eq_div_of_permute_orthogonal_summands`
-/

@[expose] public section

open Set

/-- If a strongly continuous one-parameter unitary group `U` permutes finitely many nonzero, closed,
pairwise orthogonal subspaces at nonzero times `a` and `b`, and one of the two permutations is
nontrivial, then `a / b` is rational. -/
theorem exists_rat_eq_div_of_permute_orthogonal_summands
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Finite ι]
    (V : ι → Submodule ℂ E) (U : ℝ → E ≃ₗᵢ[ℂ] E) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hU_zero : ∀ x : E, U 0 x = x)
    (hU_add : ∀ s t : ℝ, ∀ x : E, U (s + t) x = U s (U t x))
    (hU_cont : ∀ x : E, Continuous fun t : ℝ => U t x)
    (hV_closed : ∀ i : ι, IsClosed (V i : Set E))
    (hV_ne : ∀ i : ι, ∃ x ∈ V i, x ≠ 0)
    (hV_orth : ∀ i j : ι, i ≠ j → ∀ x : E, x ∈ V i → ∀ y : E, y ∈ V j → @inner ℂ E _ x y = 0)
    (σ τ : Equiv.Perm ι)
    (hσ : ∀ i : ι, ∀ x : E, x ∈ V i ↔ U a x ∈ V (σ i))
    (hτ : ∀ i : ι, ∀ x : E, x ∈ V i ↔ U b x ∈ V (τ i))
    (hnontriv : σ ≠ 1 ∨ τ ≠ 1) :
    ∃ q : ℚ, (q : ℝ) = a / b := by
  by_contra h_no_rat
  push Not at h_no_rat
  have h_irr : Irrational (a / b) := fun ⟨q, hq⟩ => h_no_rat q hq
  have h_dense : Dense (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr h_irr
  have h_neg_a : ∀ j : ι, ∀ w : E, w ∈ V j → U (-a) w ∈ V (σ⁻¹ j) := by
    intro j w hw
    have h_eq : U a (U (-a) w) = w := by
      have h := hU_add a (-a) w
      rw [add_neg_cancel, hU_zero] at h
      exact h.symm
    have hw' : w ∈ V (σ (σ⁻¹ j)) := by
      rw [show σ (σ⁻¹ j) = j from Equiv.apply_symm_apply σ j]
      exact hw
    exact (hσ (σ⁻¹ j) (U (-a) w)).mpr (by rw [h_eq]; exact hw')
  have h_neg_b : ∀ j : ι, ∀ w : E, w ∈ V j → U (-b) w ∈ V (τ⁻¹ j) := by
    intro j w hw
    have h_eq : U b (U (-b) w) = w := by
      have h := hU_add b (-b) w
      rw [add_neg_cancel, hU_zero] at h
      exact h.symm
    have hw' : w ∈ V (τ (τ⁻¹ j)) := by
      rw [show τ (τ⁻¹ j) = j from Equiv.apply_symm_apply τ j]
      exact hw
    exact (hτ (τ⁻¹ j) (U (-b) w)).mpr (by rw [h_eq]; exact hw')
  have h_perm : ∀ t ∈ (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ),
      ∀ j : ι, ∀ w : E, w ∈ V j → ∃ k : ι, U t w ∈ (V k : Set E) := by
    intro t ht
    suffices h : (∀ j : ι, ∀ w : E, w ∈ V j → ∃ k : ι, U t w ∈ (V k : Set E)) ∧
        (∀ j : ι, ∀ w : E, w ∈ V j → ∃ k : ι, U (-t) w ∈ (V k : Set E)) from h.1
    exact AddSubgroup.closure_induction
      (p := fun t _ => (∀ j : ι, ∀ w : E, w ∈ V j → ∃ k : ι, U t w ∈ (V k : Set E)) ∧
          (∀ j : ι, ∀ w : E, w ∈ V j → ∃ k : ι, U (-t) w ∈ (V k : Set E)))
      (fun x hx => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨fun j w hw => ⟨σ j, (hσ j w).mp hw⟩, fun j w hw => ⟨σ⁻¹ j, h_neg_a j w hw⟩⟩
        · exact ⟨fun j w hw => ⟨τ j, (hτ j w).mp hw⟩, fun j w hw => ⟨τ⁻¹ j, h_neg_b j w hw⟩⟩)
      ⟨fun j w hw => ⟨j, by rw [hU_zero]; exact hw⟩,
       fun j w hw => ⟨j, by simp only [neg_zero]; rw [hU_zero]; exact hw⟩⟩
      (fun s' t' _ _ ⟨hs_fwd, hs_bwd⟩ ⟨ht_fwd, ht_bwd⟩ => ⟨
        fun j w hw => by
          obtain ⟨k, hk⟩ := ht_fwd j w hw
          obtain ⟨l, hl⟩ := hs_fwd k _ hk
          exact ⟨l, by rw [hU_add]; exact hl⟩,
        fun j w hw => by
          obtain ⟨k, hk⟩ := hs_bwd j w hw
          obtain ⟨l, hl⟩ := ht_bwd k _ hk
          exact ⟨l, by rw [show -(s' + t') = -t' + (-s') from by ring]; rw [hU_add]; exact hl⟩⟩)
      (fun t' _ ⟨ih_fwd, ih_bwd⟩ => ⟨ih_bwd, by simp only [neg_neg]; exact ih_fwd⟩)
      ht
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, σ i₀ ≠ i₀ ∨ τ i₀ ≠ i₀ := by
    rcases hnontriv with h | h
    · have ⟨i, hi⟩ := not_forall.mp (mt Equiv.Perm.ext h)
      exact ⟨i, Or.inl (by simpa using hi)⟩
    · have ⟨i, hi⟩ := not_forall.mp (mt Equiv.Perm.ext h)
      exact ⟨i, Or.inr (by simpa using hi)⟩
  obtain ⟨v, hv_mem, hv_ne⟩ := hV_ne i₀
  have hv_norm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hS_closed : ∀ j : ι, IsClosed {t : ℝ | U t v ∈ (V j : Set E)} :=
    fun j => (hV_closed j).preimage (hU_cont v)
  have hS_covers : (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) ⊆
      ⋃ j : ι, {t : ℝ | U t v ∈ (V j : Set E)} := by
    intro t ht
    obtain ⟨k, hk⟩ := h_perm t ht i₀ v hv_mem
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hS_union_closed : IsClosed (⋃ j : ι, {t : ℝ | U t v ∈ (V j : Set E)}) :=
    isClosed_iUnion_of_finite fun j => hS_closed j
  have hS_union_univ : (⋃ j : ι, {t : ℝ | U t v ∈ (V j : Set E)}) = Set.univ := by
    apply Set.eq_univ_of_forall; intro t
    exact hS_union_closed.closure_subset (closure_mono hS_covers (h_dense.closure_eq ▸ trivial))
  have hS_disj : ∀ j k : ι, j ≠ k →
      Disjoint {t : ℝ | U t v ∈ (V j : Set E)} {t : ℝ | U t v ∈ (V k : Set E)} := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro t hj hk
    have h_inner := hV_orth j k hjk (U t v) hj (U t v) hk
    have h_zero : (U t v : E) = 0 := inner_self_eq_zero.mp h_inner
    linarith [norm_eq_zero.mpr h_zero, (U t).norm_map v, hv_norm_pos]
  have hS_i0_clopen : IsClopen {t : ℝ | U t v ∈ (V i₀ : Set E)} := by
    constructor
    · exact hS_closed i₀
    · rw [← isClosed_compl_iff]
      convert isClosed_iUnion_of_finite (ι := {j : ι // j ≠ i₀})
        (fun j => hS_closed j.1) using 1
      ext t
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hnt
        have : t ∈ ⋃ j : ι, {t : ℝ | U t v ∈ (V j : Set E)} := hS_union_univ ▸ trivial
        rw [Set.mem_iUnion] at this
        obtain ⟨k, hk⟩ := this
        exact ⟨k, fun heq => hnt (heq ▸ hk), hk⟩
      · rintro ⟨k, hk_ne, hk_mem⟩ h_mem
        exact Set.disjoint_left.mp (hS_disj i₀ k (Ne.symm hk_ne)) h_mem hk_mem
  have hS_i0_univ : {t : ℝ | U t v ∈ (V i₀ : Set E)} = Set.univ :=
    hS_i0_clopen.eq_univ ⟨0, show U 0 v ∈ (V i₀ : Set E) by rw [hU_zero]; exact hv_mem⟩
  have h_all : ∀ t : ℝ, U t v ∈ (V i₀ : Set E) := by
    intro t; exact (Set.eq_univ_iff_forall.mp hS_i0_univ) t
  rcases hi₀ with hσ_ne | hτ_ne
  · have ha_i0 : U a v ∈ (V i₀ : Set E) := h_all a
    have ha_σ : U a v ∈ (V (σ i₀) : Set E) := (hσ i₀ v).mp hv_mem
    have h_inner := hV_orth i₀ (σ i₀) (Ne.symm hσ_ne) (U a v) ha_i0 (U a v) ha_σ
    have h_zero : (U a v : E) = 0 := inner_self_eq_zero.mp h_inner
    linarith [norm_eq_zero.mpr h_zero, (U a).norm_map v, hv_norm_pos]
  · have hb_i0 : U b v ∈ (V i₀ : Set E) := h_all b
    have hb_τ : U b v ∈ (V (τ i₀) : Set E) := (hτ i₀ v).mp hv_mem
    have h_inner := hV_orth i₀ (τ i₀) (Ne.symm hτ_ne) (U b v) hb_i0 (U b v) hb_τ
    have h_zero : (U b v : E) = 0 := inner_self_eq_zero.mp h_inner
    linarith [norm_eq_zero.mpr h_zero, (U b).norm_map v, hv_norm_pos]
