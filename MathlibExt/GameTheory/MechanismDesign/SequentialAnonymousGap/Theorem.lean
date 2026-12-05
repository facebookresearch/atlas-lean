/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.UpperBound

@[expose] public section

/-!
# Theorem 1, upper bound: `SPM ≤ C* · AP`

Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple mechanisms*, Theorem 1 (upper-bound
part). For independent regular buyers (raw concavity of each revenue curve on `(0, 1]`), the
revenue formula `seqRevenue` of any sequential posted-price mechanism (any duplicate-free order
and nonnegative prices) is at most `C* = 2 + ∫₁^∞ (1 - e^{-Q})` times any bound on the anonymous
revenue formula over nonnegative prices. The identity of these formulas with the expected
receipts of the library mechanisms is proved in a later companion module on the library
benchmarks.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

lemma one_sub_inv_sq_le_of_equalRevenue {x P : ℝ} (hx : 1 < x)
    (h : x * (1 - x / (x + 1) * P) ≤ 1) : 1 - (x ^ 2)⁻¹ ≤ P := by
  have hx0 : 0 < x := by linarith
  have h1 : (x - 1) * (x + 1) ≤ x ^ 2 * P := by
    have e : x * (1 - x / (x + 1) * P) = (x * (x + 1) - x ^ 2 * P) / (x + 1) := by
      field_simp
    rw [e, div_le_one (by linarith)] at h
    nlinarith
  rw [show 1 - (x ^ 2)⁻¹ = (x - 1) * (x + 1) / x ^ 2 by field_simp; ring,
    div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 1, upper bound, triangular form.** A finite list of triangular buyers whose
anonymous revenue is at most `1` at every positive price has `seqRevenueList` at most `C*`,
whatever the order. -/
theorem triangular_seqRevenue_le {L : List (ℝ × ℝ)} (hL : Valid L)
    (hfeas : ∀ x, 0 < x → triAP L x ≤ 1) : seqRevenueList L ≤ cStar := by
  set L2 := L.insertionSort GeFst
  have hperm : L.Perm L2 := (List.perm_insertionSort GeFst L).symm
  have h12 : seqRevenueList L ≤ seqRevenueList L2 := seqRevenueList_le_insertionSort hL
  have hv2 : Valid L2 := valid_of_perm hperm hL
  have hs2 : L2.Pairwise GeFst := List.pairwise_insertionSort GeFst L
  have hf2 : ∀ x, 0 < x → triAP L2 x ≤ 1 := by
    intro x hx; unfold triAP; rw [← triProd_perm hperm]; exact hfeas x hx
  refine h12.trans ?_
  rcases exists_equalRevenue_reduction hv2 hs2 hf2 with h | ⟨L3, hv3, hs3, h23, hf3⟩
  · linarith [two_le_sharpConstant]
  set L4 := L3.filter Keep
  have h34 := seqRevenueList_le_one_add_excess hv3
  have hv4 : Valid L4 := hv3.of_subset fun b hb => List.mem_of_mem_filter hb
  have hs4 : L4.Pairwise GeFst := hs3.filter _
  have hc4 : ∀ x, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd L4 x := fun x hx =>
    (one_sub_inv_sq_le_of_equalRevenue hx (hf3 x (by linarith))).trans
      (triProd_le_filter hv3 Keep x)
  have hk4 : ∀ a ∈ L4, 1 < a.1 ∧ 0 < a.2 ∧ a.2 < 1 := by
    intro a ha
    have hk := List.of_mem_filter ha
    simp only [Keep, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨hk.1, hk.2, lt_of_le_of_ne (hv4 a ha).2.2 fun hq => ?_⟩
    have h1 := triProd_le_mem hv4 ha a.1
    rw [triRefuse_self (by linarith [hk.1]), hq, sub_self] at h1
    have h2 := hc4 a.1 hk.1
    linarith [one_sub_inv_sq_pos hk.1]
  have hcore := acc_add_mul_excess_le L4 0 0 1 (Or.inl ⟨rfl, rfl, le_rfl⟩) zero_le_one le_rfl hk4
    (constraintsFrom_zero hv4 hs4 hk4 hc4)
  rw [sharpConstant_eq]
  linarith

/-- The triangular bound at an arbitrary positive scale. -/
theorem triangular_seqRevenue_le_mul {L : List (ℝ × ℝ)} (hL : Valid L) {A : ℝ} (hA : 0 < A)
    (hfeas : ∀ x, 0 ≤ x → triAP L x ≤ A) : seqRevenueList L ≤ cStar * A := by
  have h := triangular_seqRevenue_le (valid_scale hA hL)
    (fun x hx => triAP_scale_le hA hfeas hx.le)
  rw [seqRevenueList_scale hA, div_le_iff₀ hA] at h
  exact h

/-- **Theorem 1, upper bound.** For independent regular buyers, the revenue formula `seqRevenue`
of every sequential posted-price mechanism (duplicate-free order, nonnegative prices) is at most
`C*` times any upper bound `A` on `anonymousRevenue` at nonnegative prices. -/
theorem seqRevenue_le_sharpConstant_mul {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    (hμ : ∀ i, IsRegularLaw (μ i)) {order : List ι} (hnd : order.Nodup) {price : ι → ℝ}
    (hp : ∀ i, 0 ≤ price i) {A : ℝ} (hA : 0 ≤ A)
    (hAP : ∀ x, 0 ≤ x → anonymousRevenue μ x ≤ A) :
    seqRevenue μ order price ≤ cStar * A := by
  have hC : 0 < cStar := by linarith [two_le_sharpConstant]
  have hL := valid_toTri (fun i => (hμ i).toIsValueLaw) order hp
  have key : ∀ B, 0 < B → A ≤ B → seqRevenue μ order price ≤ cStar * B := by
    intro B hB hAB
    rw [seqRevenue_eq_toTri]
    exact triangular_seqRevenue_le_mul hL hB fun x hx =>
      (triAP_toTri_le hμ hnd hp hx).trans ((hAP x hx).trans hAB)
  apply le_of_forall_pos_le_add
  intro ε hε
  have := key (A + ε / cStar) (by positivity) (by linarith [div_pos hε hC])
  rw [mul_add, mul_div_cancel₀ _ hC.ne'] at this
  exact this

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
