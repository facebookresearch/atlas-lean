/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Derangements.Exponential

/-!
# The fixed-point limit for random permutations

The fraction of permutations of `Fin n` with exactly `r` fixed points converges to the
probability of `r` under the Poisson distribution of mean one. The count first chooses
the fixed set, then counts derangements on its complement.

This adapts the FormalizedPapers proof of Section 1.3 of Antoine Luciano,
*Derangements and Generalizations: A Counting Note on the Matching Problem*,
arXiv:2510.21753v1.
-/

open Filter Function
open scoped Topology

namespace Equiv.Perm

private theorem ncard_fixedPoints_eq_card_filter {n : ℕ} (σ : Perm (Fin n)) :
    (fixedPoints σ).ncard = (Finset.univ.filter fun i => σ i = i).card := by
  have h : fixedPoints σ = ↑(Finset.univ.filter fun i => σ i = i) := by
    ext i
    simp [IsFixedPt]
  rw [h, Set.ncard_coe_finset]

private theorem card_derangements_complement {n r : ℕ}
    (s : (Finset.univ.powersetCard r : Finset (Finset (Fin n)))) :
    Fintype.card (derangements {a : Fin n // a ∉ s.val}) = numDerangements (n - r) := by
  rw [card_derangements_eq_numDerangements, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe, (Finset.mem_powersetCard.mp s.property).2]

private def derangementsComplementEquiv {n : ℕ} (s : Finset (Fin n)) :
    derangements {a : Fin n // a ∉ s} ≃
      {σ : Perm (Fin n) // (Finset.univ.filter fun i => σ i = i) = s} :=
  (derangements.subtypeEquiv fun a : Fin n => a ∉ s).trans
    (Equiv.subtypeEquivRight fun σ => by
      simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_fixedPoints_iff, not_not]
      exact forall_congr' fun _ => iff_comm)

private def fixedPointsEquivSigmaDerangements (n r : ℕ) :
    {σ : Perm (Fin n) // (fixedPoints σ).ncard = r} ≃
      Σ s : (Finset.univ.powersetCard r : Finset (Finset (Fin n))),
        derangements {a : Fin n // a ∉ s.val} := by
  let e : {σ : Perm (Fin n) // (fixedPoints σ).ncard = r} ≃
      Σ s : (Finset.univ.powersetCard r : Finset (Finset (Fin n))),
        {σ : Perm (Fin n) // (Finset.univ.filter fun i => σ i = i) = s.val} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨⟨_, Finset.mem_powersetCard.mpr
          ⟨Finset.filter_subset _ _, (ncard_fixedPoints_eq_card_filter σ).symm.trans hσ⟩⟩,
          ⟨σ, rfl⟩⟩
      invFun := fun ⟨s, ⟨σ, hσ⟩⟩ =>
        ⟨σ, by rw [ncard_fixedPoints_eq_card_filter, hσ,
          (Finset.mem_powersetCard.mp s.property).2]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, ⟨σ, hσ⟩⟩
        cases hσ
        rfl }
  exact e.trans (Equiv.sigmaCongrRight fun s => (derangementsComplementEquiv s.val).symm)

private theorem card_perms_with_fixedPoints (n r : ℕ) :
    Nat.card {σ : Perm (Fin n) // (fixedPoints σ).ncard = r} =
      n.choose r * numDerangements (n - r) := by
  rw [Nat.card_congr (fixedPointsEquivSigmaDerangements n r), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [card_derangements_complement]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin]
  rfl

private theorem card_perms_with_fixedPoints_div_factorial {n r : ℕ} (hr : r ≤ n) :
    (Nat.card {σ : Perm (Fin n) // (fixedPoints σ).ncard = r} : ℝ) / n.factorial =
      ((numDerangements (n - r) : ℝ) / (n - r).factorial) / r.factorial := by
  rw [card_perms_with_fixedPoints]
  push_cast
  have hcomb : (n.choose r : ℝ) * r.factorial * (n - r).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have hr0 : (r.factorial : ℝ) ≠ 0 := by positivity
  have hnr0 : ((n - r).factorial : ℝ) ≠ 0 := by positivity
  have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith

/-- For fixed `r`, the fraction of permutations of `Fin n` having exactly `r` fixed points
converges to `exp (-1) / r!` as `n` tends to infinity. -/
public theorem tendsto_card_fixedPoints_eq_div_factorial (r : ℕ) :
    Tendsto (fun n : ℕ =>
      (Nat.card {σ : Perm (Fin n) // (fixedPoints σ).ncard = r} : ℝ) / n.factorial)
      atTop (𝓝 (Real.exp (-1) / r.factorial)) := by
  refine ((numDerangements_tendsto_inv_e.comp (tendsto_sub_atTop_nat r)).div_const
    (r.factorial : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (card_perms_with_fixedPoints_div_factorial hn).symm

end Equiv.Perm
