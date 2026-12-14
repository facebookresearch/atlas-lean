/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RademacherComplexity

/-!
# Rademacher complexity of l1-bounded linear predictors

For `0 ≤ B`, `0 < n` and `0 < m`, if every sampled feature coordinate has absolute
value at most `R`, then the empirical Rademacher complexity of the sample value vectors of
linear predictors with `∑ j, |w j| ≤ B` is at most `B * R * √(2 * log (2 * n) / m)`.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014.
-/

public section

namespace Cslib.MachineLearning.Rademacher

open scoped BigOperators

/-- For `0 ≤ B`, positive feature dimension `n` and sample size `m ≥ 1`, the empirical
Rademacher complexity of the sample value vectors of linear predictors with `∑ j, |w j| ≤ B` is
at most `B * R * √(2 * log (2 * n) / m)` whenever every sampled feature coordinate has absolute
value at most `R`.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014. -/
public theorem rademacherComplexity_l1LinearPredictors_le {Z : Type*} {n m : ℕ}
    (φ : Z → Fin n → ℝ) (S : Fin m → Z) (B R : ℝ) (hB : 0 ≤ B)
    (hn : 0 < n) (hm : 0 < m) (hφ : ∀ i j, |φ (S i) j| ≤ R) :
    rademacherComplexity
      {v | ∃ w : Fin n → ℝ, (∑ j, |w j|) ≤ B ∧
        v = fun i => ∑ j, w j * φ (S i) j} ≤
      B * R * Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (m : ℝ)) := by
  have hR : 0 ≤ R := by
    have i0 : Fin m := ⟨0, hm⟩
    have j0 : Fin n := ⟨0, hn⟩
    exact (abs_nonneg _).trans (hφ i0 j0)
  set u : Fin n → Fin m → ℝ := fun j i => φ (S i) j with hu
  set F : Set (Fin m → ℝ) :=
    (fun p : Fin n × Bool => if p.2 then u p.1 else -u p.1) '' Set.univ with hF
  have hFfin : F.Finite := by
    rw [hF]
    exact (Set.toFinite _).image _
  have hFne : F.Nonempty := by
    rw [hF]
    have hne : (Set.univ : Set (Fin n × Bool)).Nonempty := ⟨(⟨0, hn⟩, true), trivial⟩
    exact hne.image _
  have hFbdd : Bornology.IsBounded F := hFfin.isBounded
  have hFcard : F.ncard ≤ 2 * n := by
    have h1 : F.ncard ≤ (Set.univ : Set (Fin n × Bool)).ncard := by
      rw [hF]
      exact Set.ncard_image_le (Set.toFinite _)
    have h2 : (Set.univ : Set (Fin n × Bool)).ncard = 2 * n := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin, mul_comm]
    rw [h2] at h1
    exact h1
  have hmem_pos : ∀ j : Fin n, u j ∈ F := by
    intro j
    rw [hF]
    exact ⟨(j, true), trivial, by simp⟩
  have hmem_neg : ∀ j : Fin n, -u j ∈ F := by
    intro j
    rw [hF]
    exact ⟨(j, false), trivial, by simp⟩
  have hnorm : ∀ a ∈ F, ∑ i, a i ^ 2 ≤ (R * Real.sqrt m) ^ 2 := by
    intro a ha
    rw [hF] at ha
    obtain ⟨p, _, rfl⟩ := ha
    have habs : ∀ i : Fin m, |(if p.2 then u p.1 else -u p.1) i| ≤ R := by
      intro i
      cases hpb : p.2 with
      | false => simpa [hpb, hu, abs_neg] using hφ i p.1
      | true => simpa [hpb, hu] using hφ i p.1
    have hsq : ∀ i : Fin m, ((if p.2 then u p.1 else -u p.1) i) ^ 2 ≤ R ^ 2 := by
      intro i
      have h1 := habs i
      have h2 : |(if p.2 then u p.1 else -u p.1) i| ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at h2
    calc ∑ i, ((if p.2 then u p.1 else -u p.1) i) ^ 2 ≤ ∑ _i : Fin m, R ^ 2 :=
          Finset.sum_le_sum fun i _ => hsq i
      _ = (m : ℝ) * R ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (R * Real.sqrt m) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hr : 0 ≤ R * Real.sqrt m := mul_nonneg hR (Real.sqrt_nonneg _)
  have hMass : rademacherComplexity F ≤ (R * Real.sqrt m) * Real.sqrt (2 * Real.log F.ncard) / m :=
    rademacherComplexity_le_of_finite hFfin hFne hr hnorm
  have hneg : ∀ (ε : Fin m → Bool) (a : Fin m → ℝ), signCorr ε (-a) = -signCorr ε a := by
    intro ε a
    simp [signCorr, mul_neg, Finset.sum_neg_distrib]
  have hSnn : ∀ ε : Fin m → Bool, 0 ≤ supCorr F ε := by
    intro ε
    have j0 : Fin n := ⟨0, hn⟩
    have h1 : signCorr ε (u j0) ≤ supCorr F ε :=
      le_csSup (bddAbove_signCorr_image hFbdd ε) ⟨u j0, hmem_pos j0, rfl⟩
    have h2 : signCorr ε (-u j0) ≤ supCorr F ε :=
      le_csSup (bddAbove_signCorr_image hFbdd ε) ⟨-u j0, hmem_neg j0, rfl⟩
    rw [hneg] at h2
    linarith
  have hTle : ∀ (ε : Fin m → Bool) (j : Fin n), |signCorr ε (u j)| ≤ supCorr F ε := by
    intro ε j
    have h1 : signCorr ε (u j) ≤ supCorr F ε :=
      le_csSup (bddAbove_signCorr_image hFbdd ε) ⟨u j, hmem_pos j, rfl⟩
    have h2 : signCorr ε (-u j) ≤ supCorr F ε :=
      le_csSup (bddAbove_signCorr_image hFbdd ε) ⟨-u j, hmem_neg j, rfl⟩
    rw [hneg] at h2
    rw [abs_le]
    constructor <;> linarith
  have hswap : ∀ (ε : Fin m → Bool) (w : Fin n → ℝ),
      signCorr ε (fun i => ∑ j, w j * φ (S i) j) = ∑ j, w j * signCorr ε (u j) := by
    intro ε w
    simp only [signCorr, hu, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set A : Set (Fin m → ℝ) :=
    {v | ∃ w : Fin n → ℝ, (∑ j, |w j|) ≤ B ∧ v = fun i => ∑ j, w j * φ (S i) j} with hA
  have hAne : A.Nonempty := by
    rw [hA]
    have hw0 : (∑ j, |(0 : Fin n → ℝ) j|) ≤ B := by
      have h0 : (∑ j, |(0 : Fin n → ℝ) j|) = 0 := by simp
      rw [h0]
      exact hB
    have hv0 : (0 : Fin m → ℝ) = fun i => ∑ j, (0 : Fin n → ℝ) j * φ (S i) j := by
      funext i
      simp
    exact ⟨0, 0, hw0, hv0⟩
  have hpoint : ∀ ε : Fin m → Bool, supCorr A ε ≤ B * supCorr F ε := by
    intro ε
    apply csSup_le (hAne.image _)
    rintro _ ⟨v, hv, rfl⟩
    rw [hA] at hv
    obtain ⟨w, hwB, rfl⟩ := hv
    rw [hswap ε w]
    have hSnn' := hSnn ε
    calc ∑ j, w j * signCorr ε (u j) ≤ ∑ j, |w j| * |signCorr ε (u j)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc w j * signCorr ε (u j) ≤ |w j * signCorr ε (u j)| := le_abs_self _
            _ = |w j| * |signCorr ε (u j)| := abs_mul _ _
      _ ≤ ∑ j, |w j| * supCorr F ε := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hTle ε j) (abs_nonneg _)
      _ = (∑ j, |w j|) * supCorr F ε := by rw [Finset.sum_mul]
      _ ≤ B * supCorr F ε := mul_le_mul_of_nonneg_right hwB hSnn'
  have hRAle : rademacherComplexity A ≤ B * rademacherComplexity F := by
    have hsum : ∑ ε : Fin m → Bool, supCorr A ε ≤ B * ∑ ε : Fin m → Bool, supCorr F ε := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ε _ => hpoint ε
    unfold rademacherComplexity
    calc (m : ℝ)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ∑ ε, supCorr A ε)
        ≤ (m : ℝ)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * (B * ∑ ε, supCorr F ε)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = B * ((m : ℝ)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * ∑ ε, supCorr F ε)) := by ring
  set N : ℝ := (F.ncard : ℝ) with hN
  have hNpos : 1 ≤ N := by
    rw [hN]
    exact_mod_cast (Set.ncard_pos hFfin).2 hFne
  have hNle : N ≤ 2 * (n : ℝ) := by
    rw [hN]
    calc (F.ncard : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hFcard
      _ = 2 * (n : ℝ) := by push_cast; ring
  have hlog_le : Real.log N ≤ Real.log (2 * (n : ℝ)) := by
    apply Real.log_le_log _ hNle
    linarith
  have hmRpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlogNnn : 0 ≤ Real.log N := Real.log_nonneg hNpos
  have hXnn : 0 ≤ 2 * Real.log N := by positivity
  have hsqrt_eq :
      Real.sqrt m * Real.sqrt (2 * Real.log N) / m = Real.sqrt (2 * Real.log N / m) := by
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hmRpos)
    have hne : Real.sqrt m ≠ 0 := by
      rw [Real.sqrt_ne_zero']
      exact hmRpos
    calc Real.sqrt m * Real.sqrt (2 * Real.log N) / m
        = Real.sqrt (2 * Real.log N) / Real.sqrt m := by
          field_simp
          rw [pow_two, hsq]
          ring
      _ = Real.sqrt (2 * Real.log N / m) := (Real.sqrt_div hXnn _).symm
  have hdiv : 2 * Real.log N / (m : ℝ) ≤ 2 * Real.log (2 * (n : ℝ)) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hmRpos)
    linarith [hlog_le]
  have hsqrt_le :
      Real.sqrt (2 * Real.log N / (m : ℝ)) ≤
        Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (m : ℝ)) :=
    Real.sqrt_le_sqrt hdiv
  calc rademacherComplexity A ≤ B * rademacherComplexity F := hRAle
    _ ≤ B * ((R * Real.sqrt m) * Real.sqrt (2 * Real.log N) / m) :=
        mul_le_mul_of_nonneg_left hMass hB
    _ = B * R * Real.sqrt (2 * Real.log N / (m : ℝ)) := by
        have heq : B * ((R * Real.sqrt m) * Real.sqrt (2 * Real.log N) / m)
          = B * R * (Real.sqrt m * Real.sqrt (2 * Real.log N) / m) := by ring
        rw [heq, hsqrt_eq]
    _ ≤ B * R * Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hB hR)

end Cslib.MachineLearning.Rademacher
