/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Purity maximizes the BDeu local score

For a discrete variable with `r` states and a parent set with `q` joint
instantiations, the Bayesian Dirichlet equivalent uniform (BDeu) local score
with prior equivalent sample size `α > 0` is maximized over count arrays with
fixed row sums exactly when every row is pure, that is each joint parent
instantiation is observed with a single state. In a SNP pattern, where the
variable is disease status and the parents are SNPs, purity means every joint
genotype is observed only in cases or only in controls.

This module defines the BDeu local score `bdeuLocalScore`, the pure-row
predicate `IsPureRow` and the pure-rows value `bdeuPureScore`, and proves
`bdeuLocalScore_max_iff_pure`: the score is at most the pure-rows value, with
equality exactly when every row is pure.

Sources: X. Jiang and R. E. Neapolitan, "Mining pure, strict epistatic
interactions from high-dimensional datasets: ameliorating the curse of
dimensionality", PLoS ONE 7 (2012), e46771,
`https://doi.org/10.1371/journal.pone.0046771`, Eq. (2) and Theorem 1,
a result of A. P. Singh and A. W. Moore (2005).
-/

@[expose] public section

namespace WantedExt.Biology.BDeuPurityWanted

/-- The BDeu local score `S` of Eq. (2): for row totals `M` and count array `s`,
`∏ j, (Γ(α/q) / Γ(α/q + M j)) * ∏ k, Γ(α/(rq) + s j k) / Γ(α/(rq))`.
Jiang and Neapolitan (Eq. (2)) define it for a prior equivalent sample size `α > 0` and
`q, r ≥ 1`, with `M j = ∑ k, s j k`. -/
noncomputable def bdeuLocalScore {q r : ℕ} (α : ℝ) (M : Fin q → ℕ)
    (s : Fin q → Fin r → ℕ) : ℝ :=
  ∏ j, (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
    ∏ k, Real.Gamma (α / ((r * q : ℕ) : ℝ) + (s j k : ℝ)) /
      Real.Gamma (α / ((r * q : ℕ) : ℝ)))

/-- A row `j` is pure when one state holds the whole row total and every other
state holds `0`. -/
def IsPureRow {q r : ℕ} (M : Fin q → ℕ) (s : Fin q → Fin r → ℕ)
    (j : Fin q) : Prop :=
  ∃ k, s j k = M j ∧ ∀ k', k' ≠ k → s j k' = 0

/-- The product `∏ j, Γ(α/q) * Γ(α/(rq) + M j) / (Γ(α/q + M j) * Γ(α/(rq)))` for row
totals `M`. For `α > 0` and `q, r ≥ 1`, `bdeuLocalScore_max_iff_pure` shows that the BDeu
local score of every count array with row totals `M` is at most this value, with equality
exactly when every row is pure. -/
noncomputable def bdeuPureScore {q : ℕ} (r : ℕ) (α : ℝ) (M : Fin q → ℕ) : ℝ :=
  ∏ j, (Real.Gamma (α / (q : ℝ)) *
    Real.Gamma (α / ((r * q : ℕ) : ℝ) + (M j : ℝ)) /
    (Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
      Real.Gamma (α / ((r * q : ℕ) : ℝ))))

/-- The ratio `Γ(a + n) / Γ(a)`: the rising factorial of length `n` starting at `a`. -/
private noncomputable def gammaRise (a : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (a + (n : ℝ)) / Real.Gamma a

/-- For `0 < a`, `gammaRise a n` is positive. -/
private theorem gammaRise_pos (a : ℝ) (ha : 0 < a) (n : ℕ) :
    0 < gammaRise a n :=
  div_pos (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)))
    (Real.Gamma_pos_of_pos ha)

/-- For `0 < a`, `gammaRise a n` is the product of `a + i` over `i < n`. -/
private theorem gammaRise_eq_prod_range (a : ℝ) (ha : 0 < a) (n : ℕ) :
    gammaRise a n = ∏ i ∈ Finset.range n, (a + (i : ℝ)) := by
  induction n with
  | zero => simp [gammaRise, ne_of_gt (Real.Gamma_pos_of_pos ha)]
  | succ n ih =>
    have hpos : (0 : ℝ) < a + (n : ℝ) :=
      add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)
    have hcast : a + (((n + 1 : ℕ)) : ℝ) = (a + (n : ℝ)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    have hstep : gammaRise a (n + 1) = (a + (n : ℝ)) * gammaRise a n := by
      unfold gammaRise
      rw [hcast, Real.Gamma_add_one (ne_of_gt hpos), mul_div_assoc]
    rw [hstep, ih, Finset.prod_range_succ]
    exact mul_comm _ _

/-- `gammaRise a 0 = 1` for `0 < a`. -/
private theorem gammaRise_zero (a : ℝ) (ha : 0 < a) : gammaRise a 0 = 1 := by
  rw [gammaRise_eq_prod_range a ha 0]
  simp

/-- Super-multiplicativity: `gammaRise a m * gammaRise a n ≤ gammaRise a (m + n)`. -/
private theorem gammaRise_add_le (a : ℝ) (ha : 0 < a) (m n : ℕ) :
    gammaRise a m * gammaRise a n ≤ gammaRise a (m + n) := by
  have hnonneg : ∀ i : ℕ, 0 ≤ a + (i : ℝ) := fun i =>
    add_nonneg ha.le (Nat.cast_nonneg i)
  have hmono : ∀ i : ℕ, a + (i : ℝ) ≤ a + (((m + i : ℕ)) : ℝ) := fun i => by
    rw [Nat.cast_add]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [gammaRise_eq_prod_range a ha m, gammaRise_eq_prod_range a ha n,
    gammaRise_eq_prod_range a ha (m + n), Finset.prod_range_add]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => hnonneg i) (fun i _ => hmono i))
    (Finset.prod_nonneg (fun i _ => hnonneg i))

/-- Strict super-multiplicativity when both `m` and `n` are positive. -/
private theorem gammaRise_add_lt (a : ℝ) (ha : 0 < a) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    gammaRise a m * gammaRise a n < gammaRise a (m + n) := by
  have hpos : ∀ i : ℕ, 0 < a + (i : ℝ) := fun i =>
    add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg i)
  have hmono : ∀ i : ℕ, a + (i : ℝ) ≤ a + (((m + i : ℕ)) : ℝ) := fun i => by
    rw [Nat.cast_add]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hstrict : a + (((0 : ℕ)) : ℝ) < a + (((m + 0 : ℕ)) : ℝ) := by
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [Nat.cast_zero, add_zero]
    linarith
  rw [gammaRise_eq_prod_range a ha m, gammaRise_eq_prod_range a ha n,
    gammaRise_eq_prod_range a ha (m + n), Finset.prod_range_add]
  apply mul_lt_mul_of_pos_left _ (Finset.prod_pos (fun i _ => hpos i))
  apply Finset.prod_lt_prod₀ (fun i _ => hpos i) (fun i _ => hmono i)
  exact ⟨0, Finset.mem_range.mpr hn, hstrict⟩

/-- For `0 < a`, the product of `gammaRise a` values over a finset is at most
`gammaRise a` of the sum. -/
private theorem gammaRise_prod_le {ι : Type*} (a : ℝ) (ha : 0 < a)
    (t : Finset ι) (s : ι → ℕ) :
    ∏ k ∈ t, gammaRise a (s k) ≤ gammaRise a (∑ k ∈ t, s k) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [gammaRise_zero a ha]
  · intro k u hku ih
    rw [Finset.prod_insert hku, Finset.sum_insert hku]
    exact (mul_le_mul_of_nonneg_left ih (le_of_lt (gammaRise_pos a ha _))).trans
      (gammaRise_add_le a ha _ _)

/-- For `0 < a` and `0 < r`, the row product over counts summing to `M` equals
`gammaRise a M` exactly when one state holds the whole total. -/
private theorem gammaRise_prod_eq_iff {r : ℕ} (a : ℝ) (ha : 0 < a)
    (M : ℕ) (s : Fin r → ℕ) (hr : 0 < r)
    (hsum : ∑ k, s k = M) :
    ∏ k, gammaRise a (s k) = gammaRise a M ↔
      ∃ k, s k = M ∧ ∀ k', k' ≠ k → s k' = 0 := by
  constructor
  · intro heq
    have hatmost : ∀ k₁ k₂ : Fin r, 0 < s k₁ → 0 < s k₂ → k₁ = k₂ := by
      intro k₁ k₂ h₁ h₂
      by_contra hne
      have hmem₁ : k₁ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ k₁
      have hmem₂ : k₂ ∈ (Finset.univ : Finset (Fin r)).erase k₁ :=
        Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ k₂⟩
      have hRpos : 0 < ∑ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, s k :=
        lt_of_lt_of_le h₂
          (Finset.single_le_sum (fun k _ => Nat.zero_le (s k)) hmem₂)
      have hprod_le :
          ∏ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, gammaRise a (s k) ≤
            gammaRise a (∑ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, s k) :=
        gammaRise_prod_le a ha _ _
      have hsum_split :
          s k₁ + ∑ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, s k = M := by
        have h := Finset.add_sum_erase (Finset.univ : Finset (Fin r)) s hmem₁
        rw [hsum] at h
        exact h
      have hprod_split : ∏ k, gammaRise a (s k) =
          gammaRise a (s k₁) *
            ∏ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, gammaRise a (s k) :=
        (Finset.mul_prod_erase _ _ hmem₁).symm
      have hlt : gammaRise a (s k₁) *
          ∏ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, gammaRise a (s k) <
          gammaRise a M := by
        have hle : gammaRise a (s k₁) *
            ∏ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, gammaRise a (s k) ≤
            gammaRise a (s k₁) *
              gammaRise a (∑ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, s k) :=
          mul_le_mul_of_nonneg_left hprod_le (le_of_lt (gammaRise_pos a ha _))
        have hlt2 : gammaRise a (s k₁) *
            gammaRise a (∑ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, s k) <
            gammaRise a
              (s k₁ + ∑ k ∈ (Finset.univ : Finset (Fin r)).erase k₁, s k) :=
          gammaRise_add_lt a ha _ _ h₁ hRpos
        rw [hsum_split] at hlt2
        exact lt_of_le_of_lt hle hlt2
      rw [hprod_split] at heq
      exact absurd heq (ne_of_lt hlt)
    rcases eq_or_ne M 0 with rfl | hM0
    · have hall : ∀ k, s k = 0 := fun k =>
        ((Finset.sum_eq_zero_iff_of_nonneg
          (fun k' _ => Nat.zero_le (s k'))).mp hsum k (Finset.mem_univ k))
      exact ⟨⟨0, hr⟩, hall ⟨0, hr⟩, fun k' _ => hall k'⟩
    · obtain ⟨k, hkpos⟩ : ∃ k, 0 < s k := by
        by_contra hnone
        have hall0 : ∀ k, s k = 0 := fun k =>
          Nat.eq_zero_of_not_pos (fun hpos => hnone ⟨k, hpos⟩)
        have hsum0 : ∑ k, s k = 0 := Finset.sum_eq_zero (fun k _ => hall0 k)
        rw [hsum] at hsum0
        exact hM0 hsum0
      have h0 : ∀ k', k' ≠ k → s k' = 0 := fun k' hk' =>
        Nat.eq_zero_of_not_pos (fun hpos => hk' (hatmost k' k hpos hkpos))
      have hsing : ∑ k', s k' = s k :=
        Finset.sum_eq_single k (fun k' _ hk' => h0 k' hk')
          (fun h => absurd (Finset.mem_univ k) h)
      have hksum : s k = M := by
        rw [← hsing]
        exact hsum
      exact ⟨k, hksum, h0⟩
  · rintro ⟨k, hkM, h0⟩
    rw [Finset.prod_eq_single k (fun k' _ hk' => by
        rw [h0 k' hk']
        exact gammaRise_zero a ha)
      (fun h => absurd (Finset.mem_univ k) h), hkM]

/-- **Purity maximizes the BDeu local score** (Jiang and Neapolitan 2012,
Theorem 1, after Singh and Moore 2005). For `α > 0` and fixed row totals, the
BDeu local score is at most the pure-rows value, with equality exactly when every
row is pure. The hypotheses `0 < q` and `0 < r` record the source's standing
assumption that `q` and `r` count instantiations and states.

Source: X. Jiang and R. E. Neapolitan, PLoS ONE 7 (2012), e46771, Eq. (2) and
Theorem 1, `https://doi.org/10.1371/journal.pone.0046771`. -/
public theorem bdeuLocalScore_max_iff_pure {q r : ℕ} (hq : 0 < q)
    (hr : 0 < r) (α : ℝ) (hα : 0 < α) (M : Fin q → ℕ)
    (s : Fin q → Fin r → ℕ) (hrow : ∀ j, ∑ k, s j k = M j) :
    bdeuLocalScore α M s ≤ bdeuPureScore r α M ∧
      (bdeuLocalScore α M s = bdeuPureScore r α M ↔ ∀ j, IsPureRow M s j) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrqpos : (0 : ℝ) < (((r * q : ℕ)) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hr hq)
  have ha : (0 : ℝ) < α / (((r * q : ℕ)) : ℝ) := div_pos hα hrqpos
  have hb : (0 : ℝ) < α / (q : ℝ) := div_pos hα hqpos
  have hpure : bdeuPureScore r α M = ∏ j,
      (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
        (Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (M j : ℝ)) /
          Real.Gamma (α / (((r * q : ℕ)) : ℝ)))) := by
    unfold bdeuPureScore
    apply Finset.prod_congr rfl
    intro j _
    exact (div_mul_div_comm _ _ _ _).symm
  rw [hpure]
  unfold bdeuLocalScore
  have hApos : ∀ j, 0 < Real.Gamma (α / (q : ℝ)) /
      Real.Gamma (α / (q : ℝ) + (M j : ℝ)) := fun j =>
    div_pos (Real.Gamma_pos_of_pos hb)
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg _)))
  have hBpos : ∀ j, 0 < ∏ k, Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (s j k : ℝ)) /
      Real.Gamma (α / (((r * q : ℕ)) : ℝ)) := fun j =>
    Finset.prod_pos (fun k _ => div_pos
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)))
      (Real.Gamma_pos_of_pos ha))
  have hBle : ∀ j, (∏ k, Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (s j k : ℝ)) /
      Real.Gamma (α / (((r * q : ℕ)) : ℝ))) ≤
      Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (M j : ℝ)) /
        Real.Gamma (α / (((r * q : ℕ)) : ℝ)) := fun j => by
    change ∏ k, gammaRise (α / (((r * q : ℕ)) : ℝ)) (s j k) ≤
      gammaRise (α / (((r * q : ℕ)) : ℝ)) (M j)
    rw [← hrow j]
    exact gammaRise_prod_le _ ha _ _
  have hBeq : ∀ j, (∏ k, Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (s j k : ℝ)) /
      Real.Gamma (α / (((r * q : ℕ)) : ℝ))) =
      Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (M j : ℝ)) /
        Real.Gamma (α / (((r * q : ℕ)) : ℝ)) ↔ IsPureRow M s j := fun j => by
    change (∏ k, gammaRise (α / (((r * q : ℕ)) : ℝ)) (s j k) =
      gammaRise (α / (((r * q : ℕ)) : ℝ)) (M j)) ↔ IsPureRow M s j
    rw [gammaRise_prod_eq_iff _ ha _ _ hr (hrow j)]
    simp only [IsPureRow]
  have hrow_le : ∀ j ∈ (Finset.univ : Finset (Fin q)),
      (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
        ∏ k, Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (s j k : ℝ)) /
          Real.Gamma (α / (((r * q : ℕ)) : ℝ))) ≤
      (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
        (Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (M j : ℝ)) /
          Real.Gamma (α / (((r * q : ℕ)) : ℝ)))) := fun j _ =>
    mul_le_mul_of_nonneg_left (hBle j) (le_of_lt (hApos j))
  have hrow_pos : ∀ j ∈ (Finset.univ : Finset (Fin q)),
      0 < (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
        ∏ k, Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (s j k : ℝ)) /
          Real.Gamma (α / (((r * q : ℕ)) : ℝ))) := fun j _ =>
    mul_pos (hApos j) (hBpos j)
  constructor
  · exact Finset.prod_le_prod₀ (fun j _ => le_of_lt (hrow_pos j (Finset.mem_univ j)))
      hrow_le
  · constructor
    · intro heq
      have hpoint : ∀ j, (Real.Gamma (α / (q : ℝ)) /
          Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
          ∏ k, Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (s j k : ℝ)) /
            Real.Gamma (α / (((r * q : ℕ)) : ℝ))) =
          (Real.Gamma (α / (q : ℝ)) / Real.Gamma (α / (q : ℝ) + (M j : ℝ)) *
            (Real.Gamma (α / (((r * q : ℕ)) : ℝ) + (M j : ℝ)) /
              Real.Gamma (α / (((r * q : ℕ)) : ℝ)))) := by
        by_contra hne
        obtain ⟨j, hjne⟩ := not_forall.mp hne
        have hlt := lt_of_le_of_ne (hrow_le j (Finset.mem_univ j)) hjne
        have hprod_lt := Finset.prod_lt_prod₀
          (fun j _ => hrow_pos j (Finset.mem_univ j))
          hrow_le ⟨j, Finset.mem_univ j, hlt⟩
        exact absurd heq (ne_of_lt hprod_lt)
      intro j
      have hB := mul_left_cancel₀ (ne_of_gt (hApos j)) (hpoint j)
      exact (hBeq j).mp hB
    · intro hpure_all
      apply Finset.prod_congr rfl
      intro j _
      exact congrArg _ ((hBeq j).mpr (hpure_all j))

end WantedExt.Biology.BDeuPurityWanted
