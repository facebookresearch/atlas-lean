/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds

/-!
# Visit-and-return metapopulation SIR equations and reproduction number

The compartments retain their residence labels during visits. This module defines their
SIR equations, the infection and transition matrices, and the reproduction number.

Source: A. Isdory, E. W. Mureithi and D. J. T. Sumpter, "The impact of human mobility on HIV
transmission in Kenya", PLoS ONE 10 (2015), e0142805, Eqs. (1)–(8) and Theorem 1,
https://doi.org/10.1371/journal.pone.0142805.
-/

@[expose] public section

namespace WantedExt.Biology.VisitAndReturnSIRWanted

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Net travel of a compartment indexed by (current location, fixed residence). -/
noncomputable def travel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r : ℝ) (X : ι × ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => if i = j then
    -X (i, i) * ∑ k ∈ Finset.univ.erase i, l k i +
      r * ∑ k ∈ Finset.univ.erase i, X (k, i)
  else l i j * X (j, j) - r * X (i, j)

/-- New infections use all infectives and all people physically present in the region. -/
noncomputable def newInfections {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (S I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => β i * S (i, j) *
    ((∑ k, I (i, k)) / ∑ k, (S (i, k) + I (i, k) + R (i, k)))

/-- Susceptible equations, with recruitment only into the home compartment. -/
noncomputable def susceptibleRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν β : ι → ℝ) (l : Matrix ι ι ℝ) (r μ : ℝ)
    (S I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => (if i = j then ν i else 0) - newInfections β S I R (i, j) +
    travel l r S (i, j) - μ * S (i, j)

/-- Infected equations, including progression and natural and disease mortality. -/
noncomputable def infectedRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ)
    (S I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun p => newInfections β S I R p - γ * I p + travel l r I p - (μ + δ) * I p

/-- Removed equations, with progression, travel, natural and disease-induced mortality. -/
noncomputable def removedRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun p => γ * I p + travel l r R p - (μ + δ) * R p

/-- The infection block for one current location; every column is the same vector. -/
noncomputable def infectionBlock {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (i : ι) : Matrix ι ι ℝ :=
  vecMulVec (fun j => β i * S (i, j) / ∑ k, S (i, k)) (fun _ => 1)

/-- Direct sum of the location blocks, ordered by (location, residence). -/
noncomputable def infectionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  fun (i, j) (a, b) => if i = a then infectionBlock β S i j b else 0

/-- Loss and travel transitions within each fixed residence label. -/
noncomputable def transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  fun (i, j) (a, b) => if (i, j) = (a, b) then
    γ + μ + δ + (if i = j then ∑ k ∈ Finset.univ.erase i, l k i else r)
  else if j = b ∧ a = b then -l i j
  else if j = b ∧ i = j then -r
  else 0

/-- The next-generation reproduction number `ρ(F V⁻¹)` of the visit-and-return SIR model, where
`F` is the infection matrix at the susceptible state `S` and `V` is the transition matrix. -/
noncomputable def reproductionNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) : ℝ :=
  R0 (infectionMatrix β S) (transitionMatrix l r μ δ γ)

/-- Embed regional populations into their home compartments, with no visitors. -/
def atHome {ι : Type*} [DecidableEq ι] (X : ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => if i = j then X i else 0

private theorem infectionBlock_rank {ι : Type*} [Fintype ι] [Nonempty ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (i : ι) (hN : 0 < ∑ k, S (i, k)) :
    (infectionBlock β S i).rank ≤ 1 ∧
      ((∃ j, β i * S (i, j) ≠ 0) → (infectionBlock β S i).rank = 1) := by
  refine ⟨Matrix.rank_vecMulVec_le _ _, ?_⟩
  rintro ⟨j, hj⟩
  let v := fun j => β i * S (i, j) / ∑ k, S (i, k)
  have hv : v ≠ 0 := by
    intro h
    exact (div_ne_zero hj hN.ne') (congrFun h j)
  have hc : Set.range (infectionBlock β S i).col = {v} := by
    have he : (infectionBlock β S i).col = fun _ => v := by
      funext k j
      simp [infectionBlock, Matrix.col, Matrix.vecMulVec, v]
    rw [he, Set.range_const]
  rw [Matrix.rank_eq_finrank_span_cols, hc]
  exact finrank_span_singleton hv

private theorem transition_col_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (a b : ι) :
    ∑ q, transitionMatrix l r μ δ γ q (a, b) = γ + μ + δ := by
  rw [Fintype.sum_prod_type]
  have hs : ∀ i, ∑ j, transitionMatrix l r μ δ γ (i, j) (a, b) =
      transitionMatrix l r μ δ γ (i, b) (a, b) := by
    intro i
    apply Fintype.sum_eq_single b
    intro j hj
    simp [transitionMatrix, Prod.mk.injEq, hj]
  simp_rw [hs]
  by_cases hab : a = b
  · subst a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have he : ∀ i ∈ Finset.univ.erase b,
        transitionMatrix l r μ δ γ (i, b) (b, b) = -l i b := by
      intro i hi
      simp [transitionMatrix, Prod.mk.injEq, (Finset.mem_erase.mp hi).1]
    rw [Finset.sum_congr rfl he]
    simp [transitionMatrix, Finset.sum_neg_distrib]
    ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have he : ∀ i ∈ Finset.univ.erase a,
        transitionMatrix l r μ δ γ (i, b) (a, b) = if i = b then -r else 0 := by
      intro i hi
      simp [transitionMatrix, Prod.mk.injEq, (Finset.mem_erase.mp hi).1, hab]
    rw [Finset.sum_congr rfl he]
    simp [transitionMatrix, hab, Ne.symm hab]

private theorem transition_z {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (hl : ∀ i j, 0 ≤ l i j) (hr : 0 ≤ r) :
    (transitionMatrix l r μ δ γ).IsZMatrix := by
  rintro ⟨i, j⟩ ⟨a, b⟩ hpq
  simp only [transitionMatrix, ite_eq_right hpq]
  split_ifs <;> first | exact neg_nonpos.mpr (hl _ _) | exact neg_nonpos.mpr hr | rfl

private theorem transition_no_travel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (μ δ γ : ℝ) (hl : ∀ i j, i ≠ j → l i j = 0) :
    transitionMatrix l 0 μ δ γ = (γ + μ + δ) • (1 : Matrix (ι × ι) (ι × ι) ℝ) := by
  have hs : ∀ i, ∑ k ∈ Finset.univ.erase i, l k i = 0 := by
    intro i
    apply Finset.sum_eq_zero
    intro k hk
    exact hl k i (Finset.mem_erase.mp hk).1
  ext ⟨i, j⟩ ⟨a, b⟩
  by_cases hpq : (i, j) = (a, b)
  · simp [transitionMatrix, hpq, hs]
  · simp only [transitionMatrix, ite_eq_right hpq, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_zero]
    split_ifs with h
    · have hij : i ≠ j := by
        intro e
        apply hpq
        exact Prod.ext (e.trans (h.1.trans h.2.symm)) h.1
      simp [hl i j hij]
    · simp
    · rfl

private theorem infection_col_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (hN : ∀ a, 0 < ∑ k, S (a, k)) (a b : ι) :
    ∑ p, infectionMatrix β S p (a, b) = β a := by
  rw [Fintype.sum_prod_type]
  simp only [infectionMatrix, infectionBlock, vecMulVec, mul_one, of_apply,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_eq_left]
  rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ (hN a).ne']

private theorem no_travel_reproductionNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (β : ι → ℝ) (S : ι × ι → ℝ) (l : Matrix ι ι ℝ)
    (μ δ γ β₀ : ℝ) (hβ : ∀ i, 0 ≤ β i) (hS : ∀ p, 0 ≤ S p)
    (hN : ∀ a, 0 < ∑ k, S (a, k)) (hκ : 0 < γ + μ + δ)
    (hb : ∀ i, β i = β₀) (hl : ∀ i j, i ≠ j → l i j = 0) :
    reproductionNumber β S l 0 μ δ γ = β₀ / (γ + μ + δ) := by
  let κ := γ + μ + δ
  let F := infectionMatrix β S
  let K := κ⁻¹ • F
  have hV : (transitionMatrix l 0 μ δ γ)⁻¹ = κ⁻¹ • (1 : Matrix (ι × ι) (ι × ι) ℝ) := by
    rw [transition_no_travel l μ δ γ hl]
    let := invertibleOfNonzero hκ.ne'
    rw [Matrix.inv_smul _ _ (by simp)]
    simp [κ, invOf_eq_inv]
  have hk : ∀ p q, 0 ≤ K p q := by
    rintro ⟨i, j⟩ ⟨a, b⟩
    dsimp [K, F, infectionMatrix, infectionBlock, Matrix.vecMulVec]
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr hκ.le)
        (by simpa using div_nonneg (mul_nonneg (hβ i) (hS (i, j))) (hN i).le)
    · simp
  have hsum : ∀ p, ∑ q, Kᵀ p q = β₀ / κ := by
    rintro ⟨a, b⟩
    simp only [Matrix.transpose_apply, K, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, F, infection_col_sum β S hN a b, hb a]
    ring
  have he : spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) = ENNReal.ofReal (β₀ / κ) := by
    have hlo := Matrix.ofReal_inf'_rowSum_le_spectralRadius (K := Kᵀ) (fun p q => hk q p)
    have hhi := Matrix.spectralRadius_le_ofReal_sup'_rowSum (K := Kᵀ) (fun p q => hk q p)
    simp only [hsum, Finset.inf'_const, Finset.sup'_const, Matrix.transpose_map,
      Matrix.spectralRadius_transpose] at hlo hhi
    exact le_antisymm hhi hlo
  have hb₀ : 0 ≤ β₀ := by
    obtain ⟨a⟩ := ‹Nonempty ι›
    simpa [hb a] using hβ a
  unfold reproductionNumber R0
  rw [hV, Matrix.mul_smul, Matrix.mul_one]
  change (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal = β₀ / κ
  rw [he, ENNReal.toReal_ofReal (div_nonneg hb₀ hκ.le)]

private theorem infection_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S I : ι × ι → ℝ) (i j : ι) :
    (infectionMatrix β S *ᵥ I) (i, j) =
      (β i * S (i, j) / ∑ k, S (i, k)) * ∑ k, I (i, k) := by
  simp only [mulVec, dotProduct, infectionMatrix, infectionBlock, vecMulVec,
    mul_one, of_apply, ite_mul, zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
  rw [Finset.mul_sum]

private theorem transition_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (I : ι × ι → ℝ) (i j : ι) :
    (transitionMatrix l r μ δ γ *ᵥ I) (i, j) =
      (γ + μ + δ) * I (i, j) - travel l r I (i, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hs : ∀ a, ∑ b, transitionMatrix l r μ δ γ (i, j) (a, b) * I (a, b) =
      transitionMatrix l r μ δ γ (i, j) (a, j) * I (a, j) := by
    intro a
    apply Fintype.sum_eq_single j
    intro b hb
    simp [transitionMatrix, Prod.mk.injEq, Ne.symm hb]
  simp_rw [hs]
  by_cases hij : i = j
  · subst j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have he : ∀ a ∈ Finset.univ.erase i,
        transitionMatrix l r μ δ γ (i, i) (a, i) * I (a, i) = -r * I (a, i) := by
      intro a ha
      simp [transitionMatrix, Prod.mk.injEq, Ne.symm (Finset.mem_erase.mp ha).1,
        (Finset.mem_erase.mp ha).1]
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum]
    simp [transitionMatrix, travel]
    ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have he : ∀ a ∈ Finset.univ.erase i,
        transitionMatrix l r μ δ γ (i, j) (a, j) * I (a, j) =
          if a = j then -l i j * I (j, j) else 0 := by
      intro a ha
      by_cases haj : a = j
      · subst a
        simp [transitionMatrix, Prod.mk.injEq, hij]
      · simp [transitionMatrix, Prod.mk.injEq, Ne.symm (Finset.mem_erase.mp ha).1,
          hij, haj]
    rw [Finset.sum_congr rfl he]
    simp [transitionMatrix, travel, hij, Ne.symm hij]
    ring

private theorem newInfections_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (hN : ∀ i, 0 < ∑ k, S (i, k)) :
    HasFDerivAt (fun I => newInfections β S I 0)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (infectionMatrix β S))) 0 := by
  apply hasFDerivAt_pi'.mpr
  rintro ⟨i, j⟩
  let t : (ι × ι → ℝ) →L[ℝ] ℝ := ∑ k, ContinuousLinearMap.proj (i, k)
  have ht : HasFDerivAt (fun I : ι × ι → ℝ => ∑ k, I (i, k)) t 0 := by
    convert t.hasFDerivAt (x := 0) using 1
    ext I
    simp [t]
  let N := ∑ k, S (i, k)
  have hd : HasDerivAt (fun x : ℝ => x / (N + x)) (1 / N) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).div
      ((hasDerivAt_const 0 N).add (hasDerivAt_id 0)) (by simpa [N] using (hN i).ne')
    convert h using 1
    · rfl
    · dsimp
      field_simp [N, (hN i).ne']
      ring
  have hd' : HasDerivAt (fun x : ℝ => x / (N + x)) (1 / N)
      ((fun I : ι × ι → ℝ => ∑ k, I (i, k)) 0) := by simpa using hd
  have hh := (hd'.comp_hasFDerivAt 0 ht).const_mul (β i * S (i, j))
  have hf : (fun I : ι × ι → ℝ => newInfections β S I 0 (i, j)) =
      fun I => β i * S (i, j) * ((∑ k, I (i, k)) / (N + ∑ k, I (i, k))) := by
    funext I
    simp [newInfections, N, Finset.sum_add_distrib]
  rw [hf]
  apply hh.congr_fderiv
  ext I
  simp [ContinuousLinearMap.comp_apply, Matrix.toLin'_apply, infection_mulVec,
    t, div_eq_mul_inv, mul_assoc, N]

private theorem infected_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ)
    (hN : ∀ i, 0 < ∑ k, S (i, k)) :
    HasFDerivAt (fun I => infectedRHS β l r μ δ γ S I 0)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (infectionMatrix β S - transitionMatrix l r μ δ γ))) 0 := by
  let v := LinearMap.toContinuousLinearMap (Matrix.toLin' (transitionMatrix l r μ δ γ))
  have hh := (newInfections_derivative β S hN).sub (v.hasFDerivAt (x := 0))
  have hf : (fun I => infectedRHS β l r μ δ γ S I 0) =
      fun I => newInfections β S I 0 - v I := by
    funext I
    funext ⟨i, j⟩
    simp [infectedRHS, v, Matrix.toLin'_apply, transition_mulVec]
    ring
  rw [hf]
  apply hh.congr_fderiv
  ext I ⟨i, j⟩
  simp [v, Matrix.toLin'_apply]

private theorem home_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (a : ι) : ∑ k, atHome x (a, k) = x a := by
  simp [atHome]

private theorem home_equations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → ℝ) (μ δ γ β₀ : ℝ) (s i z : ι → ℝ) :
    susceptibleRHS ν (fun _ => β₀) 0 0 μ (atHome s) (atHome i) (atHome z) =
      atHome (fun a => ν a - β₀ * s a * (i a / (s a + i a + z a)) - μ * s a) ∧
    infectedRHS (fun _ => β₀) 0 0 μ δ γ (atHome s) (atHome i) (atHome z) =
      atHome (fun a => β₀ * s a * (i a / (s a + i a + z a)) -
        γ * i a - (μ + δ) * i a) ∧
    removedRHS 0 0 μ δ γ (atHome i) (atHome z) =
      atHome (fun a => γ * i a - (μ + δ) * z a) := by
  have ht : ∀ X : ι × ι → ℝ, travel 0 0 X = 0 := by
    intro X
    funext ⟨a, b⟩
    simp [travel]
  have hn : ∀ a b, newInfections (fun _ => β₀) (atHome s) (atHome i) (atHome z) (a, b) =
      if a = b then β₀ * s a * (i a / (s a + i a + z a)) else 0 := by
    intro a b
    simp only [newInfections, Finset.sum_add_distrib, home_sum]
    by_cases h : a = b <;> simp [atHome, h]
  refine ⟨?_, ?_, ?_⟩ <;> funext ⟨a, b⟩
  · simp only [susceptibleRHS, hn, ht, Pi.zero_apply, atHome]
    split_ifs <;> simp
  · simp only [infectedRHS, hn, ht, Pi.zero_apply, atHome]
    split_ifs <;> simp
  · simp only [removedRHS, ht, Pi.zero_apply, atHome]
    split_ifs <;> simp

/-- **Visit-and-return SIR linearization and reproduction number.** Regions are finite and
nonempty, rates are nonnegative, and `κ = γ + μ + δ > 0`. The disease-free state is
`(S*, 0, 0)`, with every entry of `S*` nonnegative, positive population in every location and
stationary susceptible equations. Thus `N* = S*`. The infected Jacobian is `F - V`; the location
blocks of `F` have identical columns and rank at most one (exactly one when their column vector is
nonzero). The transition matrix has nonpositive off-diagonal entries and column sums `κ`, is a
nonsingular M-matrix, and has an entrywise nonnegative inverse. Its next-generation reproduction
number is `ρ(F V⁻¹)`.

With no travel between distinct regions (`l i j = 0` for `i ≠ j`, and `r = 0`) and uniform
transmission `β i = β₀` for every region `i`, it equals `β₀ / (γ + μ + δ)`. With no travel
(`l = 0`, `r = 0`) and uniform transmission `β₀`, states with no visitors satisfy the regional
frequency-dependent SIR equations, with natural and disease-induced mortality in both the infected
and removed classes.

The full infection matrix is entrywise nonnegative. The rank dichotomy and the no-travel formula
with the finite region index retained are derived here. The three home-compartment identities are
algebraic: they hold for arbitrary real compartment values, with division by zero defined as zero.

Source: For the model equations, next-generation construction and M-matrix criterion, see A. Isdory,
E. W. Mureithi and D. J. T. Sumpter, "The impact of human mobility on HIV transmission in Kenya",
PLoS ONE 10 (2015), e0142805, Eqs. (1)–(8) and Theorem 1,
https://doi.org/10.1371/journal.pone.0142805. -/
public theorem visitAndReturn_reproductionNumber
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ν β : ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (Sstar : ι × ι → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hβ : ∀ i, 0 ≤ β i) (hl : ∀ i j, 0 ≤ l i j)
    (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hκ : 0 < γ + μ + δ) (hS : ∀ p, 0 ≤ Sstar p)
    (hN : ∀ i, 0 < ∑ k, Sstar (i, k))
    (hDFE : susceptibleRHS ν β l r μ Sstar 0 0 = 0) :
    let F := infectionMatrix β Sstar
    let V := transitionMatrix l r μ δ γ
    HasFDerivAt (fun I => infectedRHS β l r μ δ γ Sstar I 0)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (F - V))) 0 ∧
    (∀ i j k, infectionBlock β Sstar i j k =
      β i * Sstar (i, j) / ∑ q, Sstar (i, q)) ∧
    (∀ i, (infectionBlock β Sstar i).rank ≤ 1 ∧
      ((∃ j, β i * Sstar (i, j) ≠ 0) → (infectionBlock β Sstar i).rank = 1)) ∧
    (∀ p q, 0 ≤ F p q) ∧
    (∀ p, ∑ q, V q p = γ + μ + δ) ∧
    V.IsNonsingularMMatrix ∧ IsUnit V ∧ (∀ p q, 0 ≤ V⁻¹ p q) ∧
    reproductionNumber β Sstar l r μ δ γ =
      (spectralRadius ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ))).toReal ∧
    (∀ β₀ : ℝ, (∀ i, β i = β₀) → (∀ i j, i ≠ j → l i j = 0) → r = 0 →
      reproductionNumber β Sstar l r μ δ γ = β₀ / (γ + μ + δ)) ∧
    (∀ (β₀ : ℝ) (s i z : ι → ℝ),
      susceptibleRHS ν (fun _ => β₀) 0 0 μ (atHome s) (atHome i) (atHome z) =
        atHome (fun a => ν a - β₀ * s a * (i a / (s a + i a + z a)) - μ * s a) ∧
      infectedRHS (fun _ => β₀) 0 0 μ δ γ (atHome s) (atHome i) (atHome z) =
        atHome (fun a => β₀ * s a * (i a / (s a + i a + z a)) -
          γ * i a - (μ + δ) * i a) ∧
      removedRHS 0 0 μ δ γ (atHome i) (atHome z) =
        atHome (fun a => γ * i a - (μ + δ) * z a))
    := by
  have _ := hν
  have _ := hμ
  have _ := hδ
  have _ := hγ
  have _ := hDFE
  let F := infectionMatrix β Sstar
  let V := transitionMatrix l r μ δ γ
  have hcol : ∀ p, ∑ q, V q p = γ + μ + δ := by
    rintro ⟨a, b⟩
    exact transition_col_sum l r μ δ γ a b
  have hz : V.IsZMatrix := transition_z l r μ δ γ hl hr
  have hm : V.IsNonsingularMMatrix := by
    refine ⟨hz, Matrix.isHurwitz_of_sum_col_neg ?_ ?_⟩
    · intro p q hpq
      exact neg_nonneg.mpr (hz p q hpq)
    · intro p
      simpa only [Matrix.neg_apply, Finset.sum_neg_distrib, hcol] using neg_neg_of_pos hκ
  refine ⟨?_, ?_, ?_, ?_, hcol, hm, hm.isUnit, hm.inv_nonneg, rfl, ?_, ?_⟩
  · exact infected_derivative β Sstar l r μ δ γ hN
  · intro i j k
    simp [infectionBlock, Matrix.vecMulVec]
  · intro i
    exact infectionBlock_rank β Sstar i (hN i)
  · rintro ⟨i, j⟩ ⟨a, b⟩
    dsimp [F, infectionMatrix]
    split_ifs
    · simpa [infectionBlock, Matrix.vecMulVec] using
        div_nonneg (mul_nonneg (hβ i) (hS (i, j))) (hN i).le
    · rfl
  · intro β₀ hb hl₀ hr₀
    subst r
    exact no_travel_reproductionNumber β Sstar l μ δ γ β₀ hβ hS hN hκ hb hl₀
  · intro β₀ s i z
    exact home_equations ν μ δ γ β₀ s i z

end WantedExt.Biology.VisitAndReturnSIRWanted
