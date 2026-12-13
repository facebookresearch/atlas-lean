/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.Trajectory

/-!
# Exit mass by completed layer
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Completed `k`-transition exit mass: finite sum over the whole product of
transient strings and terminal states of the genuine skeleton weight. -/
noncomputable def completedLayerMass (Q : S → S → ℝ) (U : S → T → ℝ)
    (nu : S → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ s : Fin (k + 1) → S, ∑ j : T,
    skelWeight S T Q U nu ⟨k, s, j⟩

/-- Reindex the countable skeleton sum by length as a natural-number sum of
layer masses. -/
theorem tsum_skelWeight_by_length (Q : S → S → ℝ) (U : S → T → ℝ)
    (nu : S → ℝ) :
    (∑' sk : Skel S T, skelWeight S T Q U nu sk) =
      ∑' k, completedLayerMass S T Q U nu k := by
  classical
  rw [tsum_sigma (fun k (pair : (Fin (k + 1) → S) × T) =>
    skelWeight S T Q U nu ⟨k, pair⟩)]
  apply tsum_congr
  intro k
  have h1 : (∑' b : (Fin (k + 1) → S) × T,
      skelWeight S T Q U nu ⟨k, b⟩)
      = ∑ b : (Fin (k + 1) → S) × T,
        skelWeight S T Q U nu ⟨k, b⟩ :=
    tsum_fintype _
  rw [h1]
  simpa only [completedLayerMass] using
    (Fintype.sum_prod_type
      (fun b : (Fin (k + 1) → S) × T => skelWeight S T Q U nu ⟨k, b⟩))

/-- Finite-horizon conservation: the sum of the first `N` completed layers
equals the initial mass minus the actual survival mass at `N`. -/
theorem completedLayerMass_partial (Q : S → S → ℝ) (U : S → T → ℝ)
    (nu : S → ℝ)
    (hQ : ∀ s s', 0 ≤ Q s s') (hU : ∀ s j, 0 ≤ U s j)
    (hnu : ∀ s, 0 ≤ nu s)
    (hrow : ∀ s, (∑ s', Q s s') + (∑ j, U s j) = 1)
    (N : ℕ) :
    (∑ k ∈ Finset.range N, completedLayerMass S T Q U nu k) =
      ENNReal.ofReal ((∑ i, nu i) - survivalProb S Q nu N) := by
  classical
  set W : ∀ k, (Fin (k + 1) → S) → ℝ :=
    fun k s => nu (s 0) * ∏ ℓ : Fin k, Q (s ℓ.castSucc) (s ℓ.succ) with hW
  set A : ℕ → ℝ := fun k => ∑ s : Fin (k + 1) → S, W k s with hA
  set E : ℕ → ℝ := fun k => ∑ s : Fin (k + 1) → S, ∑ j : T,
    W k s * U (s (Fin.last k)) j with hE
  have hWnn : ∀ k (s : Fin (k + 1) → S), 0 ≤ W k s := by
    intro k s
    simp only [hW]
    exact mul_nonneg (hnu _) (Finset.prod_nonneg fun ℓ _ => hQ _ _)
  have hEnn : ∀ k, 0 ≤ E k := by
    intro k
    simp only [hE]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hWnn k s) (hU _ _)
  have hAeq : ∀ k, A k = survivalProb S Q nu k := by
    intro k
    rfl
  have hA0 : A 0 = ∑ i, nu i := by
    simp only [hA, hW]
    let equiv0 : (Fin (0 + 1) → S) ≃ S :=
      ⟨fun s => s 0, fun a _ => a,
        fun _ => by ext x; fin_cases x; rfl, fun _ => rfl⟩
    have hcongr : ∀ s : Fin (0 + 1) → S,
        (nu (s 0) * ∏ ℓ : Fin 0, Q (s ℓ.castSucc) (s ℓ.succ)) = nu (equiv0 s) := by
      intro s
      simp [equiv0]
    exact Fintype.sum_equiv equiv0 _ _ hcongr
  have hstep : ∀ k, A (k + 1) + E k = A k := by
    intro k
    let ext : ∀ (_s : Fin (k + 1) → S) (a : S), Fin (k + 2) → S :=
      fun s a => Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)
    have hold_prefix : ∀ (s : Fin (k + 1) → S) (a : S) (i : Fin (k + 1)),
        ext s a i.castSucc = s i := by
      intro s a i
      exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) a s i
    have hold_last : ∀ (s : Fin (k + 1) → S) (a : S),
        ext s a (Fin.last (k + 1)) = a := by
      intro s a
      exact Fin.snoc_last (α := fun _ : Fin (k + 1 + 1) => S) a s
    have hsplit : ∀ (s : Fin (k + 1) → S) (a : S),
        W (k + 1) (ext s a) = W k s * Q (s (Fin.last k)) a := by
      intro s a
      simp only [hW]
      have h0 : (ext s a) 0 = s 0 := by
        have h00 : (0 : Fin (k + 1 + 1)) = Fin.castSucc (0 : Fin (k + 1)) := by
          ext; simp
        rw [h00, hold_prefix s a 0]
      rw [h0]
      have hprod := Fin.prod_univ_castSucc
        (fun ℓ : Fin (k + 1) => Q ((ext s a) ℓ.castSucc) ((ext s a) ℓ.succ))
      have hold_eq : (∏ i : Fin k,
            Q ((ext s a) i.castSucc.castSucc) ((ext s a) i.castSucc.succ)) =
          (∏ ℓ : Fin k, Q (s ℓ.castSucc) (s ℓ.succ)) := by
        apply Finset.prod_congr rfl
        intro ℓ _
        have hsucc : ℓ.castSucc.succ = ℓ.succ.castSucc := Fin.succ_castSucc ℓ
        rw [hsucc, hold_prefix s a ℓ.castSucc, hold_prefix s a ℓ.succ]
      have hlast_eq : Q ((ext s a) (Fin.last k).castSucc)
          ((ext s a) (Fin.last k).succ) = Q (s (Fin.last k)) a := by
        have hmid : (ext s a) (Fin.last k).castSucc = s (Fin.last k) :=
          hold_prefix s a (Fin.last k)
        have hfin : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        rw [hmid, hfin, hold_last s a]
      rw [hprod, hold_eq, hlast_eq, mul_assoc]
    have hAeq : A (k + 1) =
        ∑ s : Fin (k + 1) → S, ∑ a : S, W k s * Q (s (Fin.last k)) a := by
      simp only [hA]
      have hEsum := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S))
        (fun p : S × (Fin (k + 1) → S) => W k p.2 * Q (p.2 (Fin.last k)) p.1)
        (fun s' => W (k + 1) s')
        (by intro p; obtain ⟨a, s⟩ := p; exact (hsplit s a).symm)
      rw [← hEsum, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hAeq]
    simp only [hE]
    rw [← Finset.sum_add_distrib]
    have hrow : ∀ s : Fin (k + 1) → S,
        (∑ a : S, W k s * Q (s (Fin.last k)) a) +
        (∑ j : T, W k s * U (s (Fin.last k)) j) = W k s := by
      intro s
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hrow]
      simp [mul_one]
    exact Finset.sum_congr rfl (fun s _ => hrow s)
  have hprod_ofReal : ∀ (k : ℕ) (s : Fin (k + 1) → S),
      (∏ ℓ : Fin k, ENNReal.ofReal (Q (s ℓ.castSucc) (s ℓ.succ))) =
        ENNReal.ofReal (∏ ℓ : Fin k, Q (s ℓ.castSucc) (s ℓ.succ)) :=
    fun k s => (ENNReal.ofReal_prod_of_nonneg (fun ℓ _ => hQ _ _)).symm
  have hlayer : ∀ k, completedLayerMass S T Q U nu k = ENNReal.ofReal (E k) := by
    intro k
    simp only [completedLayerMass, hE]
    have hsk : ∀ (s : Fin (k + 1) → S) (j : T),
        skelWeight S T Q U nu ⟨k, s, j⟩ =
          ENNReal.ofReal (W k s * U (s (Fin.last k)) j) := by
      intro s j
      simp only [skelWeight, hprod_ofReal, hW]
      rw [ENNReal.ofReal_mul
        (mul_nonneg (hnu _) (Finset.prod_nonneg fun ℓ _ => hQ _ _))]
      rw [ENNReal.ofReal_mul (hnu _)]
    calc (∑ s : Fin (k + 1) → S, ∑ j : T, skelWeight S T Q U nu ⟨k, s, j⟩)
        = ∑ s : Fin (k + 1) → S, ∑ j : T,
            ENNReal.ofReal (W k s * U (s (Fin.last k)) j) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro j _
          exact hsk s j
      _ = ∑ s : Fin (k + 1) → S,
            ENNReal.ofReal (∑ j : T, W k s * U (s (Fin.last k)) j) := by
          apply Finset.sum_congr rfl
          intro s _
          exact (ENNReal.ofReal_sum_of_nonneg
            (fun j _ => mul_nonneg (hWnn k s) (hU _ _))).symm
      _ = ENNReal.ofReal (∑ s : Fin (k + 1) → S, ∑ j : T,
            W k s * U (s (Fin.last k)) j) :=
          (ENNReal.ofReal_sum_of_nonneg (fun s _ => Finset.sum_nonneg
            fun j _ => mul_nonneg (hWnn k s) (hU _ _))).symm
  have htel : ∑ k ∈ Finset.range N, E k = A 0 - A N := by
    have hsub : ∑ k ∈ Finset.range N, E k =
        ∑ k ∈ Finset.range N, (A k - A (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      have := hstep k
      linarith
    rw [hsub, Finset.sum_range_sub']
  have hfinite : ∑ k ∈ Finset.range N, completedLayerMass S T Q U nu k =
      ENNReal.ofReal (∑ k ∈ Finset.range N, E k) := by
    calc (∑ k ∈ Finset.range N, completedLayerMass S T Q U nu k)
        = ∑ k ∈ Finset.range N, ENNReal.ofReal (E k) := by
          apply Finset.sum_congr rfl
          intro k _
          exact hlayer k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, E k) :=
          (ENNReal.ofReal_sum_of_nonneg (fun k _ => hEnn k)).symm
  rw [hfinite, htel, hA0]
  congr 1

/-- Global exit-mass upper bound: the total skeleton weight does not exceed
the total initial mass. -/
theorem tsum_skelWeight_le_startMass (Q : S → S → ℝ) (U : S → T → ℝ)
    (nu : S → ℝ)
    (hQ : ∀ s s', 0 ≤ Q s s') (hU : ∀ s j, 0 ≤ U s j)
    (hnu : ∀ s, 0 ≤ nu s)
    (hrow : ∀ s, (∑ s', Q s s') + (∑ j, U s j) = 1) :
    (∑' sk : Skel S T, skelWeight S T Q U nu sk) ≤
      ENNReal.ofReal (∑ i, nu i) := by
  classical
  rw [tsum_skelWeight_by_length S T Q U nu]
  have hsurv : ∀ N, 0 ≤ survivalProb S Q nu N := by
    intro N
    unfold survivalProb
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (hnu _) (Finset.prod_nonneg fun ℓ _ => hQ _ _)
  have hrange : ∀ N, ∑ k ∈ Finset.range N, completedLayerMass S T Q U nu k ≤
      ENNReal.ofReal (∑ i, nu i) := by
    intro N
    rw [completedLayerMass_partial S T Q U nu hQ hU hnu hrow N]
    have hle : (∑ i, nu i) - survivalProb S Q nu N ≤ ∑ i, nu i :=
      sub_le_self _ (hsurv N)
    have hmono : ENNReal.ofReal ((∑ i, nu i) - survivalProb S Q nu N) ≤
        ENNReal.ofReal (∑ i, nu i) :=
      ENNReal.ofReal_le_ofReal hle
    exact hmono
  exact ENNReal.tsum_le_of_sum_range_le hrange

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
