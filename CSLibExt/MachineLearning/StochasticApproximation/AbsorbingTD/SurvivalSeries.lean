/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.Trajectory

/-!
# Summability of the squared survival series

This module establishes summability of the quadratically weighted survival
probabilities along the transient chain.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Weighted finite paths equal the left row-vector power applied to the endpoint test. -/
theorem weighted_paths_eq_vecMul [DecidableEq S] (C : ChainData S T)
    (ν : S → ℝ) (k : ℕ) (v : S → ℝ) :
    (∑ s : Fin (k + 1) → S, ν (s 0) * (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) *
      v (s (Fin.last k)))
      = ∑ i, Matrix.vecMul ν ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ k) i * v i := by
  classical
  let P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ())
  let w : ∀ k, (Fin (k + 1) → S) → ℝ :=
    fun k s => ν (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)
  let d : ℕ → S → ℝ := fun k => Matrix.vecMul ν (P ^ k)
  change (∑ s : Fin (k + 1) → S, w k s * v (s (Fin.last k))) = ∑ i, d k i * v i
  induction k generalizing v with
  | zero =>
    let e0 : (Fin (0 + 1) → S) ≃ S :=
      ⟨fun s => s 0, fun a _ => a,
        fun s => by ext x; fin_cases x; rfl, fun _ => rfl⟩
    have hlast0eq : Fin.last 0 = (0 : Fin (0 + 1)) := by
      decide
    have hlast0 : ∀ s : Fin (0 + 1) → S,
        s (Fin.last 0) = s 0 := by
      intro s
      exact congrArg s hlast0eq
    have hprod0 : ∀ s : Fin (0 + 1) → S,
        (∏ ℓ : Fin 0,
          C.Q (s ℓ.castSucc) (s ℓ.succ)) = 1 := by
      intro s
      simp
    have hsum : (∑ s : Fin (0 + 1) → S,
        w 0 s * v (s (Fin.last 0)))
        = ∑ a : S, ν a * v a := by
      have hEq := Fintype.sum_equiv e0
        (fun s => w 0 s * v (s (Fin.last 0)))
        (fun a => ν a * v a)
        (by
          intro s
          change w 0 s * v (s (Fin.last 0)) = ν (s 0) * v (s 0)
          simp only [w, hprod0 s, mul_one, hlast0 s])
      exact hEq
    rw [hsum]
    have hd0 : d 0 = ν := by
      simp only [d, pow_zero, Matrix.vecMul_one]
    rw [hd0]
  | succ k ih =>
    let ext : ∀ (s : Fin (k + 1) → S) (a : S),
        Fin (k + 1 + 1) → S :=
      fun s a =>
        Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)
    have hold_prefix : ∀ (s : Fin (k + 1) → S)
        (a : S) (i : Fin (k + 1)),
        ext s a i.castSucc = s i := by
      intro s a i
      exact Fin.snoc_castSucc
        (α := fun _ : Fin (k + 1 + 1) => S) a s i
    have hold_last : ∀ (s : Fin (k + 1) → S) (a : S),
        ext s a (Fin.last (k + 1)) = a := by
      intro s a
      exact Fin.snoc_last
        (α := fun _ : Fin (k + 1 + 1) => S) a s
    have hsplit : ∀ (s : Fin (k + 1) → S) (a : S),
        w (k + 1) (ext s a)
          = w k s * C.Q (s (Fin.last k)) a := by
      intro s a
      simp only [w]
      have h0 : (ext s a) 0 = s 0 := by
        have h00 : (0 : Fin (k + 1 + 1))
            = Fin.castSucc (0 : Fin (k + 1)) := by
          ext; simp
        rw [h00, hold_prefix s a 0]
      rw [h0]
      have hprod := Fin.prod_univ_castSucc
        (fun ℓ : Fin (k + 1) => C.Q ((ext s a) ℓ.castSucc)
          ((ext s a) ℓ.succ))
      have hold_eq : (∏ i : Fin k, C.Q ((ext s a)
          i.castSucc.castSucc) ((ext s a) i.castSucc.succ))
          = (∏ ℓ : Fin k,
            C.Q (s ℓ.castSucc) (s ℓ.succ)) := by
        apply Finset.prod_congr rfl
        intro ℓ _
        have hsucc : ℓ.castSucc.succ
            = ℓ.succ.castSucc := Fin.succ_castSucc ℓ
        rw [hsucc, hold_prefix s a ℓ.castSucc,
          hold_prefix s a ℓ.succ]
      have hlast_eq : C.Q ((ext s a) (Fin.last k).castSucc)
          ((ext s a) (Fin.last k).succ)
          = C.Q (s (Fin.last k)) a := by
        have hmid : (ext s a) (Fin.last k).castSucc
            = s (Fin.last k) :=
          hold_prefix s a (Fin.last k)
        have hfin : (Fin.last k).succ
            = Fin.last (k + 1) := Fin.succ_last k
        rw [hmid, hfin, hold_last s a]
      rw [hprod, hold_eq, hlast_eq, mul_assoc]
    have hreindex : (∑ t : Fin (k + 1 + 1) → S,
        w (k + 1) t * v (t (Fin.last (k + 1))))
        = (∑ s : Fin (k + 1) → S, ∑ a : S,
          w k s * C.Q (s (Fin.last k)) a * v a) := by
      have hE := Fintype.sum_equiv
        (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S))
        (fun p : S × (Fin (k + 1) → S) =>
          (w k p.2 * C.Q (p.2 (Fin.last k)) p.1) * v p.1)
        (fun t => w (k + 1) t * v (t (Fin.last (k + 1))))
        (by
          intro p
          obtain ⟨a, s⟩ := p
          change (w k s * C.Q (s (Fin.last k)) a) * v a =
            w (k + 1) (ext s a) * v ((ext s a) (Fin.last (k + 1)))
          rw [hsplit s a, hold_last s a])
      rw [← hE, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hreindex]
    have hfactor : (∑ s : Fin (k + 1) → S, ∑ a : S,
        w k s * C.Q (s (Fin.last k)) a * v a)
        = ∑ s : Fin (k + 1) → S,
          w k s * ((P.mulVec v) (s (Fin.last k))) := by
      apply Finset.sum_congr rfl
      intro s _
      have hmul : (P.mulVec v) (s (Fin.last k))
          = ∑ a : S, C.Q (s (Fin.last k)) a * v a := by
        simp only [Matrix.mulVec_apply, dotProduct,
          P, transitionMatrix, sspMDP, Matrix.row_apply, Matrix.of_apply]
      rw [hmul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hfactor, ih (P.mulVec v)]
    have hvec : d (k + 1) = Matrix.vecMul (d k) P := by
      simp only [d, pow_succ, Matrix.vecMul_vecMul]
    rw [hvec]
    simpa only [dotProduct] using
      Matrix.dotProduct_mulVec (d k) P v

/-- Survival at a split time equals the row-vector mass weighted by row masses. -/
theorem survival_split_at_time [DecidableEq S] (C : ChainData S T)
    (ν : S → ℝ) (t m : ℕ) :
    survivalProb S C.Q ν (t + m)
      = ∑ i, Matrix.vecMul ν ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ t) i *
        (∑ j, ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ m) i j) := by
  classical
  let P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ())
  have h1 := weighted_paths_eq_vecMul S T C ν (t + m) (fun _ => 1)
  have hsurv : survivalProb S C.Q ν (t + m)
      = ∑ s : Fin (t + m + 1) → S, ν (s 0) * ∏ ℓ : Fin (t + m), C.Q (s ℓ.castSucc) (s ℓ.succ) := by
    simp only [survivalProb]
  have hleft : (∑ s : Fin (t + m + 1) → S, ν (s 0) *
      (∏ ℓ : Fin (t + m), C.Q (s ℓ.castSucc) (s ℓ.succ)) *
      (fun _ : S => (1 : ℝ)) (s (Fin.last (t + m))))
      = survivalProb S C.Q ν (t + m) := by
    rw [hsurv]
    apply Finset.sum_congr rfl
    intro s _
    simp only [mul_one]
  rw [hleft] at h1
  have hpow : (P : Matrix S S ℝ) ^ (t + m) = P ^ t * P ^ m := pow_add P t m
  have hvec : Matrix.vecMul ν (P ^ (t + m)) = Matrix.vecMul (Matrix.vecMul ν (P ^ t)) (P ^ m) := by
    simp only [hpow, Matrix.vecMul_vecMul]
  have hMass : survivalProb S C.Q ν (t + m)
      = ∑ i, Matrix.vecMul ν (P ^ (t + m)) i := by
    simpa only [survivalProb, P, mul_one] using h1
  rw [hvec] at hMass
  rw [hMass]
  have hexpand : (∑ j, Matrix.vecMul (Matrix.vecMul ν (P ^ t)) (P ^ m) j)
      = ∑ j, ∑ i, Matrix.vecMul ν (P ^ t) i * ((P : Matrix S S ℝ) ^ m) i j := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.vecMul_apply, Matrix.col_apply, dotProduct]
  rw [hexpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Each nonnegative row-mass term is bounded by survival at the split time. -/
theorem row_mass_le_survival [DecidableEq S] (C : ChainData S T)
    (ν : S → ℝ) (hν : ∀ s, 0 ≤ ν s)
    (hsub : (sspMDP S T C).Substochastic) (t m : ℕ) (i : S) :
    (Matrix.vecMul ν ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ t)) i *
      (∑ j, ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ m) i j)
      ≤ survivalProb S C.Q ν (t + m) := by
  classical
  let P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ())
  have hpowNN : ∀ n : ℕ, (∀ a b, 0 ≤ ((P : Matrix S S ℝ) ^ n) a b) ∧
      ∀ a, ∑ b, ((P : Matrix S S ℝ) ^ n) a b ≤ 1 :=
    fun n => transitionMatrix_pow_nonneg_and_sum_le hsub (fun _ => ()) n
  have hd_nonneg : ∀ k j, 0 ≤ Matrix.vecMul ν (P ^ k) j := by
    intro k j
    simp only [Matrix.vecMul_apply, dotProduct]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (hν a) ((hpowNN k).1 a j)
  have hr_nonneg : ∀ (n : ℕ) (a : S), 0 ≤ (∑ j, ((P : Matrix S S ℝ) ^ n) a j) := by
    intro n a
    exact Finset.sum_nonneg fun j _ => (hpowNN n).1 a j
  rw [survival_split_at_time S T C ν t m]
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  exact mul_nonneg (hd_nonneg t j) (hr_nonneg m j)

/-- A row mass with positive mass at some prior time t tends to zero. -/
theorem row_mass_tendsto_zero_of_pos [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (hsub : (sspMDP S T C).Substochastic) (t : ℕ) (i : S)
    (ht : 0 < Matrix.vecMul C.mu ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ t) i) :
    Tendsto (fun m => ∑ j,
      ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ m) i j) atTop (𝓝 0) := by
  classical
  let P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ())
  have hpowNN : ∀ n : ℕ, (∀ a b, 0 ≤ ((P : Matrix S S ℝ) ^ n) a b) ∧
      ∀ a, ∑ b, ((P : Matrix S S ℝ) ^ n) a b ≤ 1 :=
    fun n => transitionMatrix_pow_nonneg_and_sum_le hsub (fun _ => ()) n
  have hr_nonneg : ∀ m : ℕ, 0 ≤ (∑ j, ((P : Matrix S S ℝ) ^ m) i j) :=
    fun m => Finset.sum_nonneg fun j _ => (hpowNN m).1 i j
  have hle : ∀ m : ℕ, (∑ j, ((P : Matrix S S ℝ) ^ m) i j)
      ≤ survivalProb S C.Q C.mu (t + m) / (Matrix.vecMul C.mu (P ^ t) i) := by
    intro m
    have h1 : (Matrix.vecMul C.mu (P ^ t) i) * (∑ j, ((P : Matrix S S ℝ) ^ m) i j)
        ≤ survivalProb S C.Q C.mu (t + m) :=
      row_mass_le_survival S T C C.mu h.mu_nonneg hsub t m i
    have hc : (0 : ℝ) < Matrix.vecMul C.mu (P ^ t) i := ht
    rw [le_div_iff₀ hc]
    simpa only [mul_comm] using h1
  have hlim0 : Tendsto
      (fun m : ℕ => survivalProb S C.Q C.mu (t + m) / (Matrix.vecMul C.mu (P ^ t) i))
      atTop (𝓝 0) := by
    have hs : Tendsto (fun m : ℕ => t + m) atTop atTop := by
      simpa only [Nat.add_comm t] using Filter.tendsto_add_atTop_nat t
    have hcomp : Tendsto (fun m : ℕ => survivalProb S C.Q C.mu (t + m)) atTop (𝓝 0) :=
      habs.comp hs
    have := hcomp.div_const (Matrix.vecMul C.mu (P ^ t) i)
    simpa using this
  exact squeeze_zero hr_nonneg hle hlim0

/-- A row mass at an accessible state tends to zero via its finite witness. -/
theorem row_mass_tendsto_zero_of_accessible [DecidableEq S] (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (hsub : (sspMDP S T C).Substochastic) (i : S) (hi : Accessible S T C i) :
    Tendsto (fun m => ∑ j,
      ((transitionMatrix (sspMDP S T C) (fun _ => ())) ^ m) i j) atTop (𝓝 0) := by
  classical
  let P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ())
  obtain ⟨k, s, hs, hspos⟩ := hi
  have h1 := weighted_paths_eq_vecMul S T C C.mu k
    (fun j => if j = i then (1 : ℝ) else 0)
  have hval : (∑ a, Matrix.vecMul C.mu (P ^ k) a * (if a = i then (1 : ℝ) else 0))
      = Matrix.vecMul C.mu (P ^ k) i := by
    simp
  rw [hval] at h1
  have hterm_nonneg : ∀ s' : Fin (k + 1) → S,
      0 ≤ C.mu (s' 0) * (∏ ℓ : Fin k, C.Q (s' ℓ.castSucc) (s' ℓ.succ)) *
        (if s' (Fin.last k) = i then (1 : ℝ) else 0) := by
    intro s'
    apply mul_nonneg
    · exact mul_nonneg (h.mu_nonneg _)
        (Finset.prod_nonneg fun ℓ _ => h.Q_nonneg _ _)
    · split <;> norm_num
  have hwit : C.mu (s 0) * (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) *
      (if s (Fin.last k) = i then (1 : ℝ) else 0)
      = C.mu (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ) := by
    rw [hs]
    simp
  have hpos : 0 < Matrix.vecMul C.mu (P ^ k) i := by
    rw [← h1]
    calc 0 < C.mu (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ) := hspos
      _ = C.mu (s 0) * (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) *
          (if s (Fin.last k) = i then (1 : ℝ) else 0) := hwit.symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun s' : Fin (k + 1) → S => C.mu (s' 0) *
          (∏ ℓ : Fin k, C.Q (s' ℓ.castSucc) (s' ℓ.succ)) *
          (if s' (Fin.last k) = i then (1 : ℝ) else 0))
        (s := Finset.univ) (fun s' _ => hterm_nonneg s') (Finset.mem_univ s)
  exact row_mass_tendsto_zero_of_pos S T C h habs hsub k i hpos

/-- Summability of the quadratically weighted survival probabilities. -/
theorem summable_sq_survival (C : ChainData S T)
    (h : IsAbsorbingModel S T C) (habs : IsAbsorbing S C.Q C.mu)
    (hsub : (sspMDP S T C).Substochastic) :
    Summable (fun k : ℕ => ((((k + 1 : ℕ)) : ℝ)) ^ 2 * survivalProb S C.Q C.mu k) := by
  classical
  let P : Matrix S S ℝ := transitionMatrix (sspMDP S T C) (fun _ => ())
  let d : ℕ → S → ℝ := fun k => Matrix.vecMul C.mu (P ^ k)
  let A : ℕ → ℝ := fun k => ∑ i, d k i
  let w : ∀ k, (Fin (k + 1) → S) → ℝ :=
    fun k s => C.mu (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)
  have hWeightedPaths :
      ∀ (k : ℕ) (v : S → ℝ),
        (∑ s : Fin (k + 1) → S, w k s * v (s (Fin.last k)))
          = ∑ i, d k i * v i
    := by
    intro k v
    have h1 := weighted_paths_eq_vecMul S T C C.mu k v
    simpa only [w, d] using h1
  have hA_eq_surv : ∀ k, A k = survivalProb S C.Q C.mu k := by
    intro k
    have h1 := hWeightedPaths k (fun _ => 1)
    have hsurv : survivalProb S C.Q C.mu k = ∑ s : Fin (k + 1) → S, w k s := by
      simp only [survivalProb, w]
    rw [hsurv]
    simpa only [mul_one] using h1.symm
  have hReachableBlock : ∃ N : ℕ, 0 < N ∧ ∀ k, A (k + N) ≤ 1 / 2 * A k := by
    classical
    have hpowNN : ∀ m : ℕ, (∀ a b, 0 ≤ ((P : Matrix S S ℝ) ^ m) a b) ∧
        ∀ a, ∑ b, ((P : Matrix S S ℝ) ^ m) a b ≤ 1 := by
      intro m
      exact transitionMatrix_pow_nonneg_and_sum_le hsub (fun _ => ()) m
    have hd_nonneg : ∀ k i, 0 ≤ d k i := by
      intro k i
      simp only [d, P, Matrix.vecMul_apply, dotProduct]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (h.mu_nonneg j) ((hpowNN k).1 j i)
    let r : ℕ → S → ℝ := fun m i => ∑ j, ((P : Matrix S S ℝ) ^ m) i j
    have hident : ∀ t m, A (t + m) = ∑ i, d t i * r m i := by
      intro t m
      calc A (t + m) = survivalProb S C.Q C.mu (t + m) := hA_eq_surv (t + m)
        _ = ∑ i, d t i * r m i := survival_split_at_time S T C C.mu t m
    set R : Finset S := Finset.univ.filter (fun i => ∃ t, 0 < d t i) with hR
    have hmemR : ∀ i, i ∈ R ↔ ∃ t, 0 < d t i := by
      intro i
      simp [hR]
    have hper : ∀ i ∈ R, ∃ N : ℕ, ∀ m, N ≤ m → r m i ≤ 1 / 2 := by
      intro i hi
      obtain ⟨t, ht⟩ := (hmemR i).mp hi
      have hlim0 : Tendsto (r · i) atTop (𝓝 0) :=
        row_mass_tendsto_zero_of_pos S T C h habs hsub t i ht
      have hev : ∀ᶠ m in atTop, r m i < 1 / 2 :=
        hlim0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      obtain ⟨N, hN⟩ := (eventually_atTop.mp hev)
      exact ⟨N, fun m hm => le_of_lt (hN m hm)⟩
    have hev_each : ∀ i ∈ R, ∀ᶠ m in atTop, r m i ≤ 1 / 2 := by
      intro i hi
      obtain ⟨N, hN⟩ := hper i hi
      exact eventually_atTop.mpr ⟨N, fun m hm => hN m hm⟩
    have hall : ∀ᶠ m in atTop, ∀ i ∈ R, r m i ≤ 1 / 2 := by
      rw [Finset.eventually_all]
      exact hev_each
    obtain ⟨N, hNR, hNpos⟩ := (hall.and (eventually_ge_atTop 1)).exists
    refine ⟨N, hNpos, fun k => ?_⟩
    have hterm : ∀ i ∈ (Finset.univ : Finset S), d k i * r N i ≤ d k i * (1 / 2) := by
      intro i _
      by_cases hiR : i ∈ R
      · exact mul_le_mul_of_nonneg_left (hNR i hiR) (hd_nonneg k i)
      · have hd0 : d k i = 0 := by
          have hnot : ¬ (0 < d k i) := fun hlt => hiR ((hmemR i).mpr ⟨k, hlt⟩)
          have hnn := hd_nonneg k i
          linarith
        simp [hd0]
    calc A (k + N) = ∑ i, d k i * r N i := hident k N
      _ ≤ ∑ i, d k i * (1 / 2) := Finset.sum_le_sum hterm
      _ = (∑ i, d k i) * (1 / 2) := by rw [← Finset.sum_mul]
      _ = 1 / 2 * A k := by simp only [A]; ring
  have hSeries : Summable (fun k : ℕ => ((((k + 1 : ℕ)) : ℝ)) ^ 2 * A k) := by
    obtain ⟨N, hNpos, hBlock⟩ := hReachableBlock
    have hNne : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hNpos⟩
    have hw_nonneg : ∀ k (s : Fin (k + 1) → S), 0 ≤ w k s := by
      intro k s
      simp only [w]
      exact mul_nonneg (h.mu_nonneg _)
        (Finset.prod_nonneg fun ℓ _ => h.Q_nonneg _ _)
    have hAeqW : ∀ k, A k = ∑ s : Fin (k + 1) → S, w k s := by
      intro k
      have h1 := hWeightedPaths k (fun _ => 1)
      simpa using h1.symm
    have hA_nonneg : ∀ k, 0 ≤ A k := by
      intro k
      rw [hAeqW k]
      exact Finset.sum_nonneg fun s _ => hw_nonneg k s
    have hGeom : ∀ (q : ℕ) (r : Fin N),
        A (q * N + r.val) ≤ (1 / 2 : ℝ) ^ q * A r.val := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hstep := hBlock (q * N + r.val)
        have heq : (q + 1) * N + r.val = (q * N + r.val) + N := by ring
        rw [heq]
        calc A ((q * N + r.val) + N) ≤ 1 / 2 * A (q * N + r.val) := hstep
          _ ≤ 1 / 2 * ((1 / 2 : ℝ) ^ q * A r.val) :=
              mul_le_mul_of_nonneg_left (ih r) (by norm_num)
          _ = (1 / 2 : ℝ) ^ (q + 1) * A r.val := by ring
    have hcast : ∀ (q : ℕ) (r : Fin N),
        (((q * N + r.val + 1 : ℕ) : ℝ)) ≤ (N : ℝ) * ((q : ℝ) + 1) := by
      intro q r
      have hr : r.val + 1 ≤ N := r.isLt
      have hle : q * N + r.val + 1 ≤ N * (q + 1) := by
        calc q * N + r.val + 1 ≤ q * N + N := Nat.add_le_add_left hr _
          _ = N * (q + 1) := by ring
      calc (((q * N + r.val + 1 : ℕ) : ℝ)) ≤ (((N * (q + 1) : ℕ)) : ℝ) :=
            Nat.cast_le.mpr hle
        _ = (N : ℝ) * ((q : ℝ) + 1) := by push_cast; ring
    have hsq : ∀ (q : ℕ) (r : Fin N),
        (((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 ≤ ((N : ℝ) * ((q : ℝ) + 1)) ^ 2 := by
      intro q r
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hcast q r) 2
    have hGnonneg : ∀ (q : ℕ) (r : Fin N),
        0 ≤ ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val)) := by
      intro q r
      exact mul_nonneg (sq_nonneg _) (hA_nonneg _)
    have hterm : ∀ (q : ℕ) (r : Fin N),
        ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val))
          ≤ (N : ℝ) ^ 2 * A r.val * ((((q : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ q)) := by
      intro q r
      have hA := hGeom q r
      have hs := hsq q r
      have hNN : (0 : ℝ) ≤ ((N : ℝ) * ((q : ℝ) + 1)) ^ 2 := sq_nonneg _
      have h1 : ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val))
          ≤ (((N : ℝ) * ((q : ℝ) + 1)) ^ 2 * ((1 / 2 : ℝ) ^ q * A r.val)) := by
        exact mul_le_mul hs hA (hA_nonneg _) hNN
      calc ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val))
          ≤ (((N : ℝ) * ((q : ℝ) + 1)) ^ 2 * ((1 / 2 : ℝ) ^ q * A r.val)) := h1
        _ = (N : ℝ) ^ 2 * A r.val * ((((q : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ q)) := by ring
    have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hg0 : Summable (fun q : ℕ => ((q : ℝ)) ^ 0 * (1 / 2 : ℝ) ^ q) :=
      summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
    have hg1 : Summable (fun q : ℕ => ((q : ℝ)) ^ 1 * (1 / 2 : ℝ) ^ q) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hg2 : Summable (fun q : ℕ => ((q : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ q) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
    have hquad : Summable (fun q : ℕ => (((q : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ q)) := by
      have heq : (fun q : ℕ => (((q : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ q))
          = (fun q : ℕ => ((q : ℝ) ^ 2 * (1 / 2 : ℝ) ^ q)
            + 2 * (((q : ℝ)) ^ 1 * (1 / 2 : ℝ) ^ q)
            + (((q : ℝ)) ^ 0 * (1 / 2 : ℝ) ^ q)) := by
        funext q
        simp [pow_zero, pow_one]
        ring
      rw [heq]
      exact ((hg2.add (hg1.mul_left 2)).add hg0)
    have hR : ∀ r : Fin N,
        Summable (fun q : ℕ =>
          ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val))) := by
      intro r
      refine Summable.of_nonneg_of_le (fun q => hGnonneg q r) (fun q => hterm q r) ?_
      exact hquad.mul_left ((N : ℝ) ^ 2 * A r.val)
    have hOuter : Summable (fun q : ℕ => ∑ r : Fin N,
        ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val))) :=
      summable_sum (fun r _ => hR r)
    have hfin : ∀ q : ℕ, Summable (fun r : Fin N =>
        ((((q * N + r.val + 1 : ℕ) : ℝ)) ^ 2 * A (q * N + r.val))) :=
      fun q => Summable.of_finite
    have hprod : Summable (fun p : ℕ × Fin N =>
        ((((p.1 * N + p.2.val + 1 : ℕ) : ℝ)) ^ 2 * A (p.1 * N + p.2.val))) := by
      refine (summable_prod_of_nonneg (fun p => hGnonneg p.1 p.2)).mpr ⟨hfin, ?_⟩
      simpa [tsum_fintype] using hOuter
    have htarget : ((fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ 2 * A k)
          ∘ (Nat.divModEquiv N).symm)
        = (fun p : ℕ × Fin N =>
          ((((p.1 * N + p.2.val + 1 : ℕ) : ℝ)) ^ 2 * A (p.1 * N + p.2.val))) := by
      funext p
      simp only [Function.comp_apply, Nat.divModEquiv_symm_apply]
    rw [← htarget] at hprod
    have hnat : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ 2 * A k) :=
      ((Nat.divModEquiv N).symm.summable_iff).mp hprod
    simpa only [Nat.cast_add, Nat.cast_one] using hnat
  exact hSeries.congr (fun k => by rw [hA_eq_surv k])

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
