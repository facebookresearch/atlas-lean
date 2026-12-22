/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.SkeletonMarginal
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.DiracIncrementMoment
public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.DiracRestartMoment
public import Mathlib

/-!
# Companion tests for raw full-episode TD(0) on absorbing chains

Client of the actual production interface in
`Cslib.MachineLearning.StochasticApproximation.AbsorbingTD`:
a two-state chain pins the genuine `skelWeight` / `episodeLaw` mass of one
skeleton, the real `pathIncrement` / `tdIterate` values on its canonical
episode, and a contrasting one-transition-at-a-time overwrite comparator;
a three-state chain with two distinguishable terminal laws pins the
model-derived value, mean visits, positive noise of the actual increment,
arbitrarily long completed paths, and the `k = 0` return coordinate; a fixed
deterministic schedule instantiates the real almost-sure convergence theorem;
a one-state control shows variance one with a positive-probability zero
realization.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AbsorbingTD

namespace Cslib.MachineLearning.AbsorbingTDTests

/-! ### Two-state chain: one terminal, start mass at 0 -/

/-- Two transient states `0, 1`, one terminal; `Q = [[0, 1/2], [1, 0]]`. -/
noncomputable def twoChain : ChainData (Fin 2) Unit where
  Q := fun s s' => if s = 0 ∧ s' = 1 then 1 / 2 else if s = 1 ∧ s' = 0 then 1 else 0
  U := fun s _ => if s = 0 then 1 / 2 else 0
  mu := fun s => if s = 0 then 1 else 0
  rho := fun _ => Measure.dirac (0 : ℝ)

/-- Row `Q (1, 0) = 1`: the documented second-row value. -/
theorem twoChain_row : twoChain.Q 1 0 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [twoChain, h10]

/-- Genuine model obligations for the two-state chain. -/
theorem twoChain_model : IsAbsorbingModel (Fin 2) Unit twoChain := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s'
    dsimp only [twoChain]
    split_ifs <;> norm_num
  · intro s j
    dsimp only [twoChain]
    split_ifs <;> norm_num
  · intro s
    dsimp only [twoChain]
    split_ifs <;> norm_num
  · intro s
    fin_cases s
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_two]
      simp only [twoChain, Fintype.sum_unique]
      simp [h01]
      norm_num
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_two]
      simp only [twoChain, Fintype.sum_unique]
      simp [h01, h10]
  · rw [Fin.sum_univ_two]
    simp [twoChain]
  · intro j
    cases j
    simpa [twoChain] using (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  · intro j _
    cases j
    simp [twoChain]

/-- Absorption of the two-state chain from its start law. -/
theorem twoChain_absorbing : IsAbsorbing (Fin 2) twoChain.Q twoChain.mu := by
  unfold IsAbsorbing survivalProb
  classical
  set z : Fin 2 → ℝ := fun s => if s = 0 then 1 else 3 / 2 with hz
  have hz0 : z 0 = 1 := by simp [hz]
  have hz1v : z 1 = 3 / 2 := by simp [hz, show (1 : Fin 2) ≠ 0 by decide]
  have hz_ge : ∀ s, 1 ≤ z s := by
    intro s
    by_cases h : s = 0
    · simp [hz, h]
    · have hzs : z s = 3 / 2 := by simp [hz, h]
      rw [hzs]
      norm_num
  have hQ00 : twoChain.Q 0 0 = 0 := by simp [twoChain]
  have hQ01 : twoChain.Q 0 1 = 1 / 2 := by simp [twoChain]
  have hQ10 : twoChain.Q 1 0 = 1 := twoChain_row
  have hQ11 : twoChain.Q 1 1 = 0 := by
    have h11 : (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 := ⟨rfl, rfl⟩
    simp only [twoChain]
    have e1 : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1) := by
      simp [show (1 : Fin 2) ≠ 0 by decide]
    have e2 : ¬ ((1 : Fin 2) = 1 ∧ (1 : Fin 2) = 0) := by
      simp [show (1 : Fin 2) ≠ 0 by decide]
    simp
  have hQz0 : ∑ a : Fin 2, twoChain.Q 0 a * z a = 3 / 4 := by
    rw [Fin.sum_univ_two, hQ00, hQ01, hz0, hz1v]
    norm_num
  have hQz1 : ∑ a : Fin 2, twoChain.Q 1 a * z a = 1 := by
    rw [Fin.sum_univ_two, hQ10, hQ11, hz0, hz1v]
    norm_num
  have hbound : ∀ s : Fin 2, ∑ a : Fin 2, twoChain.Q s a * z a ≤ 3 / 4 * z s := by
    intro s
    fin_cases s
    · change ∑ a : Fin 2, twoChain.Q 0 a * z a ≤ 3 / 4 * z 0
      rw [hQz0, hz0]
      norm_num
    · change ∑ a : Fin 2, twoChain.Q 1 a * z a ≤ 3 / 4 * z 1
      rw [hQz1, hz1v]
      norm_num
  have hmu0 : twoChain.mu 0 = 1 := by simp [twoChain]
  have hmu1 : twoChain.mu 1 = 0 := by simp [twoChain]
  have hQnn : ∀ s s', 0 ≤ twoChain.Q s s' := by
    intro s s'
    dsimp only [twoChain]
    split_ifs <;> norm_num
  have hmun : ∀ s, 0 ≤ twoChain.mu s := by
    intro s
    dsimp only [twoChain]
    split_ifs <;> norm_num
  set W : ∀ k, (Fin (k + 1) → Fin 2) → ℝ :=
    fun k s => twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ) with hW
  have hWnn : ∀ k (s : Fin (k + 1) → Fin 2), 0 ≤ W k s := by
    intro k s
    rw [hW]
    simp only
    exact mul_nonneg (hmun _) (Finset.prod_nonneg fun ℓ _ => hQnn _ _)
  set B : ℕ → ℝ :=
    fun k => ∑ s : Fin (k + 1) → Fin 2, W k s * z (s (Fin.last k)) with hB
  have hB0 : B 0 = 1 := by
    have hsum : B 0 = ∑ s : Fin 2, twoChain.mu s * z s := by
      rw [hB]
      simp only
      let equiv0 : (Fin (0 + 1) → Fin 2) ≃ Fin 2 :=
        ⟨fun s => s 0, fun a _ => a, fun _ => by ext x; fin_cases x; rfl, fun _ => rfl⟩
      have harg : ∀ s : Fin (0 + 1) → Fin 2,
          W 0 s * z (s (Fin.last 0)) = twoChain.mu (s 0) * z (s 0) := by
        intro s
        have hlast : Fin.last 0 = (0 : Fin (0 + 1)) := by decide
        rw [hlast]
        rw [hW]
        simp
      have hE := Fintype.sum_equiv equiv0
        (fun s => W 0 s * z (s (Fin.last 0)))
        (fun a => twoChain.mu a * z a) harg
      simpa using hE
    rw [hsum, Fin.sum_univ_two, hmu0, hmu1, hz0, hz1v]
    norm_num
  have hstep : ∀ k, B (k + 1) ≤ 3 / 4 * B k := by
    intro k
    have hext : ∀ (s : Fin (k + 1) → Fin 2) (a : Fin 2),
        W (k + 1) (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) =
          W k s * twoChain.Q (s (Fin.last k)) a := by
      intro s a
      simp only [hW]
      have h0 : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) 0 = s 0 := by
        have h00 : (0 : Fin (k + 1 + 1)) = Fin.castSucc (0 : Fin (k + 1)) := by
          ext; simp
        rw [h00]
        exact Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => Fin 2) a s 0
      rw [h0]
      have hprod := Fin.prod_univ_castSucc
        (fun ℓ : Fin (k + 1) => twoChain.Q
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) ℓ.castSucc)
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) ℓ.succ))
      have hold_eq : (∏ i : Fin k, twoChain.Q
            ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) i.castSucc.castSucc)
            ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) i.castSucc.succ)) =
          (∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ)) := by
        apply Finset.prod_congr rfl
        intro ℓ _
        have hsucc : ℓ.castSucc.succ = ℓ.succ.castSucc := Fin.succ_castSucc ℓ
        have h1 :
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s))
              ℓ.castSucc.castSucc = s ℓ.castSucc :=
          Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => Fin 2) a s
            ℓ.castSucc
        have h2 :
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s))
              ℓ.succ.castSucc = s ℓ.succ :=
          Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => Fin 2) a s
            ℓ.succ
        rw [hsucc, h1, h2]
      have hlast_eq : twoChain.Q
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) (Fin.last k).castSucc)
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) (Fin.last k).succ) =
          twoChain.Q (s (Fin.last k)) a := by
        have hmid :
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s))
              (Fin.last k).castSucc = s (Fin.last k) :=
          Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => Fin 2) a s
            (Fin.last k)
        have hfin : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        have hlastEq :
            (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s))
              (Fin.last (k + 1)) = a :=
          Fin.snoc_last (α := fun _ : Fin (k + 1 + 1) => Fin 2) a s
        rw [hmid, hfin, hlastEq]
      rw [hprod, hold_eq, hlast_eq, mul_assoc]
    have hlast_new : ∀ (s : Fin (k + 1) → Fin 2) (a : Fin 2),
        (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2) (a, s)) (Fin.last (k + 1)) = a :=
      fun s a => Fin.snoc_last (α := fun _ : Fin (k + 1 + 1) => Fin 2) a s
    have hBsplit : B (k + 1) =
        ∑ s : Fin (k + 1) → Fin 2, ∑ a : Fin 2,
          W k s * twoChain.Q (s (Fin.last k)) a * z a := by
      rw [hB]
      simp only
      have hE := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => Fin 2))
        (fun p : Fin 2 × (Fin (k + 1) → Fin 2) =>
          W k p.2 * twoChain.Q (p.2 (Fin.last k)) p.1 * z p.1)
        (fun s' => W (k + 1) s' * z (s' (Fin.last (k + 1))))
        (by intro p; obtain ⟨a, s⟩ := p; rw [hext s a, hlast_new s a])
      rw [← hE, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [hBsplit]
    have hinner : ∀ s : Fin (k + 1) → Fin 2,
        (∑ a : Fin 2, W k s * twoChain.Q (s (Fin.last k)) a * z a) ≤
          W k s * (3 / 4 * z (s (Fin.last k))) := by
      intro s
      have hfac : (∑ a : Fin 2, W k s * twoChain.Q (s (Fin.last k)) a * z a) =
          W k s * (∑ a : Fin 2, twoChain.Q (s (Fin.last k)) a * z a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (hbound _) (hWnn k s)
    calc ∑ s : Fin (k + 1) → Fin 2, ∑ a : Fin 2,
            W k s * twoChain.Q (s (Fin.last k)) a * z a
          ≤ ∑ s : Fin (k + 1) → Fin 2, W k s * (3 / 4 * z (s (Fin.last k))) :=
          Finset.sum_le_sum fun s _ => hinner s
      _ = 3 / 4 * B k := by
          rw [hB]
          simp only
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
  have hsurv_le : ∀ k, (∑ s : Fin (k + 1) → Fin 2,
      twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ)) ≤ B k := by
    intro k
    rw [hB]
    simp only
    apply Finset.sum_le_sum
    intro s _
    have hWs : W k s =
        twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ) := rfl
    rw [hWs]
    have h1 : 1 ≤ z (s (Fin.last k)) := hz_ge _
    have hnn : 0 ≤ twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ) :=
      mul_nonneg (hmun _) (Finset.prod_nonneg fun ℓ _ => hQnn _ _)
    calc twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ)
          = (twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ)) * 1 := by ring
      _ ≤ (twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ)) *
          z (s (Fin.last k)) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = W k s * z (s (Fin.last k)) := by rw [hW]
  have hBpow : ∀ k, B k ≤ (3 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => rw [hB0]; simp
    | succ n ih =>
      calc B (n + 1) ≤ 3 / 4 * B n := hstep n
        _ ≤ 3 / 4 * (3 / 4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ']
  have hpow0 : Tendsto (fun k : ℕ => ((3 / 4 : ℝ)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnn_surv : ∀ k, 0 ≤ (∑ s : Fin (k + 1) → Fin 2,
      twoChain.mu (s 0) * ∏ ℓ : Fin k, twoChain.Q (s ℓ.castSucc) (s ℓ.succ)) := by
    intro k
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (hmun _) (Finset.prod_nonneg fun ℓ _ => hQnn _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
    (fun k => hnn_surv k) (fun k => le_trans (hsurv_le k) (hBpow k))

/-- Completed skeleton `0, 1, 0` with exit: `k = 2`, string `![0, 1, 0]`. -/
noncomputable def twoSkel : Skel (Fin 2) Unit := ⟨2, ![0, 1, 0], ()⟩

/-- Canonical first episode: skeleton `0, 1, 0` with terminal outcome `0`. -/
noncomputable def twoEp : Episode (Fin 2) Unit := (twoSkel, 0)

/-- Constant stream repeating the canonical first episode. -/
noncomputable def twoOmega : ℕ → Episode (Fin 2) Unit := fun _ => twoEp

/-- The skeleton has mass `1/4` under the genuine `μ`-weight / `U` / `Q` product. -/
theorem twoSkel_weight :
    skelWeight (Fin 2) Unit twoChain.Q twoChain.U twoChain.mu twoSkel = 1 / 4 := by
  have hmu : twoChain.mu 0 = 1 := by simp [twoChain]
  have hQ01 : twoChain.Q 0 1 = 1 / 2 := by simp [twoChain]
  have hU : twoChain.U 0 () = 1 / 2 := by simp [twoChain]
  have h0a : ((![0, 1, 0] : Fin 3 → Fin 2) ((0 : Fin 2).castSucc)) = 0 := by decide
  have h0b : ((![0, 1, 0] : Fin 3 → Fin 2) ((0 : Fin 2).succ)) = 1 := by decide
  have h1a : ((![0, 1, 0] : Fin 3 → Fin 2) ((1 : Fin 2).castSucc)) = 1 := by decide
  have h1b : ((![0, 1, 0] : Fin 3 → Fin 2) ((1 : Fin 2).succ)) = 0 := by decide
  have hlast : ((![0, 1, 0] : Fin 3 → Fin 2) (Fin.last 2)) = 0 := by decide
  have hs0 : ((![0, 1, 0] : Fin 3 → Fin 2) 0) = 0 := by decide
  unfold skelWeight twoSkel
  dsimp only
  rw [Fin.prod_univ_two, h0a, h0b, h1a, h1b, hs0, hlast, hmu, hQ01, twoChain_row, hU]
  simp [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hprod : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
  have hmul := (ENNReal.mul_inv (a := (2 : ℝ≥0∞)) (b := (2 : ℝ≥0∞))
    (Or.inl h2ne0) (Or.inl h2netop)).symm
  rw [hprod] at hmul
  exact hmul

/-- The complete `episodeLaw` measure of this skeleton paired with the whole return space is `1/4`. -/
theorem twoSkel_episodeLaw :
    episodeLaw (Fin 2) Unit twoChain twoChain.mu ({twoSkel} ×ˢ Set.univ) = 1 / 4 := by
  have hmeas : MeasurableSet (({twoSkel} : Set (Skel (Fin 2) Unit)) ×ˢ (Set.univ : Set ℝ)) :=
    MeasurableSet.prod (s := ({twoSkel} : Set (Skel (Fin 2) Unit)))
      (t := (Set.univ : Set ℝ)) trivial MeasurableSet.univ
  have hzero : ∀ sk : Skel (Fin 2) Unit, sk ≠ twoSkel →
      (skelWeight (Fin 2) Unit twoChain.Q twoChain.U twoChain.mu sk •
        MeasureTheory.Measure.map (fun y : ℝ => (sk, y)) (twoChain.rho sk.2.2))
        (({twoSkel} : Set (Skel (Fin 2) Unit)) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    intro sk hne
    have hpair : Measurable (fun y : ℝ => (sk, y)) :=
      measurable_const.prodMk measurable_id
    have hpre : (fun y : ℝ => (sk, y)) ⁻¹'
        (({twoSkel} : Set (Skel (Fin 2) Unit)) ×ˢ (Set.univ : Set ℝ)) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem
      exact hne (Set.mem_singleton_iff.mp (Set.mem_prod.mp hmem).1)
    have hmap : (MeasureTheory.Measure.map (fun y : ℝ => (sk, y)) (twoChain.rho sk.2.2))
        (({twoSkel} : Set (Skel (Fin 2) Unit)) ×ˢ (Set.univ : Set ℝ)) =
        twoChain.rho sk.2.2 ∅ := by
      rw [MeasureTheory.Measure.map_apply (μ := twoChain.rho sk.2.2) hpair hmeas, hpre]
    rw [smul_apply, hmap, MeasureTheory.measure_empty,
      smul_eq_mul, mul_zero]
  unfold episodeLaw
  rw [MeasureTheory.Measure.sum_apply _ hmeas, tsum_eq_single twoSkel hzero]
  have hpair : Measurable (fun y : ℝ => (twoSkel, y)) :=
    measurable_const.prodMk measurable_id
  have hpre : (fun y : ℝ => (twoSkel, y)) ⁻¹'
      (({twoSkel} : Set (Skel (Fin 2) Unit)) ×ˢ (Set.univ : Set ℝ)) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mk_mem_prod (Set.mem_singleton twoSkel) (Set.mem_univ y)
  have hr : twoChain.rho twoSkel.2.2 = MeasureTheory.Measure.dirac (0 : ℝ) := rfl
  have hmap : (MeasureTheory.Measure.map (fun y : ℝ => (twoSkel, y))
      (twoChain.rho twoSkel.2.2))
      (({twoSkel} : Set (Skel (Fin 2) Unit)) ×ˢ (Set.univ : Set ℝ)) = 1 := by
    rw [MeasureTheory.Measure.map_apply (μ := twoChain.rho twoSkel.2.2) hpair hmeas,
      hpre, hr, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ (0 : ℝ))]
  rw [smul_apply, hmap, smul_eq_mul, mul_one]
  exact twoSkel_weight

/-- Real path increment at state `0` on the canonical episode from table `(0, 2)`. -/
theorem twoIncrement_zero :
    pathIncrement (Fin 2) Unit (fun i => if i = 0 then 0 else 2) twoEp 0 = 2 := by
  unfold pathIncrement twoEp twoSkel
  dsimp only
  rw [Fin.sum_univ_two]
  simp

/-- Real path increment at state `1` on the canonical episode from table `(0, 2)`. -/
theorem twoIncrement_one :
    pathIncrement (Fin 2) Unit (fun i => if i = 0 then 0 else 2) twoEp 1 = -2 := by
  unfold pathIncrement twoEp twoSkel
  dsimp only
  rw [Fin.sum_univ_two]
  simp

/-- Real `tdIterate` after the canonical first episode: coordinate `0` becomes `1`. -/
theorem twoIterate_zero :
    tdIterate (Fin 2) Unit twoChain (fun i => if i = 0 then 0 else 2)
      (fun _ => 1 / 2) twoOmega 1 0 = 1 := by
  simp only [tdIterate, twoOmega]
  change (0 : ℝ) + 1 / 2 * pathIncrement (Fin 2) Unit (fun i => if i = 0 then 0 else 2) twoEp 0 = 1
  rw [twoIncrement_zero]
  norm_num

/-- Real `tdIterate` after the canonical first episode: coordinate `1` becomes `1`. -/
theorem twoIterate_one :
    tdIterate (Fin 2) Unit twoChain (fun i => if i = 0 then 0 else 2)
      (fun _ => 1 / 2) twoOmega 1 1 = 1 := by
  simp only [tdIterate, twoOmega]
  change (2 : ℝ) + 1 / 2 * pathIncrement (Fin 2) Unit (fun i => if i = 0 then 0 else 2) twoEp 1 = 1
  rw [twoIncrement_one]
  norm_num

/-- Contrasting algorithm, not the source theorem: one-transition-at-a-time
overwrite with immediate in-place reads on the path `0 → 1 → 0 → exit`. -/
noncomputable def oneAtATime (v : Fin 2 → ℝ) (a y : ℝ) : Fin 2 → ℝ :=
  let v1 := Function.update v 0 (v 0 + a * (v 1 - v 0))
  let v2 := Function.update v1 1 (v1 1 + a * (v1 0 - v1 1))
  Function.update v2 0 (v2 0 + a * (y - v2 0))

/-- The overwrite comparator on exactly the canonical path/data yields `(1/2, 3/2)`. -/
theorem oneAtATime_canonical :
    oneAtATime (fun i => if i = 0 then 0 else 2) (1 / 2) 0 =
      fun i => if i = 0 then 1 / 2 else 3 / 2 := by
  funext i
  fin_cases i
  · simp [oneAtATime, Function.update]
    ring
  · simp [oneAtATime, Function.update]
    ring

/-- State `1` is reachable despite zero start mass; row `Q (1, 0) = 1`. -/
theorem twoReachable_one :
    Accessible (Fin 2) Unit twoChain 1 ∧ twoChain.mu 1 = 0 ∧ twoChain.Q 1 0 = 1 := by
  have hmu1 : twoChain.mu 1 = 0 := by simp [twoChain]
  refine ⟨⟨1, ![0, 1], by decide, ?_⟩, hmu1, twoChain_row⟩
  have hmu0 : twoChain.mu ((![0, 1] : Fin 2 → Fin 2) 0) = 1 := by simp [twoChain]
  have hQ0 : twoChain.Q ((![0, 1] : Fin 2 → Fin 2) ((0 : Fin 1).castSucc))
      ((![0, 1] : Fin 2 → Fin 2) ((0 : Fin 1).succ)) = 1 / 2 := by
    simp [twoChain]
  have hs0 : ((![0, 1] : Fin 2 → Fin 2) 0) = 0 := by decide
  rw [hs0] at hmu0 ⊢
  rw [hmu0, Fin.prod_univ_one, hQ0]
  norm_num

/-! ### Three-state chain with two distinguishable terminals -/

/-- Three transient states, terminals `A = 0` and `B = 1`. -/
noncomputable def threeChain : ChainData (Fin 3) (Fin 2) where
  Q := fun s s' =>
    if s = 0 ∧ s' = 1 then 1 / 2 else if s = 1 ∧ s' = 2 then 1
      else if s = 2 ∧ s' = 0 then 1 / 4 else if s = 2 ∧ s' = 2 then 1 / 4 else 0
  U := fun s j => if s = 0 ∧ j = 0 then 1 / 2 else if s = 2 ∧ j = 1 then 1 / 2 else 0
  mu := fun s => if s = 0 then 1 else 0
  rho := fun j => if j = 0 then
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
      else (1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ) + (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)

/-- Genuine model obligations for the three-state chain with real outcome laws. -/
theorem threeChain_model : IsAbsorbingModel (Fin 3) (Fin 2) threeChain := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s s'
    dsimp only [threeChain]
    split_ifs <;> norm_num
  · intro s j
    dsimp only [threeChain]
    split_ifs <;> norm_num
  · intro s
    dsimp only [threeChain]
    split_ifs <;> norm_num
  · intro s
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have j01 : (0 : Fin 2) ≠ 1 := by decide
    have j10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases s
    · rw [Fin.sum_univ_three, Fin.sum_univ_two]
      simp [threeChain, h01, h02, h20, h21, j10]
      norm_num
    · rw [Fin.sum_univ_three, Fin.sum_univ_two]
      simp [threeChain, h01, h02, h10, h12, h21, j01, j10]
    · rw [Fin.sum_univ_three, Fin.sum_univ_two]
      simp [threeChain, h01, h02, h10, h12, h20, h21, j01, j10]
      norm_num
  · rw [Fin.sum_univ_three]
    simp [threeChain]
  · intro j
    by_cases hj : j = 0
    · have hA : threeChain.rho j =
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
            (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
        subst hj
        simp [threeChain]
      rw [hA]
      apply MeasureTheory.IsProbabilityMeasure.mk
      have h1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ)) (Set.univ : Set ℝ) = 1 / 2 := by simp
      have h2 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) (Set.univ : Set ℝ) = 1 / 2 := by simp
      rw [add_apply
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) (Set.univ : Set ℝ), h1, h2]
      rw [← ENNReal.add_div (a := 1) (b := 1) (c := 2), show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
        ENNReal.div_self (by simp) (by simp)]
    · have hB : threeChain.rho j =
          (1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ) +
            (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
        simp [threeChain, hj]
      rw [hB]
      apply MeasureTheory.IsProbabilityMeasure.mk
      have h1 : ((1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ)) (Set.univ : Set ℝ) = 1 / 4 := by simp
      have h2 : ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Set.univ : Set ℝ) = 3 / 4 := by simp
      rw [add_apply
        ((1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ))
        ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Set.univ : Set ℝ), h1, h2]
      rw [← ENNReal.add_div (a := 1) (b := 3) (c := 4), show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
        ENNReal.div_self (by simp) (by simp)]
  · intro j _
    by_cases hj : j = 0
    · have hA : threeChain.rho j =
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
            (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
        subst hj
        simp [threeChain]
      rw [hA]
      have hm1 : MeasureTheory.MemLp (fun y : ℝ => y) 2 (Measure.dirac (-2 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      have hm2 : MeasureTheory.MemLp (fun y : ℝ => y) 2 (Measure.dirac (2 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (by simp) (by simp)
      exact (hm1.smul_measure hc).add_measure (hm2.smul_measure hc)
    · have hB : threeChain.rho j =
          (1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ) +
            (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
        simp [threeChain, hj]
      rw [hB]
      have hm1 : MeasureTheory.MemLp (fun y : ℝ => y) 2 (Measure.dirac (4 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      have hm2 : MeasureTheory.MemLp (fun y : ℝ => y) 2 (Measure.dirac (0 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      have hc1 : (1 / 4 : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (by simp) (by simp)
      have hc2 : (3 / 4 : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (by simp) (by simp)
      exact (hm1.smul_measure hc1).add_measure (hm2.smul_measure hc2)

/-- Absorption of the three-state chain from its start law. -/
theorem threeChain_absorbing : IsAbsorbing (Fin 3) threeChain.Q threeChain.mu := by
  classical
  set z : Fin 3 → ℝ := fun s => if s = 0 then 1 else if s = 1 then 3 / 2 else 1 with hz
  have hz0 : z 0 = 1 := by simp [hz]
  have hz1 : z 1 = 3 / 2 := by simp [hz, show (1 : Fin 3) ≠ 0 by decide]
  have hz2 : z 2 = 1 := by simp [hz, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hz_ge : ∀ s, 1 ≤ z s := by
    intro s
    fin_cases s <;> simp [hz, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] ; norm_num
  have hQ00 : threeChain.Q 0 0 = 0 := by simp [threeChain]
  have hQ01 : threeChain.Q 0 1 = 1 / 2 := by simp [threeChain]
  have hQ02 : threeChain.Q 0 2 = 0 := by simp [threeChain]
  have hQ10 : threeChain.Q 1 0 = 0 := by simp [threeChain]
  have hQ11 : threeChain.Q 1 1 = 0 := by simp [threeChain]
  have hQ12 : threeChain.Q 1 2 = 1 := by simp [threeChain]
  have hQ20 : threeChain.Q 2 0 = 1 / 4 := by simp [threeChain]
  have hQ21 : threeChain.Q 2 1 = 0 := by simp [threeChain]
  have hQ22 : threeChain.Q 2 2 = 1 / 4 := by simp [threeChain]
  have hQz0 : ∑ a : Fin 3, threeChain.Q 0 a * z a = 3 / 4 := by
    rw [Fin.sum_univ_three, hQ00, hQ01, hQ02, hz0, hz1, hz2]; norm_num
  have hQz1 : ∑ a : Fin 3, threeChain.Q 1 a * z a = 1 := by
    rw [Fin.sum_univ_three, hQ10, hQ11, hQ12, hz0, hz1, hz2]; norm_num
  have hQz2 : ∑ a : Fin 3, threeChain.Q 2 a * z a = 1 / 2 := by
    rw [Fin.sum_univ_three, hQ20, hQ21, hQ22, hz0, hz1, hz2]; norm_num
  have hbound : ∀ s : Fin 3, ∑ a : Fin 3, threeChain.Q s a * z a ≤ 3 / 4 * z s := by
    intro s
    fin_cases s
    · change ∑ a : Fin 3, threeChain.Q (0 : Fin 3) a * z a ≤ 3 / 4 * z (0 : Fin 3)
      rw [hQz0, hz0]; norm_num
    · change ∑ a : Fin 3, threeChain.Q (1 : Fin 3) a * z a ≤ 3 / 4 * z (1 : Fin 3)
      rw [hQz1, hz1]; norm_num
    · change ∑ a : Fin 3, threeChain.Q (2 : Fin 3) a * z a ≤ 3 / 4 * z (2 : Fin 3)
      rw [hQz2, hz2]; norm_num
  have hQnn : ∀ s s', 0 ≤ threeChain.Q s s' := fun s s' => by
    dsimp only [threeChain]; split_ifs <;> norm_num
  set Q := threeChain.Q with hQdef
  have hrec : ∀ (nu : Fin 3 → ℝ) (k : ℕ),
      survivalProb (Fin 3) Q nu (k + 1) =
        survivalProb (Fin 3) Q (fun b => ∑ a, nu a * Q a b) k := by
    intro nu k
    let fam : Fin (k + 2) → Type _ := fun _ => Fin 3
    let e := Fin.consEquiv fam
    have h0 : ∀ (a : Fin 3) (s : Fin (k + 1) → Fin 3), e (a, s) 0 = a := by
      intro a s
      exact Fin.cons_zero (α := fun _ : Fin (k + 2) => Fin 3) a s
    have hS : ∀ (a : Fin 3) (s : Fin (k + 1) → Fin 3) (i : Fin (k + 1)),
        e (a, s) i.succ = s i := by
      intro a s i
      exact Fin.cons_succ (α := fun _ : Fin (k + 2) => Fin 3) a s i
    have hprod : ∀ (a : Fin 3) (s : Fin (k + 1) → Fin 3),
        (∏ ℓ : Fin (k + 1), Q (e (a, s) ℓ.castSucc) (e (a, s) ℓ.succ)) =
          Q a (s 0) * ∏ ℓ : Fin k, Q (s ℓ.castSucc) (s ℓ.succ) := by
      intro a s
      rw [Fin.prod_univ_succ]
      have hfirst : Q (e (a, s) (0 : Fin (k + 1)).castSucc)
          (e (a, s) (0 : Fin (k + 1)).succ) = Q a (s 0) := by
        have hc0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := by ext; simp
        have hs0 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := by ext; simp
        have e1 : e (a, s) (0 : Fin (k + 2)) = a := by
          have h := h0 a s; simpa using h
        have e2 : e (a, s) (1 : Fin (k + 2)) = s 0 := by
          have h1 : (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ := by ext; simp
          rw [h1]; exact hS a s 0
        rw [hc0, hs0, e1, e2]
      rw [hfirst]
      congr 1
    unfold survivalProb
    have hE := Fintype.sum_equiv e
      (fun p : Fin 3 × (Fin (k + 1) → Fin 3) =>
        nu p.1 * ∏ ℓ : Fin (k + 1), Q (e p ℓ.castSucc) (e p ℓ.succ))
      (fun p : Fin (k + 2) → Fin 3 =>
        nu (p 0) * ∏ ℓ : Fin (k + 1), Q (p ℓ.castSucc) (p ℓ.succ))
      (by intro p; obtain ⟨a, s⟩ := p; simp only [h0 a s, hS a s])
    rw [← hE]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have heq : ∀ a : Fin 3, nu a *
        ∏ ℓ : Fin (k + 1), Q (e (a, s) ℓ.castSucc) (e (a, s) ℓ.succ) =
        (nu a * Q a (s 0)) * ∏ ℓ : Fin k, Q (s ℓ.castSucc) (s ℓ.succ) := by
      intro a
      rw [hprod a s]
      ring
    simp only [heq]
    rw [Finset.sum_mul]
  have hWstep : ∀ nu : Fin 3 → ℝ, (∀ a, 0 ≤ nu a) →
      (∑ b, (∑ a, nu a * Q a b) * z b) ≤ 3 / 4 * (∑ a, nu a * z a) := by
    intro nu hnu
    have hexch : (∑ b : Fin 3, (∑ a : Fin 3, nu a * Q a b) * z b) =
        ∑ b : Fin 3, ∑ a : Fin 3, (nu a * Q a b) * z b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
    rw [hexch, Finset.sum_comm]
    have hexp : (3 / 4 : ℝ) * (∑ a : Fin 3, nu a * z a) =
        ∑ a : Fin 3, nu a * (3 / 4 * z a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hexp]
    apply Finset.sum_le_sum
    intro a _
    have hfac : (∑ b : Fin 3, (nu a * Q a b) * z b) =
        nu a * (∑ b : Fin 3, Q a b * z b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (hbound a) (hnu a)
  have hgeo : ∀ (k : ℕ) (nu : Fin 3 → ℝ), (∀ a, 0 ≤ nu a) →
      survivalProb (Fin 3) Q nu k ≤ (3 / 4 : ℝ) ^ k * (∑ a, nu a * z a) := by
    intro k
    induction k with
    | zero =>
      intro nu hnu
      have hbase : survivalProb (Fin 3) Q nu 0 = ∑ a, nu a := by
        unfold survivalProb
        simp only [Fin.prod_univ_zero, mul_one]
        let equiv0 : (Fin (0 + 1) → Fin 3) ≃ Fin 3 :=
          ⟨fun s => s 0, fun a _ => a, fun _ => by ext x; fin_cases x; rfl, fun _ => rfl⟩
        have harg : ∀ s : Fin (0 + 1) → Fin 3, nu (s 0) = nu (s 0) := fun s => rfl
        have hE := Fintype.sum_equiv equiv0 (fun s => nu (s 0)) (fun a => nu a) harg
        simpa using hE
      rw [hbase]
      calc ∑ a, nu a ≤ ∑ a, nu a * z a := by
            apply Finset.sum_le_sum; intro a _
            calc nu a = nu a * 1 := by ring
              _ ≤ nu a * z a := mul_le_mul_of_nonneg_left (hz_ge a) (hnu a)
        _ = (3 / 4 : ℝ) ^ 0 * (∑ a, nu a * z a) := by simp
    | succ k ih =>
      intro nu hnu
      rw [hrec nu k]
      have hnu' : ∀ b, 0 ≤ (∑ a, nu a * Q a b) :=
        fun b => Finset.sum_nonneg fun a _ => mul_nonneg (hnu a) (hQnn a b)
      calc survivalProb (Fin 3) Q (fun b => ∑ a, nu a * Q a b) k
            ≤ (3 / 4 : ℝ) ^ k * (∑ b, (∑ a, nu a * Q a b) * z b) := ih _ hnu'
        _ ≤ (3 / 4 : ℝ) ^ k * (3 / 4 * (∑ a, nu a * z a)) :=
            mul_le_mul_of_nonneg_left (hWstep nu hnu) (by positivity)
        _ = (3 / 4 : ℝ) ^ (k + 1) * (∑ a, nu a * z a) := by rw [pow_succ']; ring
  have hmu_nn : ∀ a, 0 ≤ threeChain.mu a := by
    intro a; dsimp only [threeChain]; split_ifs <;> norm_num
  have hQnn' : ∀ s s', 0 ≤ Q s s' := fun s s' => hQnn s s'
  have hsurv_nn : ∀ k, 0 ≤ survivalProb (Fin 3) Q threeChain.mu k := by
    intro k; unfold survivalProb
    exact Finset.sum_nonneg fun s _ => mul_nonneg (hmu_nn _)
      (Finset.prod_nonneg fun ℓ _ => hQnn' _ _)
  have hWmu : ∑ a, threeChain.mu a * z a = 1 := by
    have hmu0 : threeChain.mu 0 = 1 := by simp [threeChain]
    have hmu1 : threeChain.mu 1 = 0 := by simp [threeChain]
    have hmu2 : threeChain.mu 2 = 0 := by simp [threeChain]
    rw [Fin.sum_univ_three, hmu0, hmu1, hmu2, hz0, hz1, hz2]; norm_num
  have hpow0 : Tendsto (fun k : ℕ => ((3 / 4 : ℝ)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hle : ∀ k, survivalProb (Fin 3) Q threeChain.mu k ≤ (3 / 4 : ℝ) ^ k := by
    intro k
    have := hgeo k threeChain.mu hmu_nn
    rwa [hWmu, mul_one] at this
  have hQeq : Q = threeChain.Q := rfl
  have hfin : Tendsto (fun k => survivalProb (Fin 3) threeChain.Q threeChain.mu k)
      atTop (𝓝 0) := by
    have := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun k => hsurv_nn k) (fun k => by simpa [hQdef] using hle k)
    simpa [hQdef] using this
  exact hfin

/-- Model-derived true value `(2/5, 4/5, 4/5)` via the real `trueValue`. -/
theorem threeTrueValue :
    (fun i => trueValue (Fin 3) (Fin 2) threeChain i) =
      fun i => if i = 0 then 2 / 5 else if i = 1 then 4 / 5 else 4 / 5 := by
  classical
  have h01n : (0 : Fin 3) ≠ 1 := by decide
  have h02n : (0 : Fin 3) ≠ 2 := by decide
  have h10n : (1 : Fin 3) ≠ 0 := by decide
  have h12n : (1 : Fin 3) ≠ 2 := by decide
  have h20n : (2 : Fin 3) ≠ 0 := by decide
  have h21n : (2 : Fin 3) ≠ 1 := by decide
  have j10n : (1 : Fin 2) ≠ 0 := by decide
  have hQ00 : threeChain.Q 0 0 = 0 := by simp [threeChain]
  have hQ01 : threeChain.Q 0 1 = 1 / 2 := by simp [threeChain]
  have hQ02 : threeChain.Q 0 2 = 0 := by simp [threeChain]
  have hQ10 : threeChain.Q 1 0 = 0 := by simp [threeChain]
  have hQ11 : threeChain.Q 1 1 = 0 := by simp [threeChain]
  have hQ12 : threeChain.Q 1 2 = 1 := by simp [threeChain]
  have hQ20 : threeChain.Q 2 0 = 1 / 4 := by simp [threeChain]
  have hQ21 : threeChain.Q 2 1 = 0 := by simp [threeChain]
  have hQ22 : threeChain.Q 2 2 = 1 / 4 := by simp [threeChain]
  have hQ01pos : 0 < threeChain.Q 0 1 := by rw [hQ01]; norm_num
  have hQ12pos : 0 < threeChain.Q 1 2 := by rw [hQ12]; norm_num
  have acc0 : Accessible (Fin 3) (Fin 2) threeChain 0 := by
    refine ⟨0, ![0], by decide, ?_⟩
    have hmu : threeChain.mu ((![0] : Fin 1 → Fin 3) 0) = 1 := by simp [threeChain]
    rw [hmu]
    simp
  have acc1 : Accessible (Fin 3) (Fin 2) threeChain 1 :=
    PathEstimates.accessible_of_pos_transition (Fin 3) (Fin 2) threeChain 0 1 acc0 hQ01pos
  have acc2 : Accessible (Fin 3) (Fin 2) threeChain 2 :=
    PathEstimates.accessible_of_pos_transition (Fin 3) (Fin 2) threeChain 1 2 acc1 hQ12pos
  have hr0 : threeChain.rho 0 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by simp [threeChain]
  have hr1 : threeChain.rho 1 =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ) +
        (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by simp [threeChain, j10n]
  have hc_half : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hc_quarter : (1 / 4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hc_threeq : (3 / 4 : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by simp)
  have c_half : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  have c_quarter : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by
    rw [ENNReal.toReal_div]; norm_num
  have c_threeq : (3 / 4 : ℝ≥0∞).toReal = 3 / 4 := by
    rw [ENNReal.toReal_div]; norm_num
  have mA : ∫ y : ℝ, y ∂ threeChain.rho 0 = 0 := by
    rw [hr0]
    have i1 : Integrable (fun y : ℝ => y)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ)) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure hc_half
    have i2 : Integrable (fun y : ℝ => y)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure hc_half
    rw [MeasureTheory.integral_add_measure i1 i2,
      MeasureTheory.integral_smul_measure _ _,
      MeasureTheory.integral_smul_measure _ _,
      MeasureTheory.integral_dirac _ _, MeasureTheory.integral_dirac _ _,
      c_half]
    norm_num [smul_eq_mul]
  have mB : ∫ y : ℝ, y ∂ threeChain.rho 1 = 1 := by
    rw [hr1]
    have i1 : Integrable (fun y : ℝ => y)
        ((1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ)) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure hc_quarter
    have i2 : Integrable (fun y : ℝ => y)
        ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure hc_threeq
    rw [MeasureTheory.integral_add_measure i1 i2,
      MeasureTheory.integral_smul_measure _ _,
      MeasureTheory.integral_smul_measure _ _,
      MeasureTheory.integral_dirac _ _, MeasureTheory.integral_dirac _ _,
      c_quarter, c_threeq]
    simp [smul_eq_mul]
  have hU00 : threeChain.U 0 0 = 1 / 2 := by simp [threeChain]
  have hU01 : threeChain.U 0 1 = 0 := by simp [threeChain, j10n]
  have hU10 : threeChain.U 1 0 = 0 := by simp [threeChain, h10n]
  have hU11 : threeChain.U 1 1 = 0 := by simp [threeChain, h10n]
  have hU20 : threeChain.U 2 0 = 0 := by simp [threeChain, h20n]
  have hU21 : threeChain.U 2 1 = 1 / 2 := by simp [threeChain]
  have hmr0 : meanReward (Fin 3) (Fin 2) threeChain 0 = 0 := by
    have e : meanReward (Fin 3) (Fin 2) threeChain 0 =
        threeChain.U 0 0 * (∫ y, y ∂ threeChain.rho 0) +
          threeChain.U 0 1 * (∫ y, y ∂ threeChain.rho 1) := by
      simp [meanReward, Fin.sum_univ_two]
    rw [e, mA, mB, hU00, hU01]
    norm_num
  have hmr1 : meanReward (Fin 3) (Fin 2) threeChain 1 = 0 := by
    have e : meanReward (Fin 3) (Fin 2) threeChain 1 =
        threeChain.U 1 0 * (∫ y, y ∂ threeChain.rho 0) +
          threeChain.U 1 1 * (∫ y, y ∂ threeChain.rho 1) := by
      simp [meanReward, Fin.sum_univ_two]
    rw [e, mA, mB, hU10, hU11]
    norm_num
  have hmr2 : meanReward (Fin 3) (Fin 2) threeChain 2 = 1 / 2 := by
    have e : meanReward (Fin 3) (Fin 2) threeChain 2 =
        threeChain.U 2 0 * (∫ y, y ∂ threeChain.rho 0) +
          threeChain.U 2 1 * (∫ y, y ∂ threeChain.rho 1) := by
      simp [meanReward, Fin.sum_univ_two]
    rw [e, mA, mB, hU20, hU21]
    norm_num
  set V : Fin 3 → ℝ := fun i => trueValue (Fin 3) (Fin 2) threeChain i with hV
  have b0 := trueValue_bellman (Fin 3) (Fin 2) threeChain
    threeChain_model threeChain_absorbing 0 acc0
  have b1 := trueValue_bellman (Fin 3) (Fin 2) threeChain
    threeChain_model threeChain_absorbing 1 acc1
  have b2 := trueValue_bellman (Fin 3) (Fin 2) threeChain
    threeChain_model threeChain_absorbing 2 acc2
  rw [hmr0] at b0
  rw [hmr1] at b1
  rw [hmr2] at b2
  rw [Fin.sum_univ_three, hQ00, hQ01, hQ02] at b0
  rw [Fin.sum_univ_three, hQ10, hQ11, hQ12] at b1
  rw [Fin.sum_univ_three, hQ20, hQ21, hQ22] at b2
  have e0 : V 0 = 1 / 2 * V 1 := by
    simpa only [zero_mul, one_mul, add_zero, zero_add] using b0
  have e1 : V 1 = V 2 := by
    simpa only [zero_mul, one_mul, add_zero, zero_add] using b1
  have e2 : V 2 = 1 / 2 + (1 / 4 * V 0 + 1 / 4 * V 2) := by
    simpa only [zero_mul, one_mul, add_zero, zero_add] using b2
  have hV0 : V 0 = 2 / 5 := by linarith
  have hV1 : V 1 = 4 / 5 := by linarith
  have hV2 : V 2 = 4 / 5 := by linarith
  funext i
  fin_cases i
  · simpa [hV, h01n, h02n] using hV0
  · simpa [hV, h10n, h12n] using hV1
  · simpa [hV, h20n, h21n] using hV2

/-- Mean number of visits `(6/5, 3/5, 4/5)` via the real `expectedVisits`. -/
theorem threeMeanVisits :
    (fun i => expectedVisits (Fin 3) (Fin 2) threeChain i) =
      fun i => if i = 0 then 6 / 5 else if i = 1 then 3 / 5 else 4 / 5 := by
  classical
  set μ := episodeLaw (Fin 3) (Fin 2) threeChain threeChain.mu with hμ
  let : IsProbabilityMeasure μ :=
    episodeLaw_isProbability (Fin 3) (Fin 2) threeChain
      threeChain_model threeChain_absorbing
  have hae : ∀ᵐ e ∂μ, e.1.2.1 0 = 0 := by
    rw [MeasureTheory.ae_iff]
    have hset : {a : Episode (Fin 3) (Fin 2) | ¬ a.1.2.1 0 = 0} =
        Prod.fst ⁻¹' {sk : Skel (Fin 3) (Fin 2) | sk.2.1 0 ≠ 0} := by
      ext e; simp
    rw [hset, hμ, PathEstimates.episodeLaw_skeleton_cylinder (Fin 3) (Fin 2)
      threeChain threeChain.mu threeChain_model.rho_prob _]
    apply _root_.tsum_eq_zero_iff.mpr
    intro sk
    by_cases hmem : sk ∈ {sk : Skel (Fin 3) (Fin 2) | sk.2.1 0 ≠ 0}
    · have hne : sk.2.1 0 ≠ 0 := hmem
      have hmu0 : threeChain.mu (sk.2.1 0) = 0 := by
        simp [threeChain, hne]
      simp [hmem, skelWeight, hmu0]
    · simp [hmem]
  have hL2 : MemLp
      (fun ω : Episode (Fin 3) (Fin 2) =>
        (episodeLength (Fin 3) (Fin 2) ω.1 : ℝ)) 2 μ :=
    episodeLength_memLp (Fin 3) (Fin 2) threeChain
      threeChain_model threeChain_absorbing
  have hacc : ∀ s : Fin 3, 0 < threeChain.mu s →
      Accessible (Fin 3) (Fin 2) threeChain s := by
    intro s hs
    exact ⟨0, fun _ => s, rfl, by simpa using hs⟩
  have hY2 : MemLp (returnCoord (Fin 3) (Fin 2)) 2 μ :=
    PathEstimates.returnCoord_memLp_two_supported _ _ _ threeChain_model _
      threeChain_model.mu_nonneg hacc
  have hInt : ∀ (v : Fin 3 → ℝ) (i : Fin 3),
      Integrable (fun e => pathIncrement (Fin 3) (Fin 2) v e i) μ := by
    intro v i
    have hL1 := hL2.integrable one_le_two
    have hY1 := hY2.integrable one_le_two
    have hYabs : Integrable
        (fun e : Episode (Fin 3) (Fin 2) =>
          |returnCoord (Fin 3) (Fin 2) e|) μ := by
      simpa only [Real.norm_eq_abs] using
        hY2.norm.integrable one_le_two
    have hbound : Integrable (fun e : Episode (Fin 3) (Fin 2) =>
        2 * ‖v‖ * (episodeLength (Fin 3) (Fin 2) e.1 : ℝ) +
          |returnCoord (Fin 3) (Fin 2) e|) μ :=
      (hL1.const_mul _).add hYabs
    have hmeas : Measurable (fun ω : Episode (Fin 3) (Fin 2) =>
        pathIncrement (Fin 3) (Fin 2) v ω i) := by
      have h :=
        PathEstimates.measurable_pathIncrement_sub_visits
          (Fin 3) (Fin 2) v i (0 : ℝ)
      simpa using h
    apply Integrable.mono' hbound hmeas.aestronglyMeasurable
    filter_upwards with e
    simpa only [Real.norm_eq_abs] using
      (PathEstimates.abs_frozen_increment_le (Fin 3) (Fin 2) v e i)
  have hcons : ∀ v : Fin 3 → ℝ,
      (∑ i, ((∫ e, pathIncrement (Fin 3) (Fin 2) (0 : Fin 3 → ℝ) e i ∂μ) -
        (∫ e, pathIncrement (Fin 3) (Fin 2) v e i ∂μ))) =
        ∫ e : Episode (Fin 3) (Fin 2), v (e.1.2.1 0) ∂μ :=
    fun v => PathEstimates.integral_frozen_increment_conservation
      (Fin 3) (Fin 2) v μ (fun i => hInt 0 i) (fun i => hInt v i)
  have hrhs : ∀ v : Fin 3 → ℝ,
      (∫ e : Episode (Fin 3) (Fin 2), v (e.1.2.1 0) ∂μ) = v 0 := by
    intro v
    have heq : (fun e : Episode (Fin 3) (Fin 2) => v (e.1.2.1 0)) =ᵐ[μ]
        fun _ => v 0 := by
      filter_upwards [hae] with e he
      simp [he]
    rw [MeasureTheory.integral_congr_ae heq, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
  set d : Fin 3 → ℝ :=
    fun i => expectedVisits (Fin 3) (Fin 2) threeChain i with hd
  have hkey : ∀ v : Fin 3 → ℝ,
      (∑ i, d i * (v i - ∑ s', threeChain.Q i s' * v s')) = v 0 := by
    intro v
    have hc := hcons v
    rw [hrhs v] at hc
    have hdrift : ∀ i,
        expectedIncrement (Fin 3) (Fin 2) threeChain v i =
          d i * ((∑ s', threeChain.Q i s' * v s') +
            meanReward (Fin 3) (Fin 2) threeChain i - v i) := by
      intro i
      simpa [hd] using mean_drift (Fin 3) (Fin 2) threeChain
        threeChain_model threeChain_absorbing v i
    have hdrift0 : ∀ i,
        expectedIncrement (Fin 3) (Fin 2) threeChain
          (0 : Fin 3 → ℝ) i =
          d i * meanReward (Fin 3) (Fin 2) threeChain i := by
      intro i
      have h0 := mean_drift (Fin 3) (Fin 2) threeChain threeChain_model
        threeChain_absorbing (0 : Fin 3 → ℝ) i
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, sub_zero] at h0
      simpa [hd] using h0
    have htrans : ∀ i : Fin 3,
        ((∫ e, pathIncrement (Fin 3) (Fin 2) (0 : Fin 3 → ℝ) e i ∂μ) -
          (∫ e, pathIncrement (Fin 3) (Fin 2) v e i ∂μ)) =
          d i * (v i - ∑ s', threeChain.Q i s' * v s') := by
      intro i
      have e1 : (∫ e, pathIncrement (Fin 3) (Fin 2)
          (0 : Fin 3 → ℝ) e i ∂μ) =
          expectedIncrement (Fin 3) (Fin 2) threeChain
            (0 : Fin 3 → ℝ) i := rfl
      have e2 : (∫ e, pathIncrement (Fin 3) (Fin 2) v e i ∂μ) =
          expectedIncrement (Fin 3) (Fin 2) threeChain v i := rfl
      rw [e1, e2, hdrift i, hdrift0 i]
      ring
    rw [Finset.sum_congr rfl (fun i _ => htrans i)] at hc
    exact hc
  have hQ00 : threeChain.Q 0 0 = 0 := by simp [threeChain]
  have hQ01 : threeChain.Q 0 1 = 1 / 2 := by simp [threeChain]
  have hQ02 : threeChain.Q 0 2 = 0 := by simp [threeChain]
  have hQ10 : threeChain.Q 1 0 = 0 := by simp [threeChain]
  have hQ11 : threeChain.Q 1 1 = 0 := by simp [threeChain]
  have hQ12 : threeChain.Q 1 2 = 1 := by simp [threeChain]
  have hQ20 : threeChain.Q 2 0 = 1 / 4 := by simp [threeChain]
  have hQ21 : threeChain.Q 2 1 = 0 := by simp [threeChain]
  have hQ22 : threeChain.Q 2 2 = 1 / 4 := by simp [threeChain]
  have e0 := hkey (fun s => if s = 0 then (1 : ℝ) else 0)
  have e1 := hkey (fun s => if s = 1 then (1 : ℝ) else 0)
  have e2 := hkey (fun s => if s = 2 then (1 : ℝ) else 0)
  simp only [Fin.sum_univ_three, hQ00, hQ01, hQ02, hQ10, hQ11, hQ12,
    hQ20, hQ21, hQ22] at e0 e1 e2
  norm_num at e0 e1 e2
  have hd0 : d 0 = 6 / 5 := by linarith
  have hd1 : d 1 = 3 / 5 := by linarith
  have hd2 : d 2 = 4 / 5 := by linarith
  funext i
  fin_cases i
  · simp [hd0]
  · simp [hd1, show (1 : Fin 3) ≠ 0 by decide]
  · simp [hd2, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- Exact nonzero second moment `324/125` of the actual `pathIncrement` at the solution. -/
theorem threeNoise_second :
    ∫ ω, (pathIncrement (Fin 3) (Fin 2)
      (fun i => if i = 0 then 2 / 5 else 4 / 5) ω 0) ^ 2
      ∂episodeLaw (Fin 3) (Fin 2) threeChain threeChain.mu = 324 / 125 := by
  classical
  set V : Fin 3 → ℝ := fun i => if i = 0 then 2 / 5 else 4 / 5 with hV
  have hV0 : V 0 = 2 / 5 := by simp [hV]
  have hV1 : V 1 = 4 / 5 := by simp [hV, show (1 : Fin 3) ≠ 0 by decide]
  have hV2 : V 2 = 4 / 5 := by
    simp [hV, show (2 : Fin 3) ≠ 0 by decide]
  have hQ01 : threeChain.Q 0 1 = 1 / 2 := by simp [threeChain]
  have hQ12 : threeChain.Q 1 2 = 1 := by simp [threeChain]
  have hQ01pos : 0 < threeChain.Q 0 1 := by rw [hQ01]; norm_num
  have hQ12pos : 0 < threeChain.Q 1 2 := by rw [hQ12]; norm_num
  have acc0 : Accessible (Fin 3) (Fin 2) threeChain 0 := by
    refine ⟨0, ![0], by decide, ?_⟩
    have hmu : threeChain.mu ((![0] : Fin 1 → Fin 3) 0) = 1 := by
      simp [threeChain]
    rw [hmu]; simp
  have acc1 : Accessible (Fin 3) (Fin 2) threeChain 1 :=
    PathEstimates.accessible_of_pos_transition (Fin 3) (Fin 2)
      threeChain 0 1 acc0 hQ01pos
  have acc2 : Accessible (Fin 3) (Fin 2) threeChain 2 :=
    PathEstimates.accessible_of_pos_transition (Fin 3) (Fin 2)
      threeChain 1 2 acc1 hQ12pos
  have hv : ∀ j, trueValue (Fin 3) (Fin 2) threeChain j = V j := by
    intro j
    have h := congrFun threeTrueValue j
    fin_cases j <;> simpa [hV] using h
  have b0 := trueValue_bellman (Fin 3) (Fin 2) threeChain
    threeChain_model threeChain_absorbing 0 acc0
  simp only [hv] at b0
  have hresid : (∑ s', threeChain.Q 0 s' * V s') +
      meanReward (Fin 3) (Fin 2) threeChain 0 - V 0 = 0 := by
    linarith
  have hmom : ∀ (j : Fin 3) (hj : Accessible (Fin 3) (Fin 2) threeChain j),
      MeasureTheory.IsProbabilityMeasure
        (episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j)) ∧
      MeasureTheory.MemLp (pathIncrement (Fin 3) (Fin 2) V · 0) 2
        (episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j)) ∧
      (∫ ω, pathIncrement (Fin 3) (Fin 2) V ω 0
        ∂episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j) = 0) := by
    intro j hj
    have h := PathEstimates.dirac_restart_increment_moment (Fin 3) (Fin 2)
      threeChain threeChain_model threeChain_absorbing j hj V 0
    exact ⟨h.1, h.2.1, h.2.2 hresid⟩
  have hμ : ∀ j, IsProbabilityMeasure
      (episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j)) := by
    intro j
    fin_cases j
    · exact (hmom 0 acc0).1
    · exact (hmom 1 acc1).1
    · exact (hmom 2 acc2).1
  have hG : ∀ j, MeasureTheory.MemLp (fun e => pathIncrement (Fin 3) (Fin 2) V e 0)
      2 (episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j)) := by
    intro j
    fin_cases j
    · exact (hmom 0 acc0).2.1
    · exact (hmom 1 acc1).2.1
    · exact (hmom 2 acc2).2.1
  have hm0 : ∀ j, ∫ e, pathIncrement (Fin 3) (Fin 2) V e 0
      ∂episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j) = 0 := by
    intro j
    fin_cases j
    · exact (hmom 0 acc0).2.2
    · exact (hmom 1 acc1).2.2
    · exact (hmom 2 acc2).2.2
  have hR : ∀ (a : Fin 3) (t : Fin 2), MeasureTheory.MemLp
      (fun y : ℝ => if a = 0 then y - V 0 else 0) 2 (threeChain.rho t) := by
    intro a t
    by_cases ht : t = 0
    · subst ht
      have hr0 : threeChain.rho 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by simp [threeChain]
      rw [hr0]
      have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
      have m1 : MeasureTheory.MemLp
          (fun y : ℝ => if a = 0 then y - V 0 else 0) 2
          (Measure.dirac (-2 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      have m2 : MeasureTheory.MemLp
          (fun y : ℝ => if a = 0 then y - V 0 else 0) 2
          (Measure.dirac (2 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      exact (m1.smul_measure hc).add_measure (m2.smul_measure hc)
    · have hrB : threeChain.rho t = (1 / 4 : ℝ≥0∞) • Measure.dirac (4 : ℝ) +
          (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
        simp [threeChain, ht]
      rw [hrB]
      have hc1 : (1 / 4 : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (by simp) (by simp)
      have hc2 : (3 / 4 : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (by simp) (by simp)
      have m1 : MeasureTheory.MemLp
          (fun y : ℝ => if a = 0 then y - V 0 else 0) 2
          (Measure.dirac (4 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      have m2 : MeasureTheory.MemLp
          (fun y : ℝ => if a = 0 then y - V 0 else 0) 2
          (Measure.dirac (0 : ℝ)) :=
        MeasureTheory.memLp_dirac (by simp)
      exact (m1.smul_measure hc1).add_measure (m2.smul_measure hc2)
  have hU00 : threeChain.U 0 0 = 1 / 2 := by simp [threeChain]
  have hU01 : threeChain.U 0 1 = 0 := by
    simp [threeChain, show (1 : Fin 2) ≠ 0 by decide]
  have hsq0 : ∫ y : ℝ, (y - V 0) ^ 2 ∂threeChain.rho 0 = 104 / 25 := by
    have hr0 : threeChain.rho 0 = (1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by simp [threeChain]
    rw [hr0, hV0]
    have hc : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have cc : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by
      rw [ENNReal.toReal_div]; norm_num
    have i1 : Integrable (fun y : ℝ => (y - 2 / 5) ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-2 : ℝ)) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure hc
    have i2 : Integrable (fun y : ℝ => (y - 2 / 5) ^ 2)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure hc
    rw [MeasureTheory.integral_add_measure i1 i2,
      MeasureTheory.integral_smul_measure _ _,
      MeasureTheory.integral_smul_measure _ _,
      MeasureTheory.integral_dirac _ _, MeasureTheory.integral_dirac _ _, cc]
    norm_num [smul_eq_mul]
  have hterm0 : (∑ t, threeChain.U 0 t *
      ∫ y, (if (0 : Fin 3) = 0 then y - V 0 else 0) ^ 2
        ∂(threeChain.rho t)) = 52 / 25 := by
    rw [Fin.sum_univ_two, hU00, hU01]
    have hite : (∫ y, (if (0 : Fin 3) = 0 then y - V 0 else 0) ^ 2
        ∂(threeChain.rho 0)) = ∫ y, (y - V 0) ^ 2 ∂(threeChain.rho 0) := by
      congr 1
    rw [hite, zero_mul, add_zero, hsq0]
    norm_num
  have hterm1 : (∑ t, threeChain.U 1 t *
      ∫ y, (if (1 : Fin 3) = 0 then y - V 0 else 0) ^ 2
        ∂(threeChain.rho t)) = 0 := by
    simp [show (1 : Fin 3) ≠ 0 by decide]
  have hterm2 : (∑ t, threeChain.U 2 t *
      ∫ y, (if (2 : Fin 3) = 0 then y - V 0 else 0) ^ 2
        ∂(threeChain.rho t)) = 0 := by
    simp [show (2 : Fin 3) ≠ 0 by decide]
  set z : Fin 3 → ℝ := fun j => ∫ e, (pathIncrement (Fin 3) (Fin 2) V e 0) ^ 2
    ∂episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j) with hz
  have hzdef : ∀ j, (∫ e, (pathIncrement (Fin 3) (Fin 2) V e 0) ^ 2
      ∂episodeLaw (Fin 3) (Fin 2) threeChain (diracVec (Fin 3) j)) = z j :=
    fun j => rfl
  have hgen := fun (s : Fin 3) =>
    PathEstimates.integral_sq_increment_dirac_first_step
      (Fin 3) (Fin 2) threeChain V 0 s
      threeChain_model.Q_nonneg threeChain_model.U_nonneg
      threeChain_model.rho_prob hμ hG hR
  have e0 := hgen 0
  have e1 := hgen 1
  have e2 := hgen 2
  rw [hterm0] at e0
  rw [hterm1] at e1
  rw [hterm2] at e2
  simp only [hzdef, hm0] at e0 e1 e2
  have hQ00 : threeChain.Q 0 0 = 0 := by simp [threeChain]
  have hQ02 : threeChain.Q 0 2 = 0 := by simp [threeChain]
  have hQ10 : threeChain.Q 1 0 = 0 := by simp [threeChain]
  have hQ11 : threeChain.Q 1 1 = 0 := by simp [threeChain]
  have hQ20 : threeChain.Q 2 0 = 1 / 4 := by simp [threeChain]
  have hQ21 : threeChain.Q 2 1 = 0 := by simp [threeChain]
  have hQ22 : threeChain.Q 2 2 = 1 / 4 := by simp [threeChain]
  rw [Fin.sum_univ_three, hQ00, hQ01, hQ02] at e0
  rw [Fin.sum_univ_three, hQ10, hQ11, hQ12] at e1
  rw [Fin.sum_univ_three, hQ20, hQ21, hQ22] at e2
  simp at e0 e1 e2
  norm_num [hV0, hV1, hV2] at e0 e1 e2
  have hz0 : z 0 = 324 / 125 := by linarith
  have hmu0 : threeChain.mu = diracVec (Fin 3) 0 := by
    funext s
    fin_cases s <;> simp [threeChain, diracVec]
  rw [hmu0]
  simpa [hz] using hz0

/-- State `2` self-loop: positive probability of arbitrarily long completed paths. -/
theorem threeLongPaths (N : ℕ) :
    ∃ sk : Skel (Fin 3) (Fin 2),
      N < episodeLength (Fin 3) (Fin 2) sk ∧
        0 < skelWeight (Fin 3) (Fin 2) threeChain.Q threeChain.U threeChain.mu sk := by
  classical
  have hQ01 : threeChain.Q 0 1 = 1 / 2 := by simp [threeChain]
  have hQ12 : threeChain.Q 1 2 = 1 := by simp [threeChain]
  have hQ22 : threeChain.Q 2 2 = 1 / 4 := by simp [threeChain]
  have hU21 : threeChain.U 2 1 = 1 / 2 := by simp [threeChain]
  have hmu0 : threeChain.mu 0 = 1 := by simp [threeChain]
  set k := N + 2 with hk
  let f : ℕ → Fin 3 := fun u =>
    match u with
    | Nat.zero => 0
    | Nat.succ Nat.zero => 1
    | Nat.succ (Nat.succ _) => 2
  have hQf : ∀ u : ℕ,
      0 < threeChain.Q (f u) (f (u + 1)) := by
    intro u
    cases u with
    | zero =>
      have e1 : f 0 = 0 := rfl
      have e2 : f (0 + 1) = 1 := rfl
      rw [e1, e2, hQ01]
      norm_num
    | succ u =>
      cases u with
      | zero =>
        have e1 : f 1 = 1 := rfl
        have e2 : f (1 + 1) = 2 := rfl
        rw [e1, e2, hQ12]
        norm_num
      | succ m =>
        show 0 < threeChain.Q 2 2
        rw [hQ22]
        norm_num
  let s : Fin (k + 1) → Fin 3 := fun i => f i.val
  refine ⟨⟨k, s, 1⟩, ?_, ?_⟩
  · show N < k + 1
    omega
  · have hs0 : s 0 = 0 := rfl
    have hlast : s (Fin.last k) = 2 := by
      show f (Fin.last k).val = 2
      rw [Fin.val_last, hk]
    have hmu : threeChain.mu (s 0) = 1 := by
      rw [hs0, hmu0]
    have hU : threeChain.U (s (Fin.last k)) 1 = 1 / 2 := by
      rw [hlast, hU21]
    have hQposR : ∀ ℓ : Fin k,
        0 < threeChain.Q (s ℓ.castSucc) (s ℓ.succ) := by
      intro ℓ
      have e1 : s ℓ.castSucc = f ℓ.val := by
        simp [s, Fin.val_castSucc]
      have e2 : s ℓ.succ = f (ℓ.val + 1) := by
        simp [s, Fin.val_succ]
      rw [e1, e2]
      exact hQf ℓ.val
    have hprodR : 0 < ∏ ℓ : Fin k,
        threeChain.Q (s ℓ.castSucc) (s ℓ.succ) :=
      Finset.prod_pos fun ℓ _ => hQposR ℓ
    have hprod : 0 < ∏ ℓ : Fin k,
        ENNReal.ofReal
          (threeChain.Q (s ℓ.castSucc) (s ℓ.succ)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg
        (fun ℓ _ => le_of_lt (hQposR ℓ))]
      exact ENNReal.ofReal_pos.mpr hprodR
    have hUpos : 0 < ENNReal.ofReal
        (threeChain.U (s (Fin.last k)) 1) := by
      rw [hU]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    show 0 < skelWeight (Fin 3) (Fin 2)
      threeChain.Q threeChain.U threeChain.mu ⟨k, s, 1⟩
    unfold skelWeight
    dsimp only
    rw [hmu]
    simp only [ENNReal.ofReal_one, one_mul]
    exact ENNReal.mul_pos
      (ne_of_gt hprod) (ne_of_gt hUpos)

/-- Immediate-exit skeleton at `0` to terminal `A` (`k = 0`). -/
noncomputable def threeExitSkel : Skel (Fin 3) (Fin 2) := ⟨0, fun _ => 0, 0⟩

/-- Immediate exit with outcome `2` reads the actual real coordinate: increment `8/5`. -/
theorem threeExit_pos :
    pathIncrement (Fin 3) (Fin 2) (fun i => if i = 0 then 2 / 5 else 4 / 5)
      (threeExitSkel, 2) 0 = 8 / 5 := by
  unfold pathIncrement threeExitSkel
  dsimp only
  simp only [Fintype.sum_empty]
  norm_num

/-- Immediate exit with outcome `-2` reads the actual real coordinate: increment `-12/5`. -/
theorem threeExit_neg :
    pathIncrement (Fin 3) (Fin 2) (fun i => if i = 0 then 2 / 5 else 4 / 5)
      (threeExitSkel, -2) 0 = -12 / 5 := by
  unfold pathIncrement threeExitSkel
  dsimp only
  simp only [Fintype.sum_empty]
  norm_num

/-! ### Exact convergence client with schedule `a n = 1 / (n + 2)` -/

/-- Deterministic schedule `a n = 1 / (n + 2)`. -/
noncomputable def sched : ℕ → ℝ := fun n => 1 / (n + 2 : ℝ)

/-- Strict bounds `0 < a n < 1` for the schedule. -/
theorem sched_mem (n : ℕ) : sched n ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold sched
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  constructor
  · exact one_div_pos.mpr hpos
  · rw [div_lt_one hpos]
    linarith

/-- Divergent schedule sums. -/
theorem sched_div :
    Tendsto (fun n => ∑ t ∈ Finset.range n, sched t) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => (sched_mem n).1.le)).mp
  intro hsum
  have heq : ∀ n : ℕ, sched n = (((n + 2 : ℕ) : ℝ))⁻¹ := by
    intro n
    unfold sched
    rw [Nat.cast_add, Nat.cast_ofNat, one_div]
  have hshift : Summable (fun n : ℕ => ((((n + 2 : ℕ)) : ℝ))⁻¹) := by
    have h2 : (fun n : ℕ => ((((n + 2 : ℕ)) : ℝ))⁻¹) = sched := by
      funext n
      exact (heq n).symm
    rw [h2]
    exact hsum
  have hback : Summable (fun n : ℕ => ((n : ℝ))⁻¹) :=
    (summable_nat_add_iff 2).mp hshift
  exact Real.not_summable_natCast_inv hback

/-- Square-summable schedule. -/
theorem sched_sq : Summable (fun n => (sched n) ^ 2) := by
  have hbase : Summable (fun n : ℕ => (((n : ℝ) ^ 2))⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => (((((n + 2 : ℕ)) : ℝ) ^ 2))⁻¹) :=
    (summable_nat_add_iff 2).mpr hbase
  have heq : (fun n : ℕ => (((((n + 2 : ℕ)) : ℝ) ^ 2))⁻¹) =
      (fun n => (sched n) ^ 2) := by
    funext n
    unfold sched
    rw [Nat.cast_add, Nat.cast_ofNat, one_div, inv_pow]
  rw [← heq]
  exact hshift

/-- Exact convergence client on the fixed chain at the reachable
zero-start-mass coordinate `1` with named true value `4/5`, under the
production stream law. -/
theorem threeConverges :
    ∀ᵐ ω ∂streamMeasure (Fin 3) (Fin 2) threeChain,
      Tendsto (fun n => tdIterate (Fin 3) (Fin 2) threeChain 0 sched ω n 1)
        atTop (𝓝 (4 / 5)) := by
  have hQ01 : threeChain.Q 0 1 = 1 / 2 := by simp [threeChain]
  have hQ01pos : 0 < threeChain.Q 0 1 := by rw [hQ01]; norm_num
  have acc0 : Accessible (Fin 3) (Fin 2) threeChain 0 := by
    refine ⟨0, ![0], by decide, ?_⟩
    have hmu : threeChain.mu ((![0] : Fin 1 → Fin 3) 0) = 1 := by simp [threeChain]
    rw [hmu]
    simp
  have acc1 : Accessible (Fin 3) (Fin 2) threeChain 1 :=
    PathEstimates.accessible_of_pos_transition (Fin 3) (Fin 2) threeChain 0 1 acc0 hQ01pos
  have hall :=
    Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.ae_tendsto_trueValue
      (Fin 3)
      (Fin 2)
      threeChain
      threeChain_model
      threeChain_absorbing
      (0 : Fin 3 → ℝ)
      sched
      sched_mem
      sched_div
      sched_sq
  filter_upwards [hall] with ω hω
  have hlim := hω 1 acc1
  have hval : trueValue (Fin 3) (Fin 2) threeChain 1 = 4 / 5 := by
    have h := congrFun threeTrueValue (1 : Fin 3)
    simp [show (1 : Fin 3) ≠ 0 by decide] at h
    exact h
  rw [hval] at hlim
  exact hlim

/-! ### One-state negative control: variance one, zero realization -/

/-- One-state immediate exit; returns `0` or `2` equiprobably. -/
noncomputable def oneChain : ChainData Unit Unit where
  Q := fun _ _ => 0
  U := fun _ _ => 1
  mu := fun _ => 1
  rho := fun _ =>
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)

/-- Immediate-exit skeleton for the one-state control. -/
noncomputable def oneSkel : Skel Unit Unit := ⟨0, fun _ => (), ()⟩

/-- One-episode (unconditional) centered second moment at the deterministic zero table is `1`; numerically the initial conditional variance because the pre-first-episode history is trivial, but this statement does not itself mention conditional expectation. -/
theorem oneControl_variance :
    ∫ ω, (centeredNoise Unit Unit oneChain 0 ω ()) ^ 2
      ∂episodeLaw Unit Unit oneChain oneChain.mu = 1 := by
  classical
  have hSing : MeasurableSingletonClass (Skel Unit Unit) := ⟨fun _ => trivial⟩
  have hmeas0 : Measurable (fun y : ℝ => (oneSkel, y)) :=
    measurable_const.prodMk measurable_id
  have hQ0 : ∀ s s' : Unit, oneChain.Q s s' = 0 := fun _ _ => rfl
  have hU1 : ∀ s : Unit, ∀ j : Unit, oneChain.U s j = 1 := fun _ _ => rfl
  have hmu1 : ∀ s : Unit, oneChain.mu s = 1 := fun _ => rfl
  have hw1 : skelWeight Unit Unit oneChain.Q oneChain.U oneChain.mu oneSkel = 1 := by
    unfold skelWeight oneSkel
    dsimp only
    simp [oneChain, ENNReal.ofReal_one]
  have hw0 : ∀ sk : Skel Unit Unit, sk ≠ oneSkel →
      skelWeight Unit Unit oneChain.Q oneChain.U oneChain.mu sk = 0 := by
    intro sk hne
    obtain ⟨k, s, j⟩ := sk
    by_cases hk : k = 0
    · subst hk
      exfalso
      apply hne
      have hs : s = (fun _ => ()) := Subsingleton.elim _ _
      have hj : j = () := Subsingleton.elim _ _
      subst hs
      subst hj
      rfl
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      unfold skelWeight
      dsimp only
      have hprod : (∏ ℓ : Fin (n + 1),
          ENNReal.ofReal (oneChain.Q (s ℓ.castSucc) (s ℓ.succ))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.succ_pos n⟩)
        have : oneChain.Q (s (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).castSucc)
            (s (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).succ) = 0 := rfl
        rw [this, ENNReal.ofReal_zero]
      rw [hprod]
      simp
  have hrhorw : oneChain.rho () =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := rfl
  have hsingle : (skelWeight Unit Unit oneChain.Q oneChain.U oneChain.mu oneSkel •
      Measure.map (fun y : ℝ => (oneSkel, y)) (oneChain.rho oneSkel.2.2)) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, 0) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, 2) := by
    have hsk2 : oneSkel.2.2 = () := rfl
    rw [hw1, one_smul, hsk2, hrhorw]
    rw [Measure.map_add _ _ hmeas0]
    rw [Measure.map_smul (1 / 2 : ℝ≥0∞) (hmeas0.aemeasurable (μ := Measure.dirac (0 : ℝ))),
      Measure.map_smul (1 / 2 : ℝ≥0∞) (hmeas0.aemeasurable (μ := Measure.dirac (2 : ℝ)))]
    rw [Measure.map_dirac (f := fun y : ℝ => (oneSkel, y)) (0 : ℝ),
      Measure.map_dirac (f := fun y : ℝ => (oneSkel, y)) (2 : ℝ)]
  have hmix : episodeLaw Unit Unit oneChain oneChain.mu =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, (2 : ℝ)) := by
    apply Measure.ext
    intro s hs
    have hsum : episodeLaw Unit Unit oneChain oneChain.mu s =
        ∑' sk : Skel Unit Unit, (skelWeight Unit Unit oneChain.Q oneChain.U
          oneChain.mu sk • Measure.map (fun y : ℝ => (sk, y))
          (oneChain.rho sk.2.2)) s := by
      unfold episodeLaw
      rw [Measure.sum_apply _ hs]
    rw [hsum, tsum_eq_single oneSkel]
    · rw [hsingle]
    · intro sk hne
      rw [hw0 sk hne, zero_smul]
      rfl
  have hPI : ∀ y : ℝ, pathIncrement Unit Unit 0 (oneSkel, y) () = y := by
    intro y
    unfold pathIncrement oneSkel
    dsimp only
    simp
  have hraw0 : pathIncrement Unit Unit (0 : Unit → ℝ) (oneSkel, (0 : ℝ)) () = 0 := by
    rw [hPI]
  have hraw2 : pathIncrement Unit Unit (0 : Unit → ℝ) (oneSkel, (2 : ℝ)) () = 2 := by
    rw [hPI]
  have hc_half : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hgen : ∀ g : Episode Unit Unit → ℝ, ∫ ω, g ω ∂
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, (0 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, (2 : ℝ))) =
      1 / 2 * g (oneSkel, (0 : ℝ)) + 1 / 2 * g (oneSkel, (2 : ℝ)) := by
    intro g
    have i0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, (0 : ℝ))) :=
      ((MeasureTheory.integrable_dirac (by simp : ‖g (oneSkel, (0 : ℝ))‖ₑ <
        ⊤)).smul_measure hc_half)
    have i1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (oneSkel, (2 : ℝ))) :=
      ((MeasureTheory.integrable_dirac (by simp : ‖g (oneSkel, (2 : ℝ))‖ₑ <
        ⊤)).smul_measure hc_half)
    rw [MeasureTheory.integral_add_measure i0 i1,
      MeasureTheory.integral_smul_measure g (1 / 2),
      MeasureTheory.integral_smul_measure g (1 / 2),
      MeasureTheory.integral_dirac g _, MeasureTheory.integral_dirac g _]
    simp
  have hmean : expectedIncrement Unit Unit oneChain 0 () = 1 := by
    unfold expectedIncrement
    rw [hmix]
    have h := hgen (fun ω : Episode Unit Unit => pathIncrement Unit Unit 0 ω ())
    rw [hraw0, hraw2] at h
    linarith [h]
  have hsq0 : (centeredNoise Unit Unit oneChain 0 (oneSkel, (0 : ℝ)) ()) ^ 2 = 1 := by
    unfold centeredNoise
    rw [hraw0, hmean]
    norm_num
  have hsq2 : (centeredNoise Unit Unit oneChain 0 (oneSkel, (2 : ℝ)) ()) ^ 2 = 1 := by
    unfold centeredNoise
    rw [hraw2, hmean]
    norm_num
  rw [hmix]
  have h := hgen (fun ω : Episode Unit Unit => (centeredNoise Unit Unit oneChain 0 ω ()) ^ 2)
  rw [hsq0, hsq2] at h
  linarith [h]

/-- The zero-return realization has positive `episodeLaw` mass but zero increment. -/
theorem oneControl_zero :
    0 < episodeLaw Unit Unit oneChain oneChain.mu {(oneSkel, 0)} ∧
      pathIncrement Unit Unit 0 (oneSkel, 0) () = 0 := by
  classical
  have hmeas : MeasurableSet ({(oneSkel, 0)} : Set (Episode Unit Unit)) := by
    rw [← Set.singleton_prod_singleton (a := oneSkel) (b := (0 : ℝ))]
    exact MeasurableSet.prod (s := ({oneSkel} : Set (Skel Unit Unit))) (t := ({(0 : ℝ)} :
      Set ℝ)) trivial (MeasurableSet.singleton (0 : ℝ))
  have hmap_meas : Measurable (fun y : ℝ => (oneSkel, y)) :=
    measurable_const.prodMk measurable_id
  have hpre : (fun y : ℝ => (oneSkel, y)) ⁻¹' ({(oneSkel, 0)} : Set (Episode Unit Unit)) = {0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact (Prod.mk.injEq _ _ _ _).mp h |>.2
    · intro h
      rw [h]
  have hweight : skelWeight Unit Unit oneChain.Q oneChain.U oneChain.mu oneSkel = 1 := by
    unfold skelWeight oneSkel
    dsimp only
    simp [oneChain, ENNReal.ofReal_one]
  have hr0 : oneChain.rho () {0} = 1 / 2 := by
    have hA : oneChain.rho () = (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
      simp [oneChain]
    rw [hA, add_apply, smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply]
    simp only [Set.indicator_singleton]
    have h20 : ¬ ((2 : ℝ) = 0) := by norm_num
    simp [h20]
  have hsingle_pos : 0 < (skelWeight Unit Unit oneChain.Q oneChain.U oneChain.mu oneSkel •
    Measure.map (fun y : ℝ => (oneSkel, y)) (oneChain.rho oneSkel.2.2)) {(oneSkel, 0)} := by
    have hsk : oneSkel.2.2 = () := rfl
    rw [hweight, one_smul, Measure.map_apply hmap_meas hmeas, hpre, hsk, hr0]
    exact ENNReal.div_pos (by simp) (by simp)
  have hsum_eq : episodeLaw Unit Unit oneChain oneChain.mu {(oneSkel, 0)} =
      ∑' sk : Skel Unit Unit, (skelWeight Unit Unit oneChain.Q oneChain.U oneChain.mu sk •
        Measure.map (fun y : ℝ => (sk, y)) (oneChain.rho sk.2.2)) {(oneSkel, 0)} := by
    unfold episodeLaw
    rw [Measure.sum_apply _ hmeas]
  have hpos : 0 < episodeLaw Unit Unit oneChain oneChain.mu {(oneSkel, 0)} := by
    rw [hsum_eq]
    let F : Skel Unit Unit → ENNReal := fun sk =>
      (skelWeight Unit Unit oneChain.Q oneChain.U
        oneChain.mu sk •
        Measure.map (fun y : ℝ => (sk, y))
          (oneChain.rho sk.2.2)) {(oneSkel, 0)}
    change 0 < ∑' sk, F sk
    have hsingleF : 0 < F oneSkel := hsingle_pos
    have hle : F oneSkel ≤ ∑' sk, F sk :=
      le_tsum F oneSkel
    exact lt_of_lt_of_le hsingleF hle
  have hincr : pathIncrement Unit Unit 0 (oneSkel, 0) () = 0 := by
    unfold pathIncrement oneSkel
    dsimp only
    simp
  exact ⟨hpos, hincr⟩

end Cslib.MachineLearning.AbsorbingTDTests
