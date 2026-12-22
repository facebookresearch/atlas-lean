/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.EpisodeCharge

/-!
# Signed completed-layer series for finite terminating trajectories
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

omit [Fintype T] in
/-- Absolute survivor charge bounded by length times uniform edge bound times survival mass. -/
theorem survivorCharge_abs_le (C : ChainData S T) (nu : S → ℝ)
    (hnu : ∀ s, 0 ≤ nu s) (hQ : ∀ s s', 0 ≤ C.Q s s')
    (a : S → S → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hbound : ∀ s j, |a s j| ≤ K) (k : ℕ) :
    |survivorCharge S T C nu a k| ≤ (k : ℝ) * K * survivalProb S C.Q nu k := by
  classical
  have hmass_nn : ∀ s : Fin (k + 1) → S, 0 ≤ prefixMassAt S T C nu k s := by
    intro s
    simp only [prefixMassAt]
    exact mul_nonneg (hnu _) (Finset.prod_nonneg fun ℓ _ => hQ _ _)
  have hcharge : ∀ s : Fin (k + 1) → S,
      |prefixCharge S a k s| ≤ (k : ℝ) * K := by
    intro s
    simp only [prefixCharge]
    calc |∑ ℓ : Fin k, a (s ℓ.castSucc) (s ℓ.succ)|
        ≤ ∑ ℓ : Fin k, |a (s ℓ.castSucc) (s ℓ.succ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ : Fin k, K := by
          exact Finset.sum_le_sum fun ℓ _ => hbound _ _
      _ = (k : ℝ) * K := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexpand : survivorCharge S T C nu a k =
      ∑ s : Fin (k + 1) → S, prefixMassAt S T C nu k s * prefixCharge S a k s := by
    rfl
  rw [hexpand]
  calc |∑ s : Fin (k + 1) → S, prefixMassAt S T C nu k s * prefixCharge S a k s|
      ≤ ∑ s : Fin (k + 1) → S, |prefixMassAt S T C nu k s * prefixCharge S a k s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin (k + 1) → S, prefixMassAt S T C nu k s * |prefixCharge S a k s| := by
        apply Finset.sum_congr rfl
        intro s _
        rw [abs_mul, abs_of_nonneg (hmass_nn s)]
    _ ≤ ∑ s : Fin (k + 1) → S, prefixMassAt S T C nu k s * ((k : ℝ) * K) := by
        apply Finset.sum_le_sum
        intro s _
        exact mul_le_mul_of_nonneg_left (hcharge s) (hmass_nn s)
    _ = (∑ s : Fin (k + 1) → S, prefixMassAt S T C nu k s) * ((k : ℝ) * K) := by
        rw [Finset.sum_mul]
    _ = survivalProb S C.Q nu k * ((k : ℝ) * K) := by
        rfl
    _ = (k : ℝ) * K * survivalProb S C.Q nu k := by
        ring

/-- Centered partial sums of completed charges tend to zero under row centering
    and square-weighted absorption. -/
theorem sum_completedCharge_tendsto_zero (C : ChainData S T) (nu : S → ℝ)
    (hnu : ∀ s, 0 ≤ nu s) (hQ : ∀ s s', 0 ≤ C.Q s s')
    (hrow : ∀ i : S, (∑ j : S, C.Q i j) + (∑ z : T, C.U i z) = 1)
    (a : S → S → ℝ) (b : S → T → ℝ)
    (hzero : ∀ i : S, (∑ j : S, C.Q i j * a i j) +
      (∑ z : T, C.U i z * b i z) = 0)
    (hsumm : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * survivalProb S C.Q nu k)) :
    Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, completedCharge S T C nu a b k)
      Filter.atTop (nhds 0) := by
  classical
  let K : ℝ := ∑ s : S, ∑ j : S, |a s j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun s _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hbound : ∀ s j, |a s j| ≤ K := by
    intro s j
    have h1 : |a s j| ≤ ∑ j' : S, |a s j'| :=
      Finset.single_le_sum (f := fun j' : S => |a s j'|) (s := (Finset.univ : Finset S))
        (fun j' _ => abs_nonneg (a s j')) (Finset.mem_univ j)
    have h2 : (∑ j' : S, |a s j'|) ≤ K :=
      Finset.single_le_sum (f := fun s' : S => ∑ j' : S, |a s' j'|)
        (s := (Finset.univ : Finset S))
        (fun s' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (a s' j'))
        (Finset.mem_univ s)
    exact le_trans h1 h2
  have hsurv_nn : ∀ k, 0 ≤ survivalProb S C.Q nu k := by
    intro k
    simp only [survivalProb]
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (hnu _) (Finset.prod_nonneg fun ℓ _ => hQ _ _)
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, completedCharge S T C nu a b k
      = -survivorCharge S T C nu a N :=
    fun N => sum_completedCharge_eq_neg_survivorCharge S T C nu a b hrow hzero N
  have hNle : ∀ N : ℕ, (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    intro N
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [sq_nonneg ((N : ℝ) + 1)]
  have hupper : ∀ N : ℕ, |survivorCharge S T C nu a N|
      ≤ K * (((N : ℝ) + 1) ^ 2 * survivalProb S C.Q nu N) := by
    intro N
    have h1 := survivorCharge_abs_le S T C nu hnu hQ a K hK hbound N
    have h2 : (N : ℝ) * K * survivalProb S C.Q nu N
        ≤ K * (((N : ℝ) + 1) ^ 2 * survivalProb S C.Q nu N) := by
      have hbase : (N : ℝ) * K ≤ ((N : ℝ) + 1) ^ 2 * K :=
        mul_le_mul_of_nonneg_right (hNle N) hK
      have hmul := mul_le_mul_of_nonneg_right hbase (hsurv_nn N)
      calc (N : ℝ) * K * survivalProb S C.Q nu N
          ≤ (((N : ℝ) + 1) ^ 2 * K) * survivalProb S C.Q nu N := hmul
        _ = K * (((N : ℝ) + 1) ^ 2 * survivalProb S C.Q nu N) := by ring
    exact le_trans h1 h2
  have hlim0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * survivalProb S C.Q nu k)
      Filter.atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  have hKlim : Filter.Tendsto (fun k : ℕ => K * (((k : ℝ) + 1) ^ 2 * survivalProb S C.Q nu k))
      Filter.atTop (nhds (K * 0)) :=
    Filter.Tendsto.const_mul K hlim0
  simp only [mul_zero] at hKlim
  have hLo : Filter.Tendsto
      (fun k : ℕ => -(K * (((k : ℝ) + 1) ^ 2 * survivalProb S C.Q nu k)))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [neg_zero] using hKlim.neg
  have hsign : Filter.Tendsto (fun N : ℕ => survivorCharge S T C nu a N)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hLo hKlim
      (fun N => (abs_le.mp (hupper N)).1) (fun N => (abs_le.mp (hupper N)).2)
  have hneg : Filter.Tendsto (fun N : ℕ => -survivorCharge S T C nu a N)
      Filter.atTop (nhds 0) := by
    simpa using hsign.neg
  exact hneg.congr' (Filter.Eventually.of_forall fun N => (htel N).symm)

/-- Completed layers sum to the actual centered episode integral without any centering
    assumption on the decomposition. -/
theorem hasSum_completedCharge_centered [DecidableEq S]
    (C : ChainData S T) (h : IsAbsorbingModel S T C)
    (nu : S → ℝ) (hnu : ∀ s, 0 ≤ nu s)
    (hsupp : ∀ s, 0 < nu s → Accessible S T C s)
    (v : S → ℝ) (i : S) (c : ℝ)
    (hint : MeasureTheory.Integrable
      (fun e : Episode S T => pathIncrement S T v e i - (visitCount S T i e.1 : ℝ) * c)
      (episodeLaw S T C nu)) :
    HasSum (fun k => completedCharge S T C nu
      (fun s j => if s = i then v j - v i - c else 0)
      (fun s z => if s = i then (∫ y, y ∂C.rho z) - v i - c else 0) k)
      (∫ e, (pathIncrement S T v e i - (visitCount S T i e.1 : ℝ) * c) ∂episodeLaw S T C nu) := by
  classical
  let G : Episode S T → ℝ :=
    fun e => pathIncrement S T v e i - (visitCount S T i e.1 : ℝ) * c
  let f : Skel S T → ℝ :=
    fun sk => ∫ ω, G ω ∂(skelWeight S T C.Q C.U nu sk •
      MeasureTheory.Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2))
  have hHas : HasSum f (∫ e, G e ∂episodeLaw S T C nu) := by
    have hbase : HasSum (fun sk : Skel S T => ∫ ω, G ω ∂(skelWeight S T C.Q C.U nu sk •
        MeasureTheory.Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2)))
        (∫ e, G e ∂MeasureTheory.Measure.sum (fun sk : Skel S T => skelWeight S T C.Q C.U nu sk •
          MeasureTheory.Measure.map (fun y : ℝ => (sk, y)) (C.rho sk.2.2))) :=
      MeasureTheory.hasSum_integral_measure hint
    simpa only [episodeLaw, f, G] using hbase
  have hpoint : ∀ (k : ℕ) (s : Fin (k + 1) → S) (z : T),
      f ⟨k, s, z⟩ = prefixMassAt S T C nu k s * C.U (s (Fin.last k)) z *
        (prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
          (if s (Fin.last k) = i then (∫ y, y ∂C.rho z) - v i - c else 0)) := by
    intro k s z
    have hw : skelWeight S T C.Q C.U nu (⟨k, s, z⟩ : Skel S T)
        = ENNReal.ofReal (nu (s 0)) *
          (∏ ℓ : Fin k, ENNReal.ofReal (C.Q (s ℓ.castSucc) (s ℓ.succ))) *
          ENNReal.ofReal (C.U (s (Fin.last k)) z) := rfl
    let : MeasureTheory.IsProbabilityMeasure (C.rho z) := h.rho_prob z
    have hcond : (skelWeight S T C.Q C.U nu (⟨k, s, z⟩ : Skel S T) ≠ 0) →
        MeasureTheory.Integrable (fun y : ℝ => y) (C.rho z) := by
      intro hwne
      have hreach : TerminalReachable S T C z :=
        terminalReachable_of_pos_skelWeight S T C nu hsupp ⟨k, s, z⟩
          (pos_iff_ne_zero.mpr hwne)
      have hmem : MeasureTheory.MemLp (fun y : ℝ => y) 2 (C.rho z) :=
        h.rho_second z hreach
      exact hmem.integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hone := integral_skeleton_pathIncrement_sub_visits S T v i c k s z
      (skelWeight S T C.Q C.U nu (⟨k, s, z⟩ : Skel S T)) (C.rho z) hcond
    have hwReal : (skelWeight S T C.Q C.U nu (⟨k, s, z⟩ : Skel S T)).toReal
        = prefixMassAt S T C nu k s * C.U (s (Fin.last k)) z := by
      rw [hw, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
      have hQeq : ∏ ℓ : Fin k, (ENNReal.ofReal (C.Q (s ℓ.castSucc) (s ℓ.succ))).toReal
          = ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ) := by
        apply Finset.prod_congr rfl
        intro ℓ _
        exact ENNReal.toReal_ofReal (h.Q_nonneg _ _)
      rw [hQeq, ENNReal.toReal_ofReal (hnu _), ENNReal.toReal_ofReal (h.U_nonneg _ _)]
      simp only [prefixMassAt]
    have hfval : f (⟨k, (s, z)⟩ : Skel S T)
        = (skelWeight S T C.Q C.U nu (⟨k, s, z⟩ : Skel S T)).toReal *
          (prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
            (if s (Fin.last k) = i then (∫ y, y ∂C.rho z) - v i - c else 0)) := by
      simpa only [f, G] using hone
    calc f (⟨k, (s, z)⟩ : Skel S T)
        = (skelWeight S T C.Q C.U nu (⟨k, s, z⟩ : Skel S T)).toReal *
          (prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
            (if s (Fin.last k) = i then (∫ y, y ∂C.rho z) - v i - c else 0)) := hfval
      _ = prefixMassAt S T C nu k s * C.U (s (Fin.last k)) z *
          (prefixCharge S (fun s₀ s₁ => if s₀ = i then v s₁ - v i - c else 0) k s +
            (if s (Fin.last k) = i then (∫ y, y ∂C.rho z) - v i - c else 0)) := by
          rw [hwReal]
  have hfibSum : ∀ k : ℕ, (∑ q : (Fin (k + 1) → S) × T, f ⟨k, q⟩)
      = completedCharge S T C nu
        (fun s j => if s = i then v j - v i - c else 0)
        (fun s z => if s = i then (∫ y, y ∂C.rho z) - v i - c else 0) k := by
    intro k
    rw [Fintype.sum_prod_type]
    simp only [completedCharge]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro z _
    exact hpoint k s z
  have hfibHas : ∀ k : ℕ, HasSum (fun c : (Fin (k + 1) → S) × T => f ⟨k, c⟩)
      (completedCharge S T C nu
        (fun s j => if s = i then v j - v i - c else 0)
        (fun s z => if s = i then (∫ y, y ∂C.rho z) - v i - c else 0) k) := by
    intro k
    have hsum := hasSum_fintype (fun q : (Fin (k + 1) → S) × T => f ⟨k, q⟩)
    rw [hfibSum k] at hsum
    exact hsum
  have hfinal : HasSum (fun k => completedCharge S T C nu
      (fun s j => if s = i then v j - v i - c else 0)
      (fun s z => if s = i then (∫ y, y ∂C.rho z) - v i - c else 0) k)
      (∫ e, G e ∂episodeLaw S T C nu) :=
    HasSum.sigma hHas hfibHas
  simpa only [G] using hfinal

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
