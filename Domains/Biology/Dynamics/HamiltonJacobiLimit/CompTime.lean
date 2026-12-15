/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Compensated
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Cadlag

/-!
# The compensator in continuous time

Draft. The compensator `∫_0^s q(X u) D(X u) du` of an observable along the jump–hold path, as
a finite sum over the holding intervals, and the bound
`|f(X s) - f(x) - comp(s)| ≤ |M k| + E k |D(Y k)|` for `T k ≤ s < T (k + 1)` while the path is
alive.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal

namespace CompTime

variable {S : Type*}

/-- The compensator up to time `s`: `∑_j q(Y j) D(Y j) |[T j, T (j+1)) ∩ [0, s]|`. -/
noncomputable def comp (q D : S → ℝ) (x : S) (ω : ℕ → (S → S) × ℝ) (s : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ N, s < JumpHold.jumpTime q x ω N then
    ∑ j ∈ Finset.range (Nat.find h), q (ctmcJumpChain x ω j) * D (ctmcJumpChain x ω j) *
      (min s (JumpHold.jumpTime q x ω (j + 1)) - min s (JumpHold.jumpTime q x ω j))
  else 0

theorem jumpTime_succ (q : S → ℝ) (x : S) (ω : ℕ → (S → S) × ℝ) (j : ℕ) :
    JumpHold.jumpTime q x ω (j + 1) =
      JumpHold.jumpTime q x ω j + JumpHold.holdingTime q x ω j := by
  simp [JumpHold.jumpTime, Finset.sum_range_succ]

/-- The compensator on a holding interval. -/
theorem comp_eq {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k : ℕ}
    (hk1 : JumpHold.jumpTime q x ω k ≤ s) (hk2 : s < JumpHold.jumpTime q x ω (k + 1)) :
    comp q D x ω s = ∑ j ∈ Finset.range k, (ω j).2 * D (ctmcJumpChain x ω j) +
      (s - JumpHold.jumpTime q x ω k) * q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k) := by
  classical
  have hmono := CadlagPath.jumpTime_mono hq hE (x := x)
  have h : ∃ N, s < JumpHold.jumpTime q x ω N := ⟨k + 1, hk2⟩
  have hfind : Nat.find h = k + 1 := by
    refine (Nat.find_eq_iff h).2 ⟨hk2, fun n hn => ?_⟩
    exact not_lt.mpr ((hmono (Nat.lt_succ_iff.mp hn)).trans hk1)
  simp only [comp, h, ↓reduceDIte, hfind]
  rw [Finset.sum_range_succ, min_eq_left hk2.le, min_eq_right hk1]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
    rw [min_eq_right ((hmono hj').trans hk1), min_eq_right ((hmono (Nat.le_succ j)).trans
      ((hmono hj').trans hk1)), jumpTime_succ, add_sub_cancel_left]
    unfold JumpHold.holdingTime
    field_simp [(hq (ctmcJumpChain x ω j)).ne']
  · ring

/-- The compensator truncated at `N` jumps; it equals `comp` before the `N`-th jump. -/
noncomputable def compN (q D : S → ℝ) (x : S) (ω : ℕ → (S → S) × ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, q (ctmcJumpChain x ω j) * D (ctmcJumpChain x ω j) *
    (min s (JumpHold.jumpTime q x ω (j + 1)) - min s (JumpHold.jumpTime q x ω j))

theorem continuous_compN (q D : S → ℝ) (x : S) (ω : ℕ → (S → S) × ℝ) (N : ℕ) :
    Continuous (compN q D x ω N) := by
  unfold compN; fun_prop

/-- On a holding interval before the `N`-th jump, the truncated compensator is the compensator. -/
theorem compN_eq {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k N : ℕ} (hkN : k < N)
    (hk1 : JumpHold.jumpTime q x ω k ≤ s) (hk2 : s < JumpHold.jumpTime q x ω (k + 1)) :
    compN q D x ω N s = comp q D x ω s := by
  have hmono := CadlagPath.jumpTime_mono hq hE (x := x)
  rw [comp_eq hq D x hE hk1 hk2, compN, ← Finset.sum_range_add_sum_Ico _ hkN.le,
    Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨le_rfl, hkN⟩) fun j hj hjk => ?_]
  · rw [min_eq_left hk2.le, min_eq_right hk1]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
      rw [min_eq_right ((hmono hj').trans hk1), min_eq_right ((hmono (Nat.le_succ j)).trans
        ((hmono hj').trans hk1)), jumpTime_succ, add_sub_cancel_left]
      unfold JumpHold.holdingTime
      field_simp [(hq (ctmcJumpChain x ω j)).ne']
    · ring
  · have hkj : k + 1 ≤ j := lt_of_le_of_ne (Finset.mem_Ico.1 hj).1 (Ne.symm hjk)
    rw [min_eq_left (hk2.le.trans (hmono hkj)), min_eq_left (hk2.le.trans (hmono (hkj.trans
      (Nat.le_succ j)))), sub_self, mul_zero]

/-- On a closed holding interval before the `N`-th jump, the truncated compensator is affine. -/
theorem compN_eq_Icc {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k N : ℕ} (hkN : k < N)
    (hk1 : JumpHold.jumpTime q x ω k ≤ s) (hk2 : s ≤ JumpHold.jumpTime q x ω (k + 1)) :
    compN q D x ω N s = compN q D x ω N (JumpHold.jumpTime q x ω k) +
      (s - JumpHold.jumpTime q x ω k) * (q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)) := by
  have hmono := CadlagPath.jumpTime_mono hq hE (x := x)
  unfold compN
  rw [← Finset.sum_range_add_sum_Ico _ hkN.le, ← Finset.sum_range_add_sum_Ico _ hkN.le,
    Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨le_rfl, hkN⟩) fun j hj hjk => ?_,
    Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨le_rfl, hkN⟩) fun j hj hjk => ?_]
  · rw [min_eq_left hk2, min_eq_right hk1, min_eq_left ((hmono (Nat.le_succ k))),
      min_self, sub_self, mul_zero, add_zero]
    have : ∑ j ∈ Finset.range k, q (ctmcJumpChain x ω j) * D (ctmcJumpChain x ω j) *
        (min s (JumpHold.jumpTime q x ω (j + 1)) - min s (JumpHold.jumpTime q x ω j)) =
        ∑ j ∈ Finset.range k, q (ctmcJumpChain x ω j) * D (ctmcJumpChain x ω j) *
        (min (JumpHold.jumpTime q x ω k) (JumpHold.jumpTime q x ω (j + 1)) -
          min (JumpHold.jumpTime q x ω k) (JumpHold.jumpTime q x ω j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
      rw [min_eq_right ((hmono hj').trans hk1), min_eq_right ((hmono (Nat.le_succ j)).trans
        ((hmono hj').trans hk1)), min_eq_right (hmono hj'),
        min_eq_right ((hmono (Nat.le_succ j)).trans (hmono hj'))]
    rw [this]; ring
  · have hkj : k + 1 ≤ j := lt_of_le_of_ne (Finset.mem_Ico.1 hj).1 (Ne.symm hjk)
    rw [min_eq_left ((hmono (Nat.le_succ k)).trans (hmono hkj)), min_eq_left
      ((hmono (Nat.le_succ k)).trans (hmono (hkj.trans (Nat.le_succ j)))), sub_self, mul_zero]
  · have hkj : k + 1 ≤ j := lt_of_le_of_ne (Finset.mem_Ico.1 hj).1 (Ne.symm hjk)
    rw [min_eq_left (hk2.trans (hmono hkj)), min_eq_left (hk2.trans (hmono (hkj.trans
      (Nat.le_succ j)))), sub_self, mul_zero]

/-- The left derivative of the truncated compensator on a holding interval. -/
theorem hasDerivWithinAt_compN_left {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k N : ℕ} (hkN : k < N)
    (hk1 : JumpHold.jumpTime q x ω k < s) (hk2 : s ≤ JumpHold.jumpTime q x ω (k + 1)) :
    HasDerivWithinAt (compN q D x ω N)
      (q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)) (Iic s) s := by
  set c := q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)
  have haff : HasDerivWithinAt (fun z => compN q D x ω N s + (z - s) * c) c (Iic s) s :=
    (((hasDerivAt_id s).sub_const s).mul_const c).const_add _ |>.hasDerivWithinAt
      |>.congr_deriv (by simp)
  refine haff.congr_of_eventuallyEq ?_ (by simp)
  have hmem : Ioc (JumpHold.jumpTime q x ω k) s ∈ 𝓝[≤] s := Ioc_mem_nhdsLE hk1
  filter_upwards [hmem] with z hz
  rw [compN_eq_Icc hq D x hE hkN hz.1.le (hz.2.trans hk2),
    compN_eq_Icc hq D x hE hkN hk1.le hk2]
  ring

/-- The right derivative of the truncated compensator on a holding interval. -/
theorem hasDerivWithinAt_compN {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k N : ℕ} (hkN : k < N)
    (hk1 : JumpHold.jumpTime q x ω k ≤ s) (hk2 : s < JumpHold.jumpTime q x ω (k + 1)) :
    HasDerivWithinAt (compN q D x ω N)
      (q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)) (Ici s) s := by
  set c := q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)
  have haff : HasDerivWithinAt (fun z => compN q D x ω N s + (z - s) * c) c (Ici s) s :=
    (((hasDerivAt_id s).sub_const s).mul_const c).const_add _ |>.hasDerivWithinAt
      |>.congr_deriv (by simp)
  refine haff.congr_of_eventuallyEq ?_ (by simp)
  have hmem : Ico s (JumpHold.jumpTime q x ω (k + 1)) ∈ 𝓝[≥] s := Ico_mem_nhdsGE hk2
  filter_upwards [hmem] with z hz
  rw [compN_eq hq D x hE hkN (hk1.trans hz.1) hz.2, compN_eq hq D x hE hkN hk1 hk2,
    comp_eq hq D x hE (hk1.trans hz.1) hz.2, comp_eq hq D x hE hk1 hk2]
  ring

variable [MeasurableSpace S]

/-- **The continuous-time compensated observable is controlled by the martingale and the clock
of the current holding interval.** -/
theorem abs_sub_comp_le {P : S → PMF S} {f : S → ℝ} {κ : ℝ} {U : Set S}
    (hκU : ∀ y ∈ U, ∀ z ∈ (P y).support, |f z - f y| ≤ κ) {q : S → ℝ} (hq0 : ∀ y, 0 < q y)
    (x : S) (t : ℝ) {ω : ℕ → (S → S) × ℝ} (hsupp : ∀ j y, (ω j).1 y ∈ (P y).support)
    (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k : ℕ} (hk1 : JumpHold.jumpTime q x ω k ≤ s)
    (hk2 : s < JumpHold.jumpTime q x ω (k + 1)) (hst : s ≤ t)
    (hU : ω ∈ Compensated.inU x U k) :
    |f (JumpHold.path q x ω s) - f x - comp q (Compensated.drift P f κ) x ω s| ≤
      |StepMartingale.mart (Compensated.alive q x U t) (fun j ω => ctmcJumpChain x ω j)
          (Compensated.test P f κ U) k ω| +
        (ω k).2 * |Compensated.drift P f κ (ctmcJumpChain x ω k)| := by
  have halive : ω ∈ Compensated.alive q x U t k := ⟨hU, hk1.trans hst⟩
  rw [JumpHold.path_eq_ctmcJumpChain hq0 hE hk1 hk2, comp_eq hq0 _ x hE hk1 hk2,
    Compensated.mart_eq hκU q hq0 x t hsupp hE halive]
  set D := Compensated.drift P f κ
  have hH : s - JumpHold.jumpTime q x ω k < JumpHold.holdingTime q x ω k := by
    rw [jumpTime_succ] at hk2; linarith
  have hs0 : 0 ≤ s - JumpHold.jumpTime q x ω k := sub_nonneg.mpr hk1
  have hbd : |(s - JumpHold.jumpTime q x ω k) * q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)|
      ≤ (ω k).2 * |D (ctmcJumpChain x ω k)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_pos (hq0 _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : JumpHold.holdingTime q x ω k * q (ctmcJumpChain x ω k) = (ω k).2 := by
      unfold JumpHold.holdingTime; field_simp [(hq0 (ctmcJumpChain x ω k)).ne']
    rw [← this]
    exact mul_le_mul_of_nonneg_right hH.le (hq0 _).le
  calc |f (ctmcJumpChain x ω k) - f x - (∑ j ∈ Finset.range k, (ω j).2 * D (ctmcJumpChain x ω j) +
        (s - JumpHold.jumpTime q x ω k) * q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k))|
      = |(f (ctmcJumpChain x ω k) - f x - ∑ j ∈ Finset.range k,
          (ω j).2 * D (ctmcJumpChain x ω j)) - (s - JumpHold.jumpTime q x ω k) *
          q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl hbd)

section Clock

variable [Countable S] [MeasurableSingletonClass S]

omit [Countable S] [MeasurableSingletonClass S] in
theorem measureReal_clock_gt (P : S → PMF S) {y : ℝ} (hy : 0 ≤ y) :
    (JumpHold.stepMeasure P).real {e | y < e.2} = Real.exp (-y) := by
  have hlaw : HasLaw (fun e : (S → S) × ℝ => e.2) (expMeasure 1) (JumpHold.stepMeasure P) :=
    ⟨measurable_snd.aemeasurable, Compensated.map_snd_stepMeasure⟩
  have h := measureReal_le_of_hasLaw_expMeasure one_pos hlaw hy
  have hc : {e : (S → S) × ℝ | y < e.2} = {e | e.2 ≤ y}ᶜ := by ext e; simp
  rw [hc, measureReal_compl (measurableSet_le measurable_snd measurable_const), probReal_univ, h]
  ring_nf

/-- **Few long clocks.** With rates at most `Q` on `U`, the probability that some jump before
`t` while in `U` has clock above `y` is at most `e^{-y} Q (t + 1) / c₀`. -/
theorem measure_exists_clock_gt (P : S → PMF S) {q : S → ℝ} (hq0 : ∀ y, 0 < q y) (x : S)
    {U : Set S} (hq1 : ∀ y ∈ U, 1 ≤ q y) {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : ∀ y ∈ U, q y ≤ Q) {t : ℝ}
    (ht : 0 ≤ t)
    {y : ℝ} (hy : 0 ≤ y) :
    JumpHold.inputMeasure P {ω | ∃ k, ω ∈ Compensated.alive q x U t k ∧ y < (ω k).2} ≤
      ENNReal.ofReal (Real.exp (-y) * (Q * (t + 1)) /
        ∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P) := by
  set ν := JumpHold.stepMeasure P
  set μ := JumpHold.inputMeasure P
  set c₀ := ∫ e, min (max e.2 0) 1 ∂ν
  have hc₀ : 0 < c₀ := Compensated.clockMean_pos
  -- Each jump: the alive event and the clock are independent.
  have hterm : ∀ k, μ.real (Compensated.alive q x U t k ∩ {ω | y < (ω k).2}) =
      μ.real (Compensated.alive q x U t k) * Real.exp (-y) := by
    intro k
    have hA := Compensated.measurableSet_alive q x U t k
    have hB : MeasurableSet {e : (S → S) × ℝ | y < e.2} :=
      measurableSet_lt measurable_const measurable_snd
    have hBω : MeasurableSet {ω : ℕ → (S → S) × ℝ | y < (ω k).2} :=
      measurableSet_lt measurable_const (measurable_pi_apply k).snd
    have h := StepFiltration.setIntegral_step_eq ν k hA
      (g := {e : (S → S) × ℝ | y < e.2}.indicator (1 : (S → S) × ℝ → ℝ))
      (measurable_one.indicator hB) ((integrable_const (1 : ℝ)).indicator hB)
    rw [integral_indicator_one hB, measureReal_clock_gt P hy] at h
    have hcomp : (fun ω : ℕ → (S → S) × ℝ =>
        {e : (S → S) × ℝ | y < e.2}.indicator (1 : (S → S) × ℝ → ℝ) (ω k)) =
        {ω : ℕ → (S → S) × ℝ | y < (ω k).2}.indicator (1 : (ℕ → (S → S) × ℝ) → ℝ) := by
      funext ω; by_cases hω : y < (ω k).2 <;> simp [hω]
    rw [hcomp, integral_indicator_one hBω, measureReal_restrict_apply hBω,
      inter_comm] at h
    exact h
  -- The expected number of alive jumps.
  have hcount : ∀ n, ∑ k ∈ Finset.range n, μ.real (Compensated.alive q x U t k) ≤
      Q * (t + 1) / c₀ := by
    intro n
    by_cases hU : U.Nonempty
    · obtain ⟨z, hz⟩ := hU
      have hclock : ∀ᵐ e ∂ν, 0 ≤ e.2 := by
        have h := JumpHold.ae_clock_nonneg P
        have hmap : (JumpHold.inputMeasure P).map (fun ω => ω 0) = ν := by
          unfold JumpHold.inputMeasure; exact Measure.infinitePi_map_eval _ 0
        have hs : MeasurableSet {e : (S → S) × ℝ | 0 ≤ e.2} :=
          measurableSet_le measurable_const measurable_snd
        rw [← hmap]
        exact (ae_map_iff (measurable_pi_apply 0).aemeasurable hs).2 (h.mono fun ω hω => hω 0)
      have hocc := TimeBound.occupation_le ν hclock q hq0 x (alive := Compensated.inU x U)
        (fun j => Compensated.measurableSet_inU x U j) (U.indicator q)
        (fun w => indicator_nonneg (fun w _ => (hq0 w).le) w)
        (fun w hw => by
          by_contra h
          have hwU : w ∉ U := fun hU => h (hq1 w hU)
          rw [indicator_of_notMem hwU] at hw; exact lt_irrefl 0 hw)
        (fun w => by
          by_cases hw : w ∈ U
          · rw [indicator_of_mem hw]; exact hQ w hw
          · rw [indicator_of_notMem hw]; exact hQ0) ht n
      have heq : ∀ j, ∫ ω in Compensated.inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t},
          U.indicator q (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j)
            ∂Measure.infinitePi (fun _ : ℕ => ν) = μ.real (Compensated.alive q x U t j) := by
        intro j
        have hAm : MeasurableSet (Compensated.inU x U j ∩
            {ω | JumpHold.jumpTime q x ω j ≤ t}) :=
          (StepFiltration.past_le j) _ (Compensated.measurableSet_alive q x U t j)
        calc ∫ ω in Compensated.inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t},
              U.indicator q (ctmcJumpChain x ω j) / q (ctmcJumpChain x ω j)
                ∂Measure.infinitePi (fun _ : ℕ => ν)
            = ∫ ω in Compensated.inU x U j ∩ {ω | JumpHold.jumpTime q x ω j ≤ t}, (1 : ℝ)
                ∂Measure.infinitePi (fun _ : ℕ => ν) :=
              setIntegral_congr_fun hAm fun ω hω => by
                have hY : ctmcJumpChain x ω j ∈ U := hω.1 j le_rfl
                simp only [indicator_of_mem hY]
                exact div_self (hq0 _).ne'
          _ = μ.real (Compensated.alive q x U t j) := by
              rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [Finset.sum_congr rfl fun j _ => heq j] at hocc
      rw [le_div_iff₀ hc₀]
      linarith
    · have : ∀ k, Compensated.alive q x U t k = ∅ := fun k => by
        ext ω
        simp only [mem_empty_iff_false, iff_false]
        intro h
        exact hU ⟨_, h.1 0 (Nat.zero_le _)⟩
      simp only [this, measureReal_empty, Finset.sum_const_zero]
      positivity
  have hU : {ω : ℕ → (S → S) × ℝ | ∃ k, ω ∈ Compensated.alive q x U t k ∧ y < (ω k).2} =
      ⋃ k, (Compensated.alive q x U t k ∩ {ω | y < (ω k).2}) := by
    ext ω; simp
  rw [hU]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
  calc ∑ k ∈ Finset.range n, μ (Compensated.alive q x U t k ∩ {ω | y < (ω k).2})
      = ∑ k ∈ Finset.range n, ENNReal.ofReal
          (μ.real (Compensated.alive q x U t k) * Real.exp (-y)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hterm k, ofReal_measureReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal (∑ k ∈ Finset.range n,
          μ.real (Compensated.alive q x U t k) * Real.exp (-y)) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
    _ ≤ ENNReal.ofReal (Real.exp (-y) * (Q * (t + 1)) / c₀) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul, mul_div_assoc, mul_comm (Real.exp (-y))]
        exact mul_le_mul_of_nonneg_right (hcount n) (Real.exp_pos _).le

end Clock

end CompTime

end WantedExt.Biology.HamiltonJacobiLimitWanted
