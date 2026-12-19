/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching
import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward equations and branching property of the drug-sanctuary model

Two statements about the population process of
`Domains.Biology.CancerGenomics.DrugSanctuaryBranching`, for parameters in the ranges of
`Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`, `m > 0`,
`0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`:

* `isBackwardSolution_generatingFunction`: the generating functions `F_k(X; t)` of the lineages
  of one cell solve the backward equations (Eq. (4) of the source) from `x` on `[0, ∞)`.
* `populationGF_eq_prod`: at every time `t ≥ 0`, the generating function of the population
  started from counts `n₀` is `∏_k F_k(X; t) ^ n₀_k` (cells act independently).

The initial condition `F_k(X; 0) = x_k` is proved as
`Domains.Biology.CancerGenomics.DrugSanctuaryBranching.generatingFunction_zero`.

## References

* F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate
  the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142,
  <https://doi.org/10.1371/journal.pcbi.1004142>: Materials and Methods, Eq. (4), and S1 Text,
  section "Analysis", Eqs. (2)-(4) and (6).
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

open Set MeasureTheory Filter Topology ProbabilityTheory
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open MathlibExt.Probability.Process
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

section Helpers

private abbrev State := CellType → ℕ

/-- The product generating function `∏_k F(max 0 t)_k ^ n_k`, clamped at `t = 0` so it is
continuous on all of `ℝ`. -/
private noncomputable def prodGF (F : ℝ → CellType → ℝ) (n : State) (t : ℝ) : ℝ :=
  ∏ k : CellType, F (max 0 t) k ^ n k

private lemma prodGF_eq_of_nonneg (F : ℝ → CellType → ℝ) (n : State) {t : ℝ} (ht : 0 ≤ t) :
    prodGF F n t = ∏ k : CellType, F t k ^ n k := by
  simp [prodGF, max_eq_right ht]

private lemma prodGF_zero (F : ℝ → CellType → ℝ) (n : State) :
    prodGF F n 0 = ∏ k : CellType, F 0 k ^ n k := by
  simp [prodGF]

private lemma prodGF_mem_Icc {P : Params} (hP : P.IsValid) {x : CellType → ℝ} (hx : x ∈ Icc 0 1)
    {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution P x F) (n : State) (t : ℝ) :
    0 ≤ prodGF F n t ∧ prodGF F n t ≤ 1 := by
  have hmem := hF.mem_Icc hP hx (le_max_left 0 t)
  have hnn : ∀ k : CellType, 0 ≤ F (max 0 t) k ^ n k := fun k => pow_nonneg (hmem.1 k) _
  have hle : ∀ k : CellType, F (max 0 t) k ^ n k ≤ 1 := fun k => pow_le_one₀ (hmem.1 k) (hmem.2 k)
  refine ⟨Finset.prod_nonneg fun k _ => hnn k, ?_⟩
  unfold prodGF
  have haux : ∀ s : Finset CellType, ∏ k ∈ s, F (max 0 t) k ^ n k ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      calc
        F (max 0 t) a ^ n a * ∏ k ∈ s, F (max 0 t) k ^ n k
            ≤ 1 * 1 := mul_le_mul (hle a) ih (Finset.prod_nonneg fun k _ => hnn k) zero_le_one
        _ = 1 := one_mul 1
  exact haux Finset.univ

private lemma continuous_prodGF {P : Params} {x : CellType → ℝ} {F : ℝ → CellType → ℝ}
    (hF : IsBackwardSolution P x F) (n : State) : Continuous (prodGF F n) := by
  unfold prodGF
  have hFc : Continuous fun t : ℝ => F (max 0 t) :=
    hF.2.1.comp_continuous (continuous_const.max continuous_id) fun t => le_max_left 0 t
  have hk : ∀ k : CellType, Continuous fun t : ℝ => F (max 0 t) k ^ n k := fun k =>
    ((continuous_apply k).comp hFc).pow (n k)
  fun_prop

/-- Product identity for `n - Pi.single k 1`. -/
private lemma prod_sub_single {f : CellType → ℝ} {n : State} {k : CellType} :
    (∏ j : CellType, f j ^ ((n - Pi.single k 1 : State) j)) =
      (∏ j ∈ Finset.univ.erase k, f j ^ n j) * f k ^ (n k - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Pi.sub_apply, Pi.single_eq_of_ne hjk]
  · simp [Pi.sub_apply, Pi.single_eq_same]

/-- Product identity for `n + Pi.single k 1`. -/
private lemma prod_add_single {f : CellType → ℝ} (n : State) (k : CellType) :
    (∏ j : CellType, f j ^ ((n + Pi.single k 1 : State) j)) =
      (∏ j : CellType, f j ^ n j) * f k := by
  have h1 := (Finset.mul_prod_erase Finset.univ
    (fun j => f j ^ ((n + Pi.single k 1 : State) j)) (Finset.mem_univ k)).symm
  have h2 := (Finset.mul_prod_erase Finset.univ
    (fun j => f j ^ n j) (Finset.mem_univ k)).symm
  rw [h1, h2]
  have herase :
      (∏ j ∈ Finset.univ.erase k, f j ^ ((n + Pi.single k 1 : State) j)) =
      (∏ j ∈ Finset.univ.erase k, f j ^ n j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Pi.add_apply, Pi.single_eq_of_ne hjk]
  rw [herase, Pi.add_apply, Pi.single_eq_same, pow_succ]
  ring

/-- Product identity for `n - Pi.single k 1 + Pi.single (migrantType k) 1`. -/
private lemma prod_migrate {f : CellType → ℝ} {n : State} {k : CellType} :
    (∏ j : CellType, f j ^ ((n - Pi.single k 1 + Pi.single (migrantType k) 1 : State) j)) =
      (∏ j ∈ Finset.univ.erase k, f j ^ n j) * f k ^ (n k - 1) * f (migrantType k) := by
  rw [prod_add_single (n - Pi.single k 1), prod_sub_single]

/-- Derivative of `prodGF F n` on `Ici u` equals the generator applied to `prodGF F · u`. -/
private lemma hasDerivWithinAt_prodGF {P : Params} {x : CellType → ℝ} {F : ℝ → CellType → ℝ}
    (hF : IsBackwardSolution P x F) (n : State) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (prodGF F n)
      (∑ e : CellType × Fin 4,
        eventRate P e n * (prodGF F (successor e n) u - prodGF F n u))
      (Ici u) u := by
  have hEqOn : EqOn (prodGF F n) (fun s => ∏ k : CellType, F s k ^ n k) (Ici u) := by
    intro s hs
    exact prodGF_eq_of_nonneg F n (hu.trans hs)
  have hderiv_k : ∀ k : CellType,
      HasDerivWithinAt (fun s => F s k ^ n k)
        ((n k : ℝ) * F u k ^ (n k - 1) * backwardField P (F u) k) (Ici u) u := by
    intro k
    have hFk : HasDerivWithinAt (fun s => F s k) (backwardField P (F u) k) (Ici u) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CellType => ℝ) k).hasFDerivAt
        |>.comp_hasDerivWithinAt u (hF.2.2 u hu)
    have hpow := hFk.pow (n k)
    convert hpow using 1
  have hprod : HasDerivWithinAt (fun s => ∏ k : CellType, F s k ^ n k)
      (∑ k : CellType,
        (∏ j ∈ Finset.univ.erase k, F u j ^ n j) *
          ((n k : ℝ) * F u k ^ (n k - 1) * backwardField P (F u) k)) (Ici u) u := by
    simpa only [smul_eq_mul] using
      HasDerivWithinAt.fun_finsetProd (u := Finset.univ) fun k _ => hderiv_k k
  have hprod' := hprod.congr hEqOn (hEqOn (le_refl u))
  convert hprod' using 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hnk : n k = 0
  · simp [hnk, eventRate]
  · have hk1 : 1 ≤ n k := Nat.one_le_iff_ne_zero.mpr hnk
    have hfin4 : ∀ g : Fin 4 → ℝ, (∑ i : Fin 4, g i) = g 0 + g 1 + g 2 + g 3 := by
      intro g; simp [Fin.sum_univ_four]
    rw [hfin4]
    simp only [eventRate, successor, Fin.isValue, ↓reduceIte,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      prodGF_eq_of_nonneg F _ hu]
    set R : ℝ := ∏ j ∈ Finset.univ.erase k, F u j ^ n j
    have hG : (∏ j : CellType, F u j ^ n j) = R * F u k ^ (n k - 1) * F u k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
      have hpow : F u k ^ n k = F u k ^ (n k - 1) * F u k := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      rw [hpow, mul_assoc]
    have hG0 : (∏ j : CellType, F u j ^ ((n - Pi.single k 1 : State) j)) =
        R * F u k ^ (n k - 1) :=
      prod_sub_single
    have hG1 : (∏ j : CellType, F u j ^ ((n + Pi.single k 1 : State) j)) =
        R * F u k ^ (n k - 1) * F u k ^ 2 := by
      rw [prod_add_single, hG]; ring
    have hG2 : (∏ j : CellType, F u j ^ ((n + Pi.single (mutantType k) 1 : State) j)) =
        R * F u k ^ (n k - 1) * F u k * F u (mutantType k) := by
      rw [prod_add_single, hG]
    have hG3 :
        (∏ j : CellType, F u j ^ ((n - Pi.single k 1 + Pi.single (migrantType k) 1 : State) j)) =
        R * F u k ^ (n k - 1) * F u (migrantType k) :=
      prod_migrate
    rw [hG0, hG1, hG2, hG3, hG]
    unfold backwardField
    ring

/-- Expectation of a function under `EventJumpHold.jumpPMF` equals the rate-weighted sum
divided by `holdRate` (or `φ n` when `totalRate = 0`). -/
private lemma integral_jumpPMF_eq {P : Params} (hP : P.IsValid) (n : State) (φ : State → ℝ) :
    EventJumpHold.holdRate (eventRate P) n *
        (∫ y, φ y ∂(EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure
          - φ n) =
      ∑ e : CellType × Fin 4, eventRate P e n * (φ (successor e n) - φ n) := by
  by_cases htot : EventJumpHold.totalRate (eventRate P) n = 0
  · rw [EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ htot,
      EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ htot,
      PMF.toMeasure_pure, integral_dirac, sub_self, mul_zero]
    have hall : ∀ e ∈ (Finset.univ : Finset (CellType × Fin 4)), eventRate P e n = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => eventRate_nonneg hP e n).mp htot
    symm
    exact Finset.sum_eq_zero fun e he => by rw [hall e he, zero_mul]
  · have hq : EventJumpHold.holdRate (eventRate P) n = EventJumpHold.totalRate (eventRate P) n :=
      EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ htot
    have hq_pos : 0 < EventJumpHold.totalRate (eventRate P) n := by
      have hnn : 0 ≤ EventJumpHold.totalRate (eventRate P) n :=
        Finset.sum_nonneg fun e _ => eventRate_nonneg hP e n
      exact lt_of_le_of_ne hnn (Ne.symm htot)
    have hmap : ∫ y, φ y
        ∂(EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure =
        ∑ e : CellType × Fin 4, (eventRate P e n / EventJumpHold.totalRate (eventRate P) n) *
          φ (successor e n) := by
      have hsupp :
          (EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure =
          ((EventJumpHold.eventPMF (eventRate P) (eventRate_nonneg hP) n htot).toMeasure).map
            (fun e => successor e n) := by
        unfold EventJumpHold.jumpPMF
        rw [dite_eq_right htot, PMF.toMeasure_map _ _ (measurable_of_countable _)]
      rw [hsupp, integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        EventJumpHold.eventPMF, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (div_nonneg (eventRate_nonneg hP e n) hq_pos.le), smul_eq_mul]
    rw [hq, hmap, mul_sub, Finset.mul_sum]
    have hsum_rate : EventJumpHold.totalRate (eventRate P) n * φ n =
        ∑ e : CellType × Fin 4, eventRate P e n * φ n := by
      rw [← Finset.sum_mul]; rfl
    rw [hsum_rate, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ htot, mul_sub]

/-- Integral renewal identity for `prodGF F`: the backward ODE solution satisfies the
one-step renewal equation against `Exp(1)` and `EventJumpHold.jumpPMF`. -/
private lemma prodGF_renewal {P : Params} (hP : P.IsValid) {x : CellType → ℝ}
    {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution P x F) (n : State) {t : ℝ} (ht : 0 ≤ t) :
    let q := EventJumpHold.holdRate (eventRate P) n
    let p := EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP) n
    prodGF F n 0 * Real.exp (-(q * t)) +
      q * ∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) *
        (∫ y, prodGF F y (t - s) ∂p.toMeasure) = prodGF F n t := by
  intro q p
  have hq : 0 < q := EventJumpHold.holdRate_pos (eventRate P) (eventRate_nonneg hP) n
  let h : ℝ → ℝ := fun u => Real.exp (-(q * (t - u))) * prodGF F n u
  let h' : ℝ → ℝ := fun u =>
    q * Real.exp (-(q * (t - u))) * ∫ y, prodGF F y u ∂p.toMeasure
  have hexp_cont : Continuous fun u : ℝ => Real.exp (-(q * (t - u))) := by fun_prop
  have hcont : ContinuousOn h (Icc 0 t) :=
    (hexp_cont.mul (continuous_prodGF hF n)).continuousOn
  have hderiv : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt h (h' u) (Ici u) u := by
    intro u hu
    have hexp : HasDerivWithinAt (fun r => Real.exp (-(q * (t - r))))
        (q * Real.exp (-(q * (t - u)))) (Ici u) u := by
      have h1 : HasDerivAt (fun r => -(q * (t - r))) q u := by
        have := (((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul q).neg
        convert this using 1
        · funext r; simp
        · ring
      have h2 := h1.exp.hasDerivWithinAt (s := Ici u)
      simpa [mul_comm] using h2
    have hG := hasDerivWithinAt_prodGF hF n hu.1
    have hmul := hexp.mul hG
    convert hmul using 1
    have hj := integral_jumpPMF_eq hP n (fun y => prodGF F y u)
    have hj' : ∑ e : CellType × Fin 4,
        eventRate P e n * (prodGF F (successor e n) u - prodGF F n u) =
        q * (∫ y, prodGF F y u ∂p.toMeasure - prodGF F n u) := hj.symm
    rw [hj']
    simp only [h']
    ring
  have hcont' : Continuous h' := by
    have hcont_int : Continuous fun u : ℝ => ∫ y, prodGF F y u ∂p.toMeasure := by
      by_cases htot : EventJumpHold.totalRate (eventRate P) n = 0
      · have hp : p.toMeasure = Measure.dirac n := by
          unfold p
          rw [EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ htot, PMF.toMeasure_pure]
        simp_rw [hp, integral_dirac]
        exact continuous_prodGF hF n
      · have htot_pos : 0 < EventJumpHold.totalRate (eventRate P) n :=
          lt_of_le_of_ne (Finset.sum_nonneg fun e _ => eventRate_nonneg hP e n) (Ne.symm htot)
        have hsupp : p.toMeasure =
            ((EventJumpHold.eventPMF (eventRate P) (eventRate_nonneg hP) n htot).toMeasure).map
              (fun e => successor e n) := by
          unfold p EventJumpHold.jumpPMF
          rw [dite_eq_right htot, PMF.toMeasure_map _ _ (measurable_of_countable _)]
        have heq : (fun u => ∫ y, prodGF F y u ∂p.toMeasure) =
            fun u => ∑ e : CellType × Fin 4,
              (eventRate P e n / EventJumpHold.totalRate (eventRate P) n) *
                prodGF F (successor e n) u := by
          funext u
          rw [hsupp, integral_map (measurable_of_countable _).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable,
            integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
            EventJumpHold.eventPMF, PMF.ofFintype_apply,
            ENNReal.toReal_ofReal (div_nonneg (eventRate_nonneg hP e n) htot_pos.le), smul_eq_mul]
        rw [heq]
        have hc : ∀ e : CellType × Fin 4, Continuous fun u : ℝ =>
            (eventRate P e n / EventJumpHold.totalRate (eventRate P) n) *
              prodGF F (successor e n) u := fun e =>
          continuous_const.mul (continuous_prodGF hF (successor e n))
        fun_prop
    exact (continuous_const.mul hexp_cont).mul hcont_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
    (fun u hu => (hderiv u ⟨hu.1.le, hu.2⟩).mono Ioi_subset_Ici_self)
    (hcont'.intervalIntegrable 0 t)
  have hsub : ∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * (∫ y, prodGF F y (t - s) ∂p.toMeasure) =
      ∫ u in (0 : ℝ)..t, Real.exp (-(q * (t - u))) * (∫ y, prodGF F y u ∂p.toMeasure) := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
      (fun u => Real.exp (-(q * (t - u))) * (∫ y, prodGF F y u ∂p.toMeasure)) t
    simpa [sub_zero, sub_self, sub_sub_cancel] using this
  rw [hsub]
  have hmul_int :
      q * ∫ u in (0 : ℝ)..t, Real.exp (-(q * (t - u))) * (∫ y, prodGF F y u ∂p.toMeasure) =
      ∫ u in (0 : ℝ)..t, h' u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext u; simp [h', mul_assoc]
  rw [hmul_int, hftc]
  simp only [h, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero]
  ring

/-- Stopped generating function after `N` jumps, defined by first-step recursion mirroring
`JumpHold.stateAt`. -/
private noncomputable def stoppedGF (G : State → ℝ → ℝ) (q : State → ℝ) :
    ℕ → State → ℝ → (ℕ → (State → State) × ℝ) → ℝ
  | 0, n₀, t, _ => G n₀ t
  | N + 1, n₀, t, ω =>
    if t < (ω 0).2 / q n₀ then G n₀ 0
    else stoppedGF G q N ((ω 0).1 n₀) (t - (ω 0).2 / q n₀) (ctmcShift 1 ω)

private lemma stoppedGF_mem_Icc {G : State → ℝ → ℝ} (hG : ∀ n t, 0 ≤ G n t ∧ G n t ≤ 1)
    (q : State → ℝ) (N : ℕ) :
    ∀ n₀ t ω, 0 ≤ stoppedGF G q N n₀ t ω ∧ stoppedGF G q N n₀ t ω ≤ 1 := by
  induction N with
  | zero => exact fun n₀ t _ => hG n₀ t
  | succ N ih =>
    intro n₀ t ω
    simp only [stoppedGF]
    split_ifs
    · exact hG n₀ 0
    · exact ih _ _ _

private lemma measurable_stoppedGF {G : State → ℝ → ℝ} (hGm : ∀ n, Measurable (G n))
    (q : State → ℝ) (N : ℕ) :
    ∀ n₀ : State, Measurable fun p : ℝ × (ℕ → (State → State) × ℝ) =>
      stoppedGF G q N n₀ p.1 p.2 := by
  induction N with
  | zero => exact fun n₀ => (hGm n₀).comp measurable_fst
  | succ N ih =>
    intro n₀
    have hg : Measurable fun z : State × (ℝ × (ℕ → (State → State) × ℝ)) =>
        stoppedGF G q N z.1 z.2.1 z.2.2 :=
      measurable_from_prod_countable_right fun m => ih m
    have hE : Measurable fun p : ℝ × (ℕ → (State → State) × ℝ) => (p.2 0).2 / q n₀ :=
      (((measurable_pi_apply 0).comp measurable_snd).snd).div_const (q n₀)
    have hsh : Measurable (ctmcShift (ι := State) 1) :=
      Measurable.of_eval fun j => measurable_pi_apply (1 + j)
    have hev : Measurable fun p : ℝ × (ℕ → (State → State) × ℝ) => (p.2 0).1 n₀ :=
      (measurable_pi_apply n₀).comp (((measurable_pi_apply 0).comp measurable_snd).fst)
    change Measurable fun p : ℝ × (ℕ → (State → State) × ℝ) =>
      if p.1 < (p.2 0).2 / q n₀ then G n₀ 0
      else stoppedGF G q N ((p.2 0).1 n₀) (p.1 - (p.2 0).2 / q n₀) (ctmcShift 1 p.2)
    refine Measurable.ite (measurableSet_lt measurable_fst hE) measurable_const ?_
    exact hg.comp (hev.prodMk ((measurable_fst.sub hE).prodMk (hsh.comp measurable_snd)))

private lemma stoppedGF_eq_of_lt_jumpTime (G : State → ℝ → ℝ) (q : State → ℝ) (N : ℕ) :
    ∀ (n₀ : State) {t : ℝ} (ω : ℕ → (State → State) × ℝ),
      0 ≤ t → t < JumpHold.jumpTime q n₀ ω N →
      stoppedGF G q N n₀ t ω = G (JumpHold.stateAt q N n₀ t ω) 0 := by
  induction N with
  | zero =>
    intro n₀ t ω ht hlt
    simp [JumpHold.jumpTime] at hlt
    linarith
  | succ N ih =>
    intro n₀ t ω ht hlt
    simp only [stoppedGF, JumpHold.stateAt]
    split_ifs with h
    · rfl
    · rw [JumpHold.jumpTime_succ_eq] at hlt
      exact ih _ _ (by linarith [not_lt.mp h]) (by linarith)

/-- Expectation of `stoppedGF` is constant in `N` and equals `prodGF F n₀ t`. -/
private lemma integral_stoppedGF_eq {P : Params} (hP : P.IsValid) {x : CellType → ℝ}
    (hx : x ∈ Icc 0 1) {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution P x F) (N : ℕ) :
    ∀ (n₀ : State) {t : ℝ}, 0 ≤ t →
      ∫ ω, stoppedGF (prodGF F) (EventJumpHold.holdRate (eventRate P)) N n₀ t ω ∂stepLaw P hP =
        prodGF F n₀ t := by
  set q := EventJumpHold.holdRate (eventRate P)
  set p := EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP)
  have hG_Icc : ∀ n t, 0 ≤ prodGF F n t ∧ prodGF F n t ≤ 1 := fun n t =>
    prodGF_mem_Icc hP hx hF n t
  have hGm : ∀ n, Measurable (prodGF F n) := fun n => (continuous_prodGF hF n).measurable
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  induction N with
  | zero =>
    intro n₀ t _
    simp [stoppedGF]
  | succ N ih =>
    intro n₀ t ht
    have hqn₀ : 0 < q n₀ := EventJumpHold.holdRate_pos (eventRate P) (eventRate_nonneg hP) n₀
    let H : ((State → State) × ℝ) × (ℕ → (State → State) × ℝ) → ℝ := fun z =>
      if t < z.1.2 / q n₀ then prodGF F n₀ 0
      else stoppedGF (prodGF F) q N (z.1.1 n₀) (t - z.1.2 / q n₀) z.2
    have hHm : Measurable H := by
      have hg : Measurable fun z : State × (ℝ × (ℕ → (State → State) × ℝ)) =>
          stoppedGF (prodGF F) q N z.1 z.2.1 z.2.2 :=
        measurable_from_prod_countable_right fun m => measurable_stoppedGF hGm q N m
      have hE : Measurable fun z : ((State → State) × ℝ) × (ℕ → (State → State) × ℝ) =>
          z.1.2 / q n₀ := measurable_fst.snd.div_const _
      refine Measurable.ite (measurableSet_lt measurable_const hE) measurable_const ?_
      exact hg.comp (((measurable_pi_apply n₀).comp measurable_fst.fst).prodMk
        ((measurable_const.sub hE).prodMk measurable_snd))
    have hH_bdd : ∀ z, ‖H z‖ ≤ 1 := fun z => by
      simp only [H, Real.norm_eq_abs]
      split_ifs
      · have h0 := hG_Icc n₀ 0
        rw [abs_of_nonneg h0.1]; exact h0.2
      · have h0 := stoppedGF_mem_Icc hG_Icc q N (z.1.1 n₀) (t - z.1.2 / q n₀) z.2
        rw [abs_of_nonneg h0.1]; exact h0.2
    have hH_int : Integrable H ((JumpHold.stepMeasure p).prod (JumpHold.inputMeasure p)) :=
      Integrable.of_bound hHm.aestronglyMeasurable 1 (Eventually.of_forall hH_bdd)
    have hmap : Measurable fun ω : ℕ → (State → State) × ℝ => (ω 0, ctmcShift 1 ω) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
    have hstep1 :
        ∫ ω, stoppedGF (prodGF F) q (N + 1) n₀ t ω ∂stepLaw P hP =
        ∫ z, H z ∂(JumpHold.stepMeasure p).prod (JumpHold.inputMeasure p) := by
      unfold stepLaw
      rw [← JumpHold.inputMeasure_map_first p,
        integral_map hmap.aemeasurable hHm.aestronglyMeasurable]
      rfl
    rw [hstep1, integral_prod _ hH_int]
    let K : (State → State) × ℝ → ℝ := fun a =>
      if t < a.2 / q n₀ then prodGF F n₀ 0
      else prodGF F (a.1 n₀) (t - a.2 / q n₀)
    have hinner : ∀ a, ∫ ω', H (a, ω') ∂JumpHold.inputMeasure p = K a := fun a => by
      simp only [H, K]
      split_ifs with h
      · simp
      · exact ih (a.1 n₀) (by linarith [not_lt.mp h])
    simp_rw [hinner]
    have hKm : Measurable K := by
      have hg : Measurable fun z : State × ℝ => prodGF F z.1 z.2 :=
        measurable_from_prod_countable_right hGm
      have hE : Measurable fun a : (State → State) × ℝ => a.2 / q n₀ :=
        measurable_snd.div_const _
      refine Measurable.ite (measurableSet_lt measurable_const hE) measurable_const ?_
      exact hg.comp (((measurable_pi_apply n₀).comp measurable_fst).prodMk
        (measurable_const.sub hE))
    have hK_bdd : ∀ a, ‖K a‖ ≤ 1 := fun a => by
      simp only [K, Real.norm_eq_abs]
      split_ifs
      · have h0 := hG_Icc n₀ 0; rw [abs_of_nonneg h0.1]; exact h0.2
      · have h0 := hG_Icc (a.1 n₀) (t - a.2 / q n₀); rw [abs_of_nonneg h0.1]; exact h0.2
    have hK_int : Integrable K (JumpHold.stepMeasure p) :=
      Integrable.of_bound hKm.aestronglyMeasurable 1 (Eventually.of_forall hK_bdd)
    rw [JumpHold.stepMeasure, integral_prod_symm _ hK_int]
    let g : ℝ → ℝ := fun e =>
      if t < e / q n₀ then prodGF F n₀ 0
      else ∫ y, prodGF F y (t - e / q n₀) ∂(p n₀).toMeasure
    have hinner2 : ∀ e, ∫ f, K (f, e) ∂Measure.infinitePi (fun y => (p y).toMeasure) = g e := by
      intro e
      simp only [K, g]
      split_ifs with h
      · simp
      · rw [← Measure.infinitePi_map_eval (fun y => (p y).toMeasure) n₀,
          integral_map (measurable_pi_apply n₀).aemeasurable
            (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [hinner2]
    have hg_int : Integrable g (expMeasure 1) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun e => ?_)
      · have hm_int : Measurable fun e : ℝ =>
            ∫ f, K (f, e) ∂Measure.infinitePi (fun y => (p y).toMeasure) :=
          hKm.stronglyMeasurable.integral_prod_left.measurable
        simpa only [hinner2] using hm_int.aestronglyMeasurable
      · simp only [g, Real.norm_eq_abs]
        split_ifs
        · have h0 := hG_Icc n₀ 0; rw [abs_of_nonneg h0.1]; exact h0.2
        · have hnn : 0 ≤ ∫ y, prodGF F y (t - e / q n₀) ∂(p n₀).toMeasure :=
            integral_nonneg fun y => (hG_Icc y _).1
          rw [abs_of_nonneg hnn]
          calc
            ∫ y, prodGF F y (t - e / q n₀) ∂(p n₀).toMeasure
                ≤ ∫ _, (1 : ℝ) ∂(p n₀).toMeasure :=
              integral_mono (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
                (Eventually.of_forall fun y => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hG_Icc y _).1]; exact (hG_Icc y _).2))
                (integrable_const 1) (fun y => (hG_Icc y _).2)
            _ = 1 := by simp
    rw [integral_expMeasure_renewal hqn₀ ht hg_int
      (f := fun u => ∫ y, prodGF F y u ∂(p n₀).toMeasure) (fun _ _ => rfl)]
    exact prodGF_renewal hP hF n₀ ht

/-- Non-explosion of the drug-sanctuary population process: jump times diverge almost surely. -/
private lemma ae_tendsto_jumpTime_atTop_population (P : Params) (hP : P.IsValid) (n₀ : State) :
    ∀ᵐ ω ∂stepLaw P hP,
      Tendsto (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate P)) n₀ ω) atTop atTop := by
  set q := EventJumpHold.holdRate (eventRate P)
  set p := EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP)
  let V : State → NNReal := fun n => ((∑ k : CellType, n k : ℕ) : NNReal) + 1
  let C : ℝ := ∑ e : CellType × Fin 4,
    (if e.2 = 0 then deathRate P e.1
    else if e.2 = 1 then birthRate P e.1 * (1 - mutationProb P e.1)
    else if e.2 = 2 then birthRate P e.1 * mutationProb P e.1
    else P.v)
  have hper_nn : ∀ e : CellType × Fin 4,
      0 ≤ (if e.2 = 0 then deathRate P e.1
        else if e.2 = 1 then birthRate P e.1 * (1 - mutationProb P e.1)
        else if e.2 = 2 then birthRate P e.1 * mutationProb P e.1
        else P.v) := fun e => by
    have hb := birthRate_nonneg hP e.1
    split_ifs
    · exact hP.α_nonneg _
    · refine mul_nonneg hb ?_
      unfold mutationProb; split_ifs
      · linarith [hP.u_le_one]
      · linarith
    · refine mul_nonneg hb ?_
      unfold mutationProb; split_ifs
      · exact hP.u_nonneg
      · exact le_rfl
    · exact hP.v_nonneg
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun e _ => hper_nn e
  have hrate_le : ∀ n : State, EventJumpHold.totalRate (eventRate P) n ≤ C * (V n : ℝ) := by
    intro n
    have hV_ge : ∀ k : CellType, (n k : ℝ) ≤ (V n : ℝ) := fun k => by
      have hk : n k ≤ ∑ j : CellType, n j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hk' : (n k : ℝ) ≤ ((∑ j : CellType, n j : ℕ) : ℝ) := by exact_mod_cast hk
      change (n k : ℝ) ≤ ((∑ j : CellType, n j : ℕ) : ℝ) + 1
      linarith
    calc
      EventJumpHold.totalRate (eventRate P) n
          = ∑ e : CellType × Fin 4, eventRate P e n := rfl
      _ ≤ ∑ e : CellType × Fin 4, (V n : ℝ) *
            (if e.2 = 0 then deathRate P e.1
            else if e.2 = 1 then birthRate P e.1 * (1 - mutationProb P e.1)
            else if e.2 = 2 then birthRate P e.1 * mutationProb P e.1
            else P.v) :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_right (hV_ge e.1) (hper_nn e)
      _ = C * (V n : ℝ) := by rw [← Finset.mul_sum, mul_comm]
  have hV_succ : ∀ (e : CellType × Fin 4) (n : State),
      (V (successor e n) : ℝ) ≤ (V n : ℝ) + 1 := by
    intro e n
    change ((∑ k : CellType, successor e n k : ℕ) : ℝ) + 1 ≤
      ((∑ k : CellType, n k : ℕ) : ℝ) + 1 + 1
    have hsum_add : ∀ (m : State) (c : CellType),
        ∑ k : CellType, ((m + Pi.single c 1 : State) k) = (∑ k : CellType, m k) + 1 := by
      intro m c
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [Pi.single_eq_of_ne hkc]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have hsum_sub : ∀ (m : State) (c : CellType),
        ∑ k : CellType, ((m - Pi.single c 1 : State) k) ≤ ∑ k : CellType, m k := fun m c =>
      Finset.sum_le_sum fun k _ => Nat.sub_le (m k) _
    have hnat : ∑ k : CellType, successor e n k ≤ (∑ k : CellType, n k) + 1 := by
      unfold successor
      split_ifs
      · exact (hsum_sub n e.1).trans (Nat.le_succ _)
      · exact le_of_eq (hsum_add n e.1)
      · exact le_of_eq (hsum_add n (mutantType e.1))
      · rw [hsum_add]
        exact Nat.add_le_add_right (hsum_sub n e.1) 1
    have hnat' : ((∑ k : CellType, successor e n k : ℕ) : ℝ) ≤
        ((∑ k : CellType, n k : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hdrift : ∀ n : State,
      ENNReal.ofReal (q n) * ∫⁻ y, (V y : ENNReal) ∂(p n).toMeasure ≤
        ENNReal.ofReal (q n + C) * (V n : ENNReal) := by
    intro n
    have hqn : 0 < q n := EventJumpHold.holdRate_pos (eventRate P) (eventRate_nonneg hP) n
    by_cases htot : EventJumpHold.totalRate (eventRate P) n = 0
    · have hq1 : q n = 1 := EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ htot
      have hp1 : p n = PMF.pure n :=
        EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ htot
      rw [hq1, hp1, PMF.toMeasure_pure, lintegral_dirac, ENNReal.ofReal_one, one_mul]
      exact le_mul_of_one_le_left zero_le (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    · have hq_eq : q n = EventJumpHold.totalRate (eventRate P) n :=
        EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ htot
      have htot_pos : 0 < EventJumpHold.totalRate (eventRate P) n := hq_eq ▸ hqn
      have hp_eq : (p n).toMeasure =
          ((EventJumpHold.eventPMF (eventRate P) (eventRate_nonneg hP) n htot).toMeasure).map
            (fun e => successor e n) := by
        unfold p EventJumpHold.jumpPMF
        rw [dite_eq_right htot, PMF.toMeasure_map _ _ (measurable_of_countable _)]
      rw [hp_eq, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
        lintegral_fintype]
      have hsum :
          ENNReal.ofReal (q n) * ∑ e : CellType × Fin 4,
            (V (successor e n) : ENNReal) *
              (EventJumpHold.eventPMF (eventRate P) (eventRate_nonneg hP) n htot).toMeasure {e} =
          ENNReal.ofReal (∑ e : CellType × Fin 4, eventRate P e n * (V (successor e n) : ℝ)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (fun e _ => mul_nonneg (eventRate_nonneg hP e n) (NNReal.coe_nonneg _))]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          EventJumpHold.eventPMF, PMF.ofFintype_apply, ← ENNReal.ofReal_coe_nnreal,
          mul_left_comm, ← ENNReal.ofReal_mul hqn.le, hq_eq,
          mul_div_cancel₀ _ htot, mul_comm, ← ENNReal.ofReal_mul (eventRate_nonneg hP e n)]
      rw [hsum, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_le :
          ∑ e : CellType × Fin 4, eventRate P e n * (V (successor e n) : ℝ) ≤
          ∑ e : CellType × Fin 4, eventRate P e n * ((V n : ℝ) + 1) :=
        Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (hV_succ e n) (eventRate_nonneg hP e n)
      have htot_eq :
          ∑ e : CellType × Fin 4, eventRate P e n * ((V n : ℝ) + 1) =
          q n * (V n : ℝ) + EventJumpHold.totalRate (eventRate P) n := by
        rw [← Finset.sum_mul]
        change EventJumpHold.totalRate (eventRate P) n * ((V n : ℝ) + 1) = _
        rw [hq_eq]; ring
      have hr := hrate_le n
      linarith
  have hbdd : ∀ m : NNReal, ∃ K : ℝ, ∀ n : State, V n < m → q n ≤ K := fun m => by
    refine ⟨max 1 (C * (m : ℝ)), fun n hn => ?_⟩
    by_cases htot : EventJumpHold.totalRate (eventRate P) n = 0
    · have hq1 : q n = 1 := EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ htot
      rw [hq1]
      exact le_max_left _ _
    · have hq_eq : q n = EventJumpHold.totalRate (eventRate P) n :=
        EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ htot
      rw [hq_eq]
      refine le_trans (hrate_le n) (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left (le_of_lt (by exact_mod_cast hn)) hC_nn
  exact JumpHold.ae_tendsto_jumpTime_atTop (EventJumpHold.holdRate_pos _ (eventRate_nonneg hP))
    hC_nn hdrift hbdd n₀

/-- Master identity: for any backward ODE solution `F` from `x ∈ [0, 1]⁴`, the population
generating function at time `t ≥ 0` equals `∏_k F_k(t) ^ n₀_k`. -/
private lemma populationGF_eq_prodGF {P : Params} (hP : P.IsValid) {x : CellType → ℝ}
    (hx : x ∈ Icc 0 1) {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution P x F)
    (n₀ : State) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n₀ t = prodGF F n₀ t := by
  set q := EventJumpHold.holdRate (eventRate P)
  have hG_Icc : ∀ n s, 0 ≤ prodGF F n s ∧ prodGF F n s ≤ 1 := fun n s =>
    prodGF_mem_Icc hP hx hF n s
  have hGm : ∀ n, Measurable (prodGF F n) := fun n => (continuous_prodGF hF n).measurable
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  have hconst : ∀ N : ℕ,
      ∫ ω, stoppedGF (prodGF F) q N n₀ t ω ∂stepLaw P hP = prodGF F n₀ t := fun N =>
    integral_stoppedGF_eq hP hx hF N n₀ ht
  have htend_const : Tendsto (fun N : ℕ => ∫ ω, stoppedGF (prodGF F) q N n₀ t ω ∂stepLaw P hP)
      atTop (𝓝 (prodGF F n₀ t)) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  have hae_lim : ∀ᵐ ω ∂stepLaw P hP,
      Tendsto (fun N : ℕ => stoppedGF (prodGF F) q N n₀ t ω) atTop
        (𝓝 (∏ k : CellType, x k ^ population P n₀ ω t k)) := by
    filter_upwards [ae_tendsto_jumpTime_atTop_population P hP n₀] with ω hω
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_atTop.mp hω) (t + 1))
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
    have hlt : t < JumpHold.jumpTime q n₀ ω N := lt_of_lt_of_le (by linarith) (hN₀ N hN)
    rw [stoppedGF_eq_of_lt_jumpTime (prodGF F) q N n₀ ω ht hlt,
      JumpHold.stateAt_eq_path ht hlt, prodGF_zero, hF.1]
    rfl
  have htend_int : Tendsto (fun N : ℕ => ∫ ω, stoppedGF (prodGF F) q N n₀ t ω ∂stepLaw P hP)
      atTop (𝓝 (populationGF P hP x n₀ t)) := by
    unfold populationGF
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => ((measurable_stoppedGF hGm q N n₀).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N => Eventually.of_forall fun ω => by
        have h0 := stoppedGF_mem_Icc hG_Icc q N n₀ t ω
        rw [Real.norm_eq_abs, abs_of_nonneg h0.1]; exact h0.2)
      hae_lim
  exact tendsto_nhds_unique htend_int htend_const

end Helpers

/-- **Backward equations of the drug-sanctuary branching process.** For parameters in the
ranges of `Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`,
`m > 0`, `0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`, the generating
functions `t ↦ (F_k(X; t))_k` of the lineages of one cell solve the backward equations from `x`
on `[0, ∞)`: they equal `x` at `t = 0`, are continuous on `[0, ∞)` and have right derivative
`backwardField P (F t)` at every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4) and the initial
condition `F_{ij}(X; 0) = x_{ij}`; S1 Text, section "Analysis", Eqs. (2)-(4). -/
public theorem isBackwardSolution_generatingFunction (P : Params) (hP : P.IsValid)
    (x : CellType → ℝ) (hx : x ∈ Icc 0 1) :
    IsBackwardSolution P x (fun t k => generatingFunction P hP x k t) := by
  obtain ⟨F, hF, -⟩ := exists_isBackwardSolution hP hx
  have heq : EqOn (fun t k => generatingFunction P hP x k t) F (Ici 0) := by
    intro t ht
    funext k
    change populationGF P hP x (Pi.single k 1) t = F t k
    rw [populationGF_eq_prodGF hP hx hF (Pi.single k 1) ht, prodGF_eq_of_nonneg F _ ht]
    simp [Pi.single_apply, pow_ite]
  refine ⟨(heq (le_refl 0)).trans hF.1, hF.2.1.congr heq, fun t ht => ?_⟩
  have hsub : EqOn (fun s k => generatingFunction P hP x k s) F (Ici t) :=
    heq.mono fun s hs => ht.trans hs
  rw [heq ht]
  exact (hF.2.2 t ht).congr hsub (hsub (le_refl t))

/-- **Branching property of the drug-sanctuary model.** For parameters in the ranges of
`Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`, `m > 0`,
`0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`), dummy variables `x ∈ [0, 1]⁴`, initial counts `n₀` and a
time `t ≥ 0`, the generating function of the population started from `n₀` is the product
`∏_k F_k(X; t) ^ n₀_k` of the generating functions of the lineages of one cell.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" and "Generating function approach"; S1 Text,
section "Analysis", Eq. (6). -/
public theorem populationGF_eq_prod (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (hx : x ∈ Icc 0 1) (n₀ : CellType → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n₀ t = ∏ k, generatingFunction P hP x k t ^ n₀ k := by
  have hF := isBackwardSolution_generatingFunction P hP x hx
  rw [populationGF_eq_prodGF hP hx hF n₀ ht, prodGF_eq_of_nonneg _ _ ht]

end WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted
