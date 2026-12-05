/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic

import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Convergent power series are the power series with a geometric coefficient bound

A formal power series `Φ` in `n` variables over `ℂ` has a *Cauchy bound* if there are constants
`C` and `r > 0` with `‖Φₘ‖ rᵐ ≤ C` for every multi-index `m` (writing `rᵐ = r ^ |m|`). This file
shows that the Taylor series of convergent germs at the origin of `ℂⁿ` are exactly the formal
power series with a Cauchy bound.

* If `f` is analytic at `0`, the Cauchy estimates for a power series of `f` bound its Taylor
  coefficients geometrically.
* Conversely, from a series with a Cauchy bound we build a formal multilinear series with positive
  radius of convergence: its `k`-th term is a symmetric multilinear map whose diagonal values are
  the degree-`k` part of the series. Its sum is the required function.

So the image of the Taylor embedding `holomorphicGerms.taylorMap` is the subring of formal power
series with a Cauchy bound.

## Main declarations

* `MathlibExt.SeveralComplexVariables.HasCauchyBound`: the coefficient bound.
* `MathlibExt.SeveralComplexVariables.hasCauchyBound_taylorSeries`: Taylor series of functions
  analytic at `0` have a Cauchy bound.
* `MathlibExt.SeveralComplexVariables.exists_analyticAt_taylorSeries_eq`: every series with a
  Cauchy bound is the Taylor series of a function analytic at `0`.
* `MathlibExt.SeveralComplexVariables.holomorphicGerms.mem_range_taylorMap_iff`: the image of the
  Taylor embedding consists of the series with a Cauchy bound.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Section 2.2.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public noncomputable section

open Filter Topology
open scoped Nat NNReal ENNReal

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

/-- A formal power series in `n` variables over `ℂ` has a *Cauchy bound* if its coefficients
satisfy `‖Φₘ‖ r ^ |m| ≤ C` for some constants `C` and `r > 0`. -/
def HasCauchyBound (Φ : MvPowerSeries (Fin n) ℂ) : Prop :=
  ∃ C r : ℝ, 0 < r ∧ ∀ m : Fin n →₀ ℕ, ‖MvPowerSeries.coeff m Φ‖ * r ^ m.degree ≤ C

/-! ### Cauchy estimates for functions analytic at the origin -/

private theorem norm_single_le_one (i : Fin n) : ‖(Pi.single i (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Pi.single_apply]
  split_ifs <;> simp

private theorem card_filter_exponentOf_le (k : ℕ) (m : Fin n →₀ ℕ) :
    ((Finset.univ.filter fun j : Fin k → Fin n => exponentOf j = m).card : ℝ) ≤ (n : ℝ) ^ k := by
  have h := Finset.card_le_card (Finset.filter_subset (fun j : Fin k → Fin n => exponentOf j = m)
    Finset.univ)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h

private theorem norm_iteratedFDeriv_single_le {f : (Fin n → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} {r : ℝ≥0∞}
    (hr : HasFPowerSeriesOnBall f p 0 r) (k : ℕ) (j : Fin k → Fin n) :
    ‖iteratedFDeriv ℂ k f 0 fun t => Pi.single (j t) 1‖ ≤ k ! * ‖p k‖ := by
  rw [hr.iteratedFDeriv_eq_sum_of_completeSpace]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k), ‖p k fun i => Pi.single (j (σ i)) (1 : ℂ)‖ ≤ ‖p k‖ := by
    intro σ
    refine ((p k).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_single_le_one _
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The Taylor coefficients of a function with power series `p` at `0` are bounded by
`n ^ |m| ‖p_{|m|}‖`. -/
theorem norm_taylorCoeff_le_of_hasFPowerSeriesOnBall {f : (Fin n → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} {r : ℝ≥0∞}
    (hr : HasFPowerSeriesOnBall f p 0 r) (m : Fin n →₀ ℕ) :
    ‖taylorCoeff f m‖ ≤ (n : ℝ) ^ m.degree * ‖p m.degree‖ := by
  set k := m.degree
  have hfact : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
  rw [taylorCoeff, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hfact]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => norm_iteratedFDeriv_single_le hr k j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (n : ℝ) ^ k * (k ! * ‖p k‖) := by
        gcongr
        exact card_filter_exponentOf_le k m
    _ = _ := by ring

/-- **Coefficient bound.** The Taylor series at `0` of a function analytic at `0` has a Cauchy
bound. -/
theorem hasCauchyBound_taylorSeries {f : (Fin n → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasCauchyBound (taylorSeries f) := by
  obtain ⟨p, r, hr⟩ := hf
  obtain ⟨s, hs0, hslt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.radius_pos
  have hs : (0 : ℝ) < s := by exact_mod_cast ENNReal.coe_pos.1 hs0
  obtain ⟨C, -, hp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs hslt
  set N : ℝ := max (n : ℝ) 1
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C, s / N, div_pos hs hN, fun m => ?_⟩
  set k := m.degree
  rw [coeff_taylorSeries]
  calc ‖taylorCoeff f m‖ * (s / N) ^ k ≤ (n : ℝ) ^ k * (C / (s : ℝ) ^ k) * (s / N) ^ k := by
        gcongr
        exact (norm_taylorCoeff_le_of_hasFPowerSeriesOnBall hr m).trans (by gcongr; exact hp k)
    _ = C * ((n : ℝ) / N) ^ k := by
        have hsk : (s : ℝ) ^ k ≠ 0 := pow_ne_zero _ hs.ne'
        rw [div_pow, div_pow]
        field_simp
    _ ≤ C * 1 := by
        have hC : 0 ≤ C := (norm_nonneg _).trans ((hp 0).trans_eq (by simp))
        gcongr
        exact pow_le_one₀ (by positivity) ((div_le_one hN).2 (le_max_left _ _))
    _ = C := mul_one C

/-! ### Series with a Cauchy bound converge -/

/-- Every multi-index of total degree `k` is the multi-index of some tuple of length `k`. -/
theorem exists_exponentOf_eq (m : Fin n →₀ ℕ) :
    ∃ j : Fin m.degree → Fin n, exponentOf j = m := by
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨Fin.elim0, by simp [exponentOf]⟩
  | add a b ha hb =>
    obtain ⟨ja, hja⟩ := ha
    obtain ⟨jb, hjb⟩ := hb
    have happend : ∀ {p q : ℕ} (ja : Fin p → Fin n) (jb : Fin q → Fin n),
        exponentOf (Fin.append ja jb) = exponentOf ja + exponentOf jb := by
      intro p q ja jb
      simp [exponentOf, Fin.sum_univ_add]
    have hcast : ∀ {p q : ℕ} (h : p = q) (j : Fin p → Fin n),
        exponentOf (fun t : Fin q => j (Fin.cast h.symm t)) = exponentOf j := by
      intro p q h j
      subst h
      rfl
    refine ⟨fun t => Fin.append ja jb (Fin.cast (map_add Finsupp.degree a b) t), ?_⟩
    exact (hcast (map_add Finsupp.degree a b).symm (Fin.append ja jb)).trans
      (by rw [happend, hja, hjb])
  | single i k =>
    refine ⟨fun _ => i, ?_⟩
    simp [exponentOf]

/-- The number of tuples of length `|m|` with multi-index `m`. -/
private def fibreCard (k : ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin k → Fin n => exponentOf j = m).card

private theorem fibreCard_exponentOf_pos {k : ℕ} (j : Fin k → Fin n) :
    0 < fibreCard k (exponentOf j) :=
  Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- The coefficient `Φₘ` with `m = exponentOf j`, divided by the number of tuples sharing that
multi-index. -/
private def coeffWeight (Φ : MvPowerSeries (Fin n) ℂ) (k : ℕ) (j : Fin k → Fin n) : ℂ :=
  MvPowerSeries.coeff (exponentOf j) Φ / (fibreCard k (exponentOf j) : ℂ)

/-- The product of the coordinates `j t` of the `k` arguments, `v ↦ ∏ t, v t (j t)`. -/
private def elemMultilinear (k : ℕ) (j : Fin k → Fin n) : (Fin n → ℂ) [×k]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ)).compContinuousLinearMap
    fun t => ContinuousLinearMap.proj (j t)

/-- The `k`-th term spreads each coefficient `Φₘ`, `|m| = k`, evenly over the tuples with
multi-index `m`. -/
private def formalSeriesOf (Φ : MvPowerSeries (Fin n) ℂ) :
    FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ :=
  fun k => ∑ j : Fin k → Fin n, coeffWeight Φ k j • elemMultilinear k j

private theorem formalSeriesOf_apply (Φ : MvPowerSeries (Fin n) ℂ) (k : ℕ)
    (v : Fin k → Fin n → ℂ) :
    formalSeriesOf Φ k v = ∑ j : Fin k → Fin n, coeffWeight Φ k j * ∏ t, v t (j t) := by
  simp only [formalSeriesOf, elemMultilinear, sum_apply,
    smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_one]

private theorem norm_elemMultilinear_le (k : ℕ) (j : Fin k → Fin n) :
    ‖elemMultilinear k j‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiRing, norm_one, one_mul]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun t _ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm z (j t)

private theorem norm_formalSeriesOf_mul_pow_le {Φ : MvPowerSeries (Fin n) ℂ} {C r : ℝ}
    (hr : 0 < r) (hbound : ∀ m : Fin n →₀ ℕ, ‖MvPowerSeries.coeff m Φ‖ * r ^ m.degree ≤ C)
    (k : ℕ) : ‖formalSeriesOf Φ k‖ * r ^ k ≤ (n : ℝ) ^ k * C := by
  have hterm : ∀ j : Fin k → Fin n, ‖coeffWeight Φ k j • elemMultilinear k j‖ * r ^ k ≤ C := by
    intro j
    rw [norm_smul]
    have h1 : ‖coeffWeight Φ k j‖ ≤ ‖MvPowerSeries.coeff (exponentOf j) Φ‖ := by
      rw [coeffWeight, norm_div, Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast fibreCard_exponentOf_pos j)
    calc ‖coeffWeight Φ k j‖ * ‖elemMultilinear k j‖ * r ^ k
        ≤ ‖MvPowerSeries.coeff (exponentOf j) Φ‖ * 1 * r ^ (exponentOf j).degree := by
          rw [degree_exponentOf]
          gcongr
          exact norm_elemMultilinear_le k j
      _ ≤ C := by rw [mul_one]; exact hbound _
  calc ‖formalSeriesOf Φ k‖ * r ^ k
      ≤ (∑ j : Fin k → Fin n, ‖coeffWeight Φ k j • elemMultilinear k j‖) * r ^ k := by
        gcongr
        exact norm_sum_le _ _
    _ = ∑ j : Fin k → Fin n, ‖coeffWeight Φ k j • elemMultilinear k j‖ * r ^ k :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _j : Fin k → Fin n, C := Finset.sum_le_sum fun j _ => hterm j
    _ = (n : ℝ) ^ k * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem formalSeriesOf_radius_pos {Φ : MvPowerSeries (Fin n) ℂ}
    (h : HasCauchyBound Φ) : 0 < (formalSeriesOf Φ).radius := by
  obtain ⟨C, r, hr, hbound⟩ := h
  set N : ℝ := max (n : ℝ) 1
  have hN : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (hbound 0)
  have hs : 0 < r / N := div_pos hr hN
  refine lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 hs)) ?_
  refine (formalSeriesOf Φ).le_radius_of_bound C fun k => ?_
  rw [Real.coe_toNNReal _ hs.le]
  calc ‖formalSeriesOf Φ k‖ * (r / N) ^ k = ‖formalSeriesOf Φ k‖ * r ^ k * (1 / N) ^ k := by
        rw [div_eq_mul_one_div r, mul_pow, mul_assoc]
    _ ≤ (n : ℝ) ^ k * C * (1 / N) ^ k :=
        mul_le_mul_of_nonneg_right (norm_formalSeriesOf_mul_pow_le hr hbound k) (by positivity)
    _ = C * ((n : ℝ) / N) ^ k := by rw [div_eq_mul_one_div (n : ℝ), mul_pow]; ring
    _ ≤ C * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) ((div_le_one hN).2 (le_max_left _ _))
    _ = C := mul_one C

private theorem formalSeriesOf_apply_single (Φ : MvPowerSeries (Fin n) ℂ) (k : ℕ)
    (a : Fin k → Fin n) :
    formalSeriesOf Φ k (fun t => Pi.single (a t) 1) = coeffWeight Φ k a := by
  rw [formalSeriesOf_apply, Finset.sum_eq_single a]
  · simp
  · intro j _ hja
    obtain ⟨t, ht⟩ : ∃ t, j t ≠ a t := by
      by_contra! hcon
      exact hja (funext hcon)
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [Pi.single_apply, ite_eq_right ht]),
      mul_zero]
  · simp

private theorem exponentOf_comp_perm {k : ℕ} (j : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) :
    exponentOf (j ∘ σ) = exponentOf j :=
  Equiv.sum_comp σ fun t => Finsupp.single (j t) 1

private theorem taylorCoeff_formalSeriesOf_sum {Φ : MvPowerSeries (Fin n) ℂ}
    (hradius : 0 < (formalSeriesOf Φ).radius) (m : Fin n →₀ ℕ) :
    taylorCoeff (formalSeriesOf Φ).sum m = MvPowerSeries.coeff m Φ := by
  classical
  have hball := (formalSeriesOf Φ).hasFPowerSeriesOnBall hradius
  set k := m.degree
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k → Fin n => exponentOf j = m),
      iteratedFDeriv ℂ k (formalSeriesOf Φ).sum 0 (fun t => Pi.single (j t) 1) =
        (k ! : ℂ) * (MvPowerSeries.coeff m Φ / (fibreCard k m : ℂ)) := by
    intro j hj
    have hjm : exponentOf j = m := (Finset.mem_filter.1 hj).2
    rw [hball.iteratedFDeriv_eq_sum_of_completeSpace]
    have hσ : ∀ σ : Equiv.Perm (Fin k),
        formalSeriesOf Φ k (fun i => Pi.single (j (σ i)) 1) = coeffWeight Φ k j := by
      intro σ
      have h := formalSeriesOf_apply_single Φ k (j ∘ σ)
      rw [coeffWeight, exponentOf_comp_perm] at h
      exact h
    rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, coeffWeight, hjm]
  obtain ⟨j₀, hj₀⟩ := exists_exponentOf_eq m
  have hcard : (fibreCard k m : ℂ) ≠ 0 := by
    have := fibreCard_exponentOf_pos j₀
    rw [hj₀] at this
    exact_mod_cast this.ne'
  have hfact : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [taylorCoeff, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  change (k ! : ℂ)⁻¹ * ((fibreCard k m : ℂ) * ((k ! : ℂ) * (MvPowerSeries.coeff m Φ /
    (fibreCard k m : ℂ)))) = _
  field_simp

/-- Every formal power series with a Cauchy bound is the Taylor series at `0` of a function
analytic at `0`. -/
theorem exists_analyticAt_taylorSeries_eq {Φ : MvPowerSeries (Fin n) ℂ} (h : HasCauchyBound Φ) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ taylorSeries f = Φ := by
  have hradius := formalSeriesOf_radius_pos h
  exact ⟨(formalSeriesOf Φ).sum, ((formalSeriesOf Φ).hasFPowerSeriesOnBall hradius).analyticAt,
    MvPowerSeries.ext fun m => by rw [coeff_taylorSeries, taylorCoeff_formalSeriesOf_sum hradius]⟩

namespace holomorphicGerms

theorem hasCauchyBound_taylorMap (g : holomorphicGerms n) : HasCauchyBound (taylorMap g) :=
  hasCauchyBound_taylorSeries (analyticAt_analyticRep g)

/-- A formal power series is the Taylor series of a convergent germ if and only if it has a
Cauchy bound. -/
theorem mem_range_taylorMap_iff {Φ : MvPowerSeries (Fin n) ℂ} :
    Φ ∈ (taylorMap (n := n)).range ↔ HasCauchyBound Φ := by
  refine ⟨fun ⟨g, hg⟩ => hg ▸ hasCauchyBound_taylorMap g, fun h => ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_analyticAt_taylorSeries_eq h
  exact ⟨ofAnalyticAt f hf, taylorMap_ofAnalyticAt f hf⟩

end holomorphicGerms

/-- Series with a Cauchy bound are closed under multiplication. -/
theorem HasCauchyBound.mul {Φ Ψ : MvPowerSeries (Fin n) ℂ} (hΦ : HasCauchyBound Φ)
    (hΨ : HasCauchyBound Ψ) : HasCauchyBound (Φ * Ψ) := by
  rw [← holomorphicGerms.mem_range_taylorMap_iff] at hΦ hΨ ⊢
  exact mul_mem hΦ hΨ

/-- Series with a Cauchy bound are closed under addition. -/
theorem HasCauchyBound.add {Φ Ψ : MvPowerSeries (Fin n) ℂ} (hΦ : HasCauchyBound Φ)
    (hΨ : HasCauchyBound Ψ) : HasCauchyBound (Φ + Ψ) := by
  rw [← holomorphicGerms.mem_range_taylorMap_iff] at hΦ hΨ ⊢
  exact add_mem hΦ hΨ

end MathlibExt.SeveralComplexVariables
