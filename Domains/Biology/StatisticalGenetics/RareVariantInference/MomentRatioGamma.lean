/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.BurdenSKAT
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Probability.LogOneAddMoments

import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.Tactic

@[expose] public section

namespace WantedExt.Biology.MomentRatioGammaWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder

/-- The cumulant of order `k`: the `k`-th derivative at zero of the cumulant-generating
function. -/
noncomputable def cumulant {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (ν : Measure Ω) (k : ℕ) : ℝ :=
  iteratedDeriv k (cgf X ν) 0

/-- Kurtosis, including the Gaussian baseline of three: the fourth central moment divided by
the square of the variance. -/
noncomputable def kurtosis {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (ν : Measure Ω) : ℝ :=
  centralMoment X 4 ν / (variance X ν) ^ 2

end WantedExt.Biology.MomentRatioGammaWanted
end

namespace WantedExt.Biology.MomentRatioGammaWanted
open MeasureTheory ProbabilityTheory Matrix WithLp Filter Topology Real Set Finset
open scoped RealInnerProductSpace MatrixOrder


-- Complete the square before integrating. The shift contributes a separate exponential.
private lemma scalar_mgf (d t : ℝ) (ht : 0 < 1 - 2 * t) :
    (∫ x : ℝ, exp (t * (x + d) ^ 2) ∂gaussianReal 0 1) =
      (√(1 - 2 * t))⁻¹ * exp (t * d ^ 2 / (1 - 2 * t)) := by
  let c := 1 - 2 * t
  let a := 2 * t * d / c
  have hc : 0 < c := ht
  have complete (x : ℝ) :
      -x ^ 2 / 2 + t * (x + d) ^ 2 = -(c / 2) * (x - a) ^ 2 + t * d ^ 2 / c := by
    dsimp [a, c]; field_simp [ht.ne']; ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc]
  have factor (x : ℝ) : exp (-x ^ 2 / 2) * exp (t * (x + d) ^ 2) =
      exp (-(c / 2) * (x - a) ^ 2) * exp (t * d ^ 2 / c) := by
    rw [← exp_add, complete, exp_add]
  simp_rw [factor]
  rw [integral_const_mul, integral_mul_const, show (∫ x : ℝ, exp (-(c / 2) * (x - a) ^ 2)) =
    ∫ x : ℝ, exp (-(c / 2) * x ^ 2) from
      integral_add_right_eq_self (fun x : ℝ => exp (-(c / 2) * x ^ 2)) (-a),
    integral_gaussian]
  change _ = (√c)⁻¹ * exp (t * d ^ 2 / c)
  rw [sqrt_div pi_pos.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_div hc.le]
  field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr hc).ne',
    (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']

private noncomputable def term (l d t : ℝ) :=
  -(log (1 - 2 * l * t)) / 2 + t * l * d ^ 2 / (1 - 2 * l * t)

-- Differentiate only where the denominator is positive. The two inverse powers
-- track the central and noncentral contributions at every order.
private lemma term_jet (l d : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < 1 - 2 * l * x) :
    iteratedDeriv (j + 1) (term l d) x =
      2 ^ j * j.factorial * l ^ (j + 1) *
        ((1 - 2 * l * x)⁻¹ ^ (j + 1) + (j + 1 : ℕ) * d ^ 2 * (1 - 2 * l * x)⁻¹ ^ (j + 2)) := by
  let U := fun t : ℝ => 1 - 2 * l * t
  have slope (x : ℝ) : HasDerivAt U (-(2 * l)) x := by
    simpa [U] using (((hasDerivAt_id x).const_mul (2 * l)).const_sub 1)
  induction j generalizing x with
  | zero =>
    rw [iteratedDeriv_one]
    have D := (((slope x).log hx.ne').neg.div_const 2).add
      (((((hasDerivAt_id x).mul_const l).mul_const (d ^ 2)).div (slope x) hx.ne'))
    change deriv (fun t => -(log (U t)) / 2 + t * l * d ^ 2 / U t) x = _
    apply D.congr_deriv ?_ |>.deriv
    dsimp [U]; push_cast; field_simp [hx.ne']; ring
  | succ j ih =>
    have he : iteratedDeriv (j + 1) (term l d) =ᶠ[𝓝 x] fun y =>
        2 ^ j * j.factorial * l ^ (j + 1) *
        ((U y)⁻¹ ^ (j + 1) + ((j + 1 : ℕ) : ℝ) * d ^ 2 * (U y)⁻¹ ^ (j + 2)) :=
      ((slope x).continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => ih hy
    rw [iteratedDeriv_succ, he.deriv_eq]
    have invD := (slope x).inv hx.ne'
    have D := ((invD.pow (j + 1)).add ((invD.pow (j + 2)).const_mul
      (((j + 1 : ℕ) : ℝ) * d ^ 2))).const_mul ((2 : ℝ) ^ j * j.factorial * l ^ (j + 1))
    apply D.congr_deriv ?_ |>.deriv
    dsimp only [U, Pi.inv_apply]
    simp only [div_eq_mul_inv, ← inv_pow]
    simp only [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      pow_succ, neg_neg]; ring

private lemma quadratic_cumulants {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    {ν : Measure Ω} (Q : Ω → ℝ) (hq : Measurable Q) (l d : n → ℝ)
    (law : ν.map Q = (Measure.pi fun _ : n => gaussianReal 0 1).map
      (fun z => ∑ j, l j * (z j + d j) ^ 2)) : 0 ∈ interior (integrableExpSet Q ν) ∧
    ∀ k : ℕ, 1 ≤ k → cumulant Q ν k = 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
      ((∑ j, l j ^ k) + (k : ℝ) * ∑ j, l j ^ k * d j ^ 2) := by
  let Y (z : n → ℝ) := ∑ j, l j * (z j + d j) ^ 2
  have hy : Measurable Y := by dsimp [Y]; fun_prop
  have nb : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < 1 - 2 * l j * t := by
    rw [Filter.eventually_all]; intro j
    exact (show ContinuousAt (fun t : ℝ => 1 - 2 * l j * t) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have M (t : ℝ) (ht : ∀ j, 0 < 1 - 2 * l j * t) : mgf Q ν t =
      ∏ j, ((√(1 - 2 * l j * t))⁻¹ * exp ((t * l j) * d j ^ 2 / (1 - 2 * l j * t))) := by
    have eq (z : n → ℝ) : exp (t * Y z) = ∏ j, exp ((t * l j) * (z j + d j) ^ 2) := by
      dsimp only [Y]; rw [mul_sum, exp_sum]; apply prod_congr rfl; intro i _; rw [mul_assoc]
    have I := integral_map (μ := ν) hq.aemeasurable (f := fun x : ℝ => exp (t * x)) (by fun_prop)
    rw [law, integral_map hy.aemeasurable (by fun_prop)] at I
    change (∫ x, exp (t * Q x) ∂ν) = _; rw [← I]; simp_rw [eq]
    rw [integral_fintype_prod_eq_prod (fun j (x : ℝ) => exp ((t * l j) * (x + d j) ^ 2))]
    apply prod_congr rfl; intro j _
    simpa only [show 2 * (t * l j) = 2 * l j * t by ring] using scalar_mgf (d j) (t * l j)
      (by convert ht j using 1; ring)
  have hi : 0 ∈ interior (integrableExpSet Q ν) := mem_interior_iff_mem_nhds.mpr <|
    nb.mono fun t ht => by
      change Integrable (fun x => exp (t * Q x)) ν
      apply Integrable.of_integral_ne_zero; change mgf Q ν t ≠ 0; rw [M t ht]
      exact prod_ne_zero_iff.mpr fun j _ =>
        mul_ne_zero (inv_ne_zero (sqrt_pos.mpr (ht j)).ne') (exp_pos _).ne'
  refine ⟨hi, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have E : cgf Q ν =ᶠ[𝓝 0] ∑ i, term (l i) (d i) := by
    filter_upwards [nb] with t ht
    rw [cgf, M t ht, log_prod (fun i _ =>
      mul_ne_zero (inv_ne_zero (sqrt_pos.mpr (ht i)).ne') (exp_pos _).ne')]
    rw [Finset.sum_apply]; apply sum_congr rfl; intro i _
    rw [log_mul (inv_ne_zero (sqrt_pos.mpr (ht i)).ne') (exp_pos _).ne', log_inv,
      log_sqrt (ht i).le, log_exp]
    unfold term; ring
  rw [cumulant, E.iteratedDeriv_eq, iteratedDeriv_sum (fun i _ => by
    unfold term
    fun_prop (disch := norm_num))]
  simp only [term_jet _ _ _ (x := 0) (by norm_num), mul_zero, sub_zero, inv_one, one_pow,
    Nat.cast_add, Nat.cast_one]
  simp only [mul_add, mul_one, mul_sum, Nat.succ_sub_one, Nat.cast_succ, ← sum_add_distrib]
  apply sum_congr rfl; intro i _
  simp only [Nat.succ_eq_add_one]; ring

section Spectral
variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev E := EuclideanSpace ℝ n
private abbrev Mat (n : Type*) := Matrix n n ℝ
private noncomputable def form (A : Mat n) (x : E (n := n)) := ofLp x ⬝ᵥ (A *ᵥ ofLp x)
omit [DecidableEq n] in
private lemma meas_form (A : Mat n) : Measurable (form A) := by
  unfold form dotProduct Matrix.mulVec
  fun_prop

omit [DecidableEq n] in
private lemma expansion (A : Mat n) (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (l : n → ℝ)
    (hb : ∀ j, A *ᵥ ofLp (b j) = l j • ofLp (b j)) (v : n → ℝ) :
    form A (∑ j, v j • b j) = ∑ j, l j * v j ^ 2 := by
  classical
  rw [form, ← inner_toEuclideanCLM]
  have Hv (j : n) : toEuclideanCLM (𝕜 := ℝ) A (b j) = l j • b j := by
    apply (WithLp.equiv 2 _).injective; simp [hb]
  simp only [map_sum, map_smul, Hv, smul_smul, b.orthonormal.inner_sum, conj_trivial]
  apply sum_congr rfl; intro i _; ring

omit [DecidableEq n] in
private lemma sandwich (A S : Mat n) (v : n → ℝ) :
    (S *ᵥ v) ⬝ᵥ A *ᵥ (S *ᵥ v) = v ⬝ᵥ (Sᵀ * A * S) *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

private lemma shifted_law (μ : EuclideanSpace ℝ n) (V A : Mat n)
    (S : Mat n) (hS : S = CFC.sqrt V) (hs : IsUnit S)
    (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (l : n → ℝ)
    (hb : ∀ j, (Sᵀ * A * S) *ᵥ ofLp (b j) = l j • ofLp (b j)) :
    (multivariateGaussian μ V).map (form A) = (Measure.pi fun _ : n => gaussianReal 0 1).map
      (fun z => ∑ j, l j * (z j + ⟪b j, toLp 2 (S⁻¹ *ᵥ ofLp μ)⟫) ^ 2) := by
  let w := toLp 2 (S⁻¹ *ᵥ ofLp μ)
  let δ (j : n) := ⟪b j, w⟫
  have hw : ∑ j, δ j • b j = w := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr w
  have sw : S *ᵥ ofLp w = ofLp μ := by
    change S *ᵥ S⁻¹ *ᵥ _ = _
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs), one_mulVec]
  rw [multivariateGaussian, ← hS, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (meas_form A) (by fun_prop),
    Measure.map_map ((meas_form A).comp (by fun_prop)) (by fun_prop)]
  congr 1; funext z
  let Z := ∑ j, z j • b j
  have vec : ofLp (μ + (toEuclideanCLM (𝕜 := ℝ) S) Z) = S *ᵥ ofLp (Z + w) := by
    rw [ofLp_add, ofLp_add, ofLp_toEuclideanCLM, mulVec_add, sw, add_comm]
  change form A (μ + (toEuclideanCLM (𝕜 := ℝ) S) Z) = ∑ j, l j * (z j + δ j) ^ 2
  rw [form, vec, sandwich]
  change form (Sᵀ * A * S) (Z + w) = _
  rw [show Z + w = ∑ j, (z j + δ j) • b j by simp only [add_smul, sum_add_distrib, hw, Z]]
  exact expansion _ b l hb _

private lemma trace_eigen_pow {M : Mat n} (hm : M.IsHermitian) (k : ℕ) :
    trace (M ^ k) = ∑ j, hm.eigenvalues j ^ k := by
  conv_lhs => rw [hm.spectral_theorem, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp

-- Compute both trace and mean - shift terms in the same eigenbasis; A and V need not commute.
private lemma power_parts (μ : EuclideanSpace ℝ n) (V A S : Mat n) (hss : S * S = V)
    (ht : Sᵀ = S) (hs : IsUnit S) (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (l : n → ℝ)
    (hb : ∀ j, (Sᵀ * A * S) *ᵥ ofLp (b j) = l j • ofLp (b j)) (k : ℕ) :
    trace ((A * V) ^ (k + 1)) = trace ((Sᵀ * A * S) ^ (k + 1)) ∧
      (ofLp μ ⬝ᵥ (((A * V) ^ k * A) *ᵥ ofLp μ)) =
        ∑ j, l j ^ (k + 1) * ⟪b j, toLp 2 (S⁻¹ *ᵥ ofLp μ)⟫ ^ 2 := by
  let M := Sᵀ * A * S
  have eq (k : ℕ) : M ^ (k + 1) = S * ((A * V) ^ k * A) * S := by
    induction k with
    | zero => simp [M, ht, mul_assoc]
    | succ k ih =>
      rw [pow_succ M (k + 1), ih, pow_succ (A * V) k]
      dsimp only [M]; rw [ht, ← hss]; simp only [mul_assoc]
  constructor
  · change _ = trace (M ^ (k + 1))
    rw [eq, trace_mul_cycle, hss, trace_mul_comm V, pow_succ, mul_assoc]
  · let w := toLp 2 (S⁻¹ *ᵥ ofLp μ)
    have sw : S *ᵥ ofLp w = ofLp μ := by
      change S *ᵥ S⁻¹ *ᵥ _ = _
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs), one_mulVec]
    have eigen (i : ℕ) (j : n) : M ^ i *ᵥ ofLp (b j) = l j ^ i • ofLp (b j) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hb j, smul_smul, pow_succ]
    have E := expansion (M ^ (k + 1)) b (fun j => l j ^ (k + 1)) (eigen _ ) (fun j => (b.repr w) j)
    rw [b.sum_repr] at E
    simp_rw [OrthonormalBasis.repr_apply_apply] at E
    change _ =
        ∑ j, l j ^ (k + 1) * ⟪b j, w⟫ ^ 2
    have sand := sandwich ((A * V) ^ k * A) S (ofLp w)
    rw [ht, sw] at sand
    rw [← E, form, eq]; exact sand
end Spectral

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
private noncomputable abbrev raw (X : Ω → ℝ) (P : Measure Ω) (k : ℕ) := ∫ x, X x ^ k ∂P

omit [IsProbabilityMeasure ν] in
private lemma central_sum {X : Ω → ℝ} (hint : ∀ k : ℕ, Integrable (fun x => X x ^ k) ν) (k : ℕ) :
    centralMoment X k ν =
      ∑ i ∈ range (k + 1), raw X ν i * (-(∫ x, X x ∂ν)) ^ (k - i) * k.choose i := by
  change (∫ x, (X x - ∫ y, X y ∂ν) ^ k ∂ν) = _
  simp only [sub_eq_add_neg, add_pow]
  rw [integral_finsetSum _ fun i _ => ((hint i).mul_const _).mul_const _]
  simp only [integral_mul_const, raw]

-- Differentiate M′ = K′ M by Leibniz, where M is the MGF and K its logarithm.
-- The first four coefficient identities convert raw moments to centered ones.
private lemma moment_identities {X : Ω → ℝ} (h : 0 ∈ interior (integrableExpSet X ν)) :
    (∫ x, X x ∂ν) = cumulant X ν 1 ∧ variance X ν = cumulant X ν 2 ∧
    centralMoment X 3 ν = cumulant X ν 3 ∧
    centralMoment X 4 ν = cumulant X ν 4 + 3 * (cumulant X ν 2) ^ 2 := by
  let A := raw X ν
  let K := cumulant X ν
  have hi := integrable_pow_of_mem_interior_integrableExpSet h
  have recu (k : ℕ) : A (k + 1) = ∑ i ∈ range (k + 1),
      (k.choose i : ℝ) * K (i + 1) * A (k - i) := by
    have derivE : deriv (mgf X ν) =ᶠ[𝓝 0] deriv (cgf X ν) * mgf X ν := by
      filter_upwards [isOpen_interior.mem_nhds h] with t ht
      rw [Pi.mul_apply, deriv_cgf ht,
        div_mul_cancel₀ _ (mgf_pos' (NeZero.ne ν) (interior_subset ht)).ne',
        (hasDerivAt_mgf ht).deriv]
    have D := (derivE.iteratedDeriv_eq k).trans
      (iteratedDeriv_mul (n := k) (analyticAt_cgf h).deriv.contDiffAt (analyticAt_mgf h).contDiffAt)
    rw [← iteratedDeriv_succ', iteratedDeriv_mgf_zero h] at D
    simpa only [A, K, cumulant, raw, ← iteratedDeriv_succ',
      iteratedDeriv_mgf_zero h, Pi.pow_apply] using D
  have z : A 0 = 1 := by simp [A, raw]
  have one : A 1 = ∫ x, X x ∂ν := by simp [A, raw]
  have r₁ := recu 0; have r₂ := recu 1; have r₃ := recu 2; have r₄ := recu 3
  norm_num [sum_range_succ, Nat.choose, z] at r₁ r₂ r₃ r₄
  have mean : (∫ x, X x ∂ν) = K 1 := one.symm.trans r₁
  have cm (k : ℕ) :
    centralMoment X k ν = ∑ i ∈ range (k + 1), A i * (-(K 1)) ^ (k - i) * k.choose i := by
    rw [← mean]; exact central_sum hi k
  have c₂ := cm 2; have c₃ := cm 3; have c₄ := cm 4
  norm_num [sum_range_succ, Nat.choose, z, r₁, r₂, r₃, r₄] at c₂ c₃ c₄
  have e₂ : variance X ν = centralMoment X 2 ν := by
    rw [variance_eq_integral (hi 1 |>.aestronglyMeasurable.aemeasurable.congr (by simp))]; rfl
  refine ⟨mean, ?_, ?_, ?_⟩
  · rw [e₂, c₂]; change _ = K 2; ring
  · rw [c₃]; change _ = K 3; ring
  · rw [c₄]; change _ = K 4 + 3 * (K 2) ^ 2; ring

private lemma gamma_stats {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (gammaMeasure a 1) ∧
    (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) (gammaMeasure a 1)) ∧
    (∫ y : ℝ, y ∂gammaMeasure a 1) = a ∧ variance id (gammaMeasure a 1) = a ∧
    skewness id (gammaMeasure a 1) = 2 / √a ∧ kurtosis id (gammaMeasure a 1) = 3 + 6 / a := by
  let P := gammaMeasure a 1
  have hp := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  let : IsProbabilityMeasure P := hp
  have I (k : ℕ) : raw id P k = (ascPochhammer ℝ k).eval a := by
    have E := integral_pow_mul_exp_neg_mul_gammaMeasure ha (b := 1) (c := 0) zero_lt_one
      (by norm_num) k
    simpa [P, raw] using E
  have hi (k : ℕ) : Integrable (fun y : ℝ => y ^ k) P := by
    simpa [P] using
      integrable_pow_mul_exp_neg_mul_gammaMeasure ha (b := 1) (c := 0) zero_lt_one
      (by norm_num) k
  have m : (∫ y : ℝ, y ∂P) = a := by simpa [P] using integral_id_gammaMeasure ha (r:=1) zero_lt_one
  have v : variance id P = a := by simpa [P] using variance_id_gammaMeasure ha (r:=1) zero_lt_one
  have cm (k : ℕ) := central_sum (X := id) (ν := P) hi k
  refine ⟨hp, hi, m, v, ?_, ?_⟩
  · change centralMoment id 3 P / (√(variance id P)) ^ 3 = _
    rw [cm, v]; simp only [id_eq, m, I]
    norm_num [sum_range_succ, ascPochhammer_succ_eval, Nat.choose]
    field_simp [ha.ne',(sqrt_pos.mpr ha).ne']; nlinarith [sq_sqrt ha.le]
  · change centralMoment id 4 P / (variance id P) ^ 2 = _
    rw [cm, v]; simp only [id_eq, m, I]
    norm_num [sum_range_succ, ascPochhammer_succ_eval, Nat.choose]
    field_simp [ha.ne']; ring
end Moments

private lemma affine_central {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hi : Integrable X P) (a b : ℝ) (k : ℕ) :
    centralMoment (fun x => a * X x + b) k P = a ^ k * centralMoment X k P := by
  have mean : (∫ x, a * X x + b ∂P) = a * (∫ x, X x ∂P) + b := by
    rw [integral_add (hi.const_mul a) (integrable_const b), integral_const_mul]; simp
  unfold centralMoment; simp only [Pi.pow_apply, Pi.sub_apply, mean]
  rw [← integral_const_mul (a ^ k)]; apply integral_congr_ae; filter_upwards with x
  rw [← mul_pow]; congr 1; ring

private lemma fit (m v g κ : ℝ) (hv : 0 < v) (hg : 0 < g) (hκ : 3 < κ) :
    ∃ α a b : ℝ, 0 < α ∧ 0 < a ∧
      skewness id (gammaMeasure α 1) / (kurtosis id (gammaMeasure α 1) - 3) = g / (κ - 3) ∧
      α = 9 * g ^ 2 / (κ - 3) ^ 2 ∧ (∀ β : ℝ, 0 < β →
        skewness id (gammaMeasure β 1) / (kurtosis id (gammaMeasure β 1) - 3) =
          g / (κ - 3) → β = α) ∧
      a = √v/√α ∧ b = m - a * α ∧
      (let T := fun y : ℝ => a * y + b
       (∫ y, T y ∂gammaMeasure α 1) = m ∧ variance T (gammaMeasure α 1) = v ∧
       skewness T (gammaMeasure α 1) = skewness id (gammaMeasure α 1) ∧
       kurtosis T (gammaMeasure α 1) = kurtosis id (gammaMeasure α 1) ∧
       ∀ q, (gammaMeasure α 1).real {y | q < T y} =
         1 - cdf (gammaMeasure α 1) (√α/√v * (q - m) + α)) := by
  let u := 3 * g / (κ - 3)
  have hu : 0 < u := div_pos (by positivity) (sub_pos.mpr hκ)
  have ratio (z : ℝ) (hz : 0 < z) : skewness id (gammaMeasure z 1) /
      (kurtosis id (gammaMeasure z 1) - 3) = √z / 3 := by
    obtain ⟨_, _, _, _, s, k⟩ := gamma_stats hz
    rw [s, k]; field_simp [hz.ne',(sqrt_pos.mpr hz).ne']; nlinarith [sq_sqrt hz.le]
  let α := u ^ 2
  have hα : 0 < α := sq_pos_of_pos hu
  have root : √α = u := sqrt_sq hu.le
  let a := √v/√α
  have ha : 0 < a := div_pos (sqrt_pos.mpr hv) (sqrt_pos.mpr hα)
  let b := m - a * α
  obtain ⟨hp, hi, hm, hvar, _, _⟩ := gamma_stats hα
  let : IsProbabilityMeasure (gammaMeasure α 1) := hp
  let P := gammaMeasure α 1
  have hi' : Integrable (fun y : ℝ => y) (gammaMeasure α 1) := by simpa using hi 1
  have var : variance (fun y : ℝ => a * y + b) P = a ^ 2 * α := by
    rw [variance_add_const (by fun_prop), variance_const_mul]; exact congrArg (a ^ 2 * ·) hvar
  refine ⟨α, a, b, hα, ha, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ratio _ hα, root]; dsimp [u]; ring
  · dsimp [α, u]; rw [div_pow]; ring
  · intro z hz e; rw [ratio _ hz] at e
    have E : √z = u := by dsimp [u]; linear_combination 3 * e
    change z = u ^ 2; rw [← E, sq_sqrt hz.le]
  · rw [integral_add (hi'.const_mul a) (integrable_const b), integral_const_mul, hm]; simp [b]
  · rw [var]; dsimp [a]; rw [div_pow, sq_sqrt hv.le, sq_sqrt hα.le]; field_simp
  · unfold skewness
    rw [affine_central (fun x : ℝ => x) hi' a b 3, var, hvar,
      sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
    rw [mul_pow]; field_simp [ha.ne',(sqrt_pos.mpr hα).ne']; rfl
  · unfold kurtosis
    rw [affine_central (fun x : ℝ => x) hi' a b 4, var, hvar]
    field_simp [ha.ne', hα.ne']; rfl
  · intro q
    have eq : {y : ℝ | q < a * y + b} = (Iic (√α/√v * (q - m) + α))ᶜ := by
      ext y; simp only [Set.mem_ofPred_eq, mem_compl_iff, Set.mem_Iic, not_le]; dsimp [a, b]
      have hv' := sqrt_pos.mpr hv; have hα' := sqrt_pos.mpr hα
      constructor <;> intro H <;> field_simp at H ⊢ <;> nlinarith
    rw [eq, measureReal_compl measurableSet_Iic, cdf_eq_real]; simp

private lemma minimize (g κ : ℝ) (hg : 0 < g) :
    let error := fun α : ℝ => (2 / √α - g) ^ 2 + (3 + 6 / α - κ) ^ 2
    (∃! α : ℝ, 0 < α ∧ g * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0) ∧
    ∀ α : ℝ, 0 < α → ((∀ β : ℝ, 0 < β → error α ≤ error β) ↔
      g * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0) := by
  let G (x : ℝ) := 36 * x ^ 3 + 2 * (10 - 3 * κ) * x - g
  let e (x : ℝ) := (2 * x - g) ^ 2 + (3 + 6 * x ^ 2 - κ) ^ 2
  let B := |2 * (10 - 3 * κ)|+g + 2
  have hB : 1 < B := by dsimp [B]; linarith [abs_nonneg (2 * (10 - 3 * κ))]
  have lo : G 0 < 0 := by dsimp [G]; linarith
  have hi : 0 < G B := by
    have h₁ : -B < 2 * (10 - 3 * κ) := by dsimp [B]; linarith [neg_abs_le (2 * (10 - 3 * κ))]
    have h₂ : g < B := by dsimp [B]; linarith [abs_nonneg (2 * (10 - 3 * κ))]
    dsimp [G]; nlinarith [mul_lt_mul_of_pos_right h₁ (by linarith : 0 < B),
      mul_pos (by linarith : 0 < 36 * B - 2) (sq_pos_of_pos (by linarith : 0 < B))]
  obtain ⟨u, hu, G₀⟩ := intermediate_value_Icc (by linarith : 0 ≤ B) (f := G)
    (by dsimp [G]; fun_prop) (show 0 ∈ Icc (G 0) (G B) from ⟨lo.le, hi.le⟩)
  have up : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith)
  -- Factoring the error gap at a positive root proves strict optimality and uniqueness.
  have gap {w : ℝ} (hw : 0 < w) (root : G w = 0) (x : ℝ) (hx : x ≠ w) : e w < e x := by
    have eq : e x - e w = (x - w) ^ 2 * (36 * (x + w) ^ 2 + 2 * g / w) := by
      dsimp [e, G] at root ⊢; field_simp [hw.ne']; linear_combination (2 * (x - w) * (x + w)) * root
    apply sub_pos.mp; rw [eq]; positivity [sq_pos_of_ne_zero (sub_ne_zero.mpr hx)]
  have unique {x : ℝ} (hx : 0 < x) (he : G x = 0) : x = u := by
    by_contra ne; exact (gap up G₀ x ne).not_gt (gap hx he u (Ne.symm ne))
  let w (α : ℝ) := (√α)⁻¹
  have equivRoot (α : ℝ) (ha : 0 < α) : G (w α) = 0 ↔
      g * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0 := by
    have h : α ^ (3 / 2 : ℝ) = (√α) ^ 3 := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ha.le]; norm_num
    rw [h]; dsimp [G, w]; have hn := (sqrt_pos.mpr ha).ne'
    field_simp [hn]; constructor <;> intro H <;> nlinarith [sq_sqrt ha.le,
       congrArg (fun z : ℝ => z * (2 * (10 - 3 * κ))) (sq_sqrt ha.le)]
  have evalE (α : ℝ) (ha : 0 < α) : (2 / √α - g) ^ 2 + (3 + 6 / α - κ) ^ 2 = e (w α) := by
    dsimp [e, w]; rw [inv_pow, sq_sqrt ha.le]; ring
  let α₀ := (u⁻¹) ^ 2
  have pos₀ : 0 < α₀ := sq_pos_of_pos (inv_pos.mpr up)
  have root₀ : w α₀ = u := by dsimp [w, α₀]; rw [sqrt_sq (inv_pos.mpr up).le, inv_inv]
  have inj (α : ℝ) (ha : 0 < α) (he : w α = u) : α = α₀ := by
    dsimp [α₀]; rw [← he]; simp [w, sq_sqrt ha.le]
  dsimp only
  refine ⟨⟨α₀, ⟨pos₀,(equivRoot _ pos₀).mp (root₀ ▸ G₀)⟩, fun x hx => inj _ hx.1
    (unique (inv_pos.mpr (sqrt_pos.mpr hx.1)) ((equivRoot _ hx.1).mpr hx.2))⟩, ?_⟩
  intro α ha; rw [← equivRoot _ ha]
  constructor
  · intro h; by_contra ne
    have dif : w α ≠ u := by intro z; rw [z, G₀] at ne; contradiction
    have H := h α₀ pos₀; rw [evalE _ ha, evalE _ pos₀, root₀] at H; exact (gap up G₀ _ dif).not_ge H
  · intro root β hb; rw [evalE _ ha, evalE _ hb]; by_cases same : w β = w α
    · rw [same]
    · exact (gap (inv_pos.mpr (sqrt_pos.mpr ha)) root _ same).le

/-- **Moment-ratio gamma approximation of a noncentral Gaussian quadratic form.**
For `X ~ N(μ, Σ)`, `Σ` positive definite, and nonzero positive semidefinite `A`, the
quadratic form `Q = Xᵀ A X` has a noncentral weighted chi-square representation. Its
cumulants have the spectral and trace formulas below, and its variance, third and fourth
cumulants are positive. Its skewness is positive and its kurtosis exceeds three.

For every `α > 0`, the law `Gamma(α, 1)` has finite moments, mean and variance `α`,
skewness `2 / √α` and kurtosis `3 + 6 / α`. The unique positive gamma shape matching
skewness divided by excess kurtosis is `α = 9 γ² / (κ - 3)²`. The positive affine fit
matches the mean and variance of `Q` and retains the skewness and kurtosis of the gamma
variable, not necessarily those of `Q`. Its survival function is the displayed gamma
survival probability, used to approximate the right tail of `Q`. The minimized-error variant
is characterized by its unique positive stationary root and global minimum.

Finite moments and existence of an MGF near zero are conclusions for this Gaussian
model, not additional hypotheses. The central specialization reuses `weightedChiSq`;
its standard-Gaussian prerequisite is
`MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.stdGaussian_map_inner_eq_weightedChiSq`.

Completing the square gives the log MGF on a neighborhood of zero. Its derivatives give the
cumulants at every positive order. For the minimized-error fit, use the inverse square root
of the shape as the variable: at the positive stationary root the quartic error has a
strictly positive gap at every other point. The fitted tail is an approximation, not an
identity for the original Gaussian quadratic form.

The derivation is given here, from the Gaussian integral, the spectral theorem and the
moments of the unit-rate gamma law. -/
public theorem moment_ratio_gamma {n : Type*} [Fintype n] [DecidableEq n]
    (μ : EuclideanSpace ℝ n) (V A : Matrix n n ℝ)
    (hV : V.PosDef) (hA : A.PosSemidef) (hA0 : A ≠ 0) :
    let ν := multivariateGaussian μ V
    let Q : EuclideanSpace ℝ n → ℝ := fun x => ofLp x ⬝ᵥ (A *ᵥ ofLp x)
    let c := cumulant Q ν
    let m := ∫ x, Q x ∂ν
    let v := variance Q ν
    let σ := Real.sqrt v
    let γ := skewness Q ν
    let κ := kurtosis Q ν
    let S := CFC.sqrt V
    let M := Sᵀ * A * S
    (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε,
      Integrable (fun x => Real.exp (t * Q x)) ν) ∧
    (∀ k : ℕ, Integrable (fun x => Q x ^ k) ν) ∧
    IsUnit S ∧
    (∃ (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (lam : n → ℝ),
      (∀ j, M *ᵥ ofLp (b j) = lam j • ofLp (b j)) ∧
      (∀ j, 0 ≤ lam j) ∧ lam ≠ 0 ∧
      (let δ : n → ℝ := fun j => ⟪b j, toLp 2 (S⁻¹ *ᵥ ofLp μ)⟫
       ν.map Q = (Measure.pi fun _ : n => gaussianReal 0 1).map
         (fun z => ∑ j, lam j * (z j + δ j) ^ 2) ∧
       (μ = 0 → ν.map Q =
         MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.weightedChiSq lam) ∧
       (∀ k : ℕ, 1 ≤ k →
         c k = 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
           ((∑ j, lam j ^ k) + (k : ℝ) * ∑ j, lam j ^ k * δ j ^ 2)) ∧
       (∀ k : ℕ, 1 ≤ k →
         c k = 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
           (trace ((A * V) ^ k) +
             (k : ℝ) * (ofLp μ ⬝ᵥ (((A * V) ^ (k - 1) * A) *ᵥ ofLp μ)))))) ∧
    m = c 1 ∧ v = c 2 ∧
    γ = c 3 / (c 2) ^ (3 / 2 : ℝ) ∧ κ = c 4 / (c 2) ^ 2 + 3 ∧
    0 < c 2 ∧ 0 < c 3 ∧ 0 < c 4 ∧ 0 < γ ∧ 3 < κ ∧
    (∀ α : ℝ, 0 < α →
      IsProbabilityMeasure (gammaMeasure α 1) ∧
      (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) (gammaMeasure α 1)) ∧
      (∫ y : ℝ, y ∂gammaMeasure α 1) = α ∧
      variance id (gammaMeasure α 1) = α ∧
      skewness id (gammaMeasure α 1) = 2 / Real.sqrt α ∧
      kurtosis id (gammaMeasure α 1) = 3 + 6 / α) ∧
    (∃ α a b : ℝ,
      0 < α ∧ 0 < a ∧
      skewness id (gammaMeasure α 1) / (kurtosis id (gammaMeasure α 1) - 3) =
        γ / (κ - 3) ∧
      α = 9 * γ ^ 2 / (κ - 3) ^ 2 ∧
      (∀ β : ℝ, 0 < β →
        skewness id (gammaMeasure β 1) / (kurtosis id (gammaMeasure β 1) - 3) =
          γ / (κ - 3) → β = α) ∧
      a = σ / Real.sqrt α ∧ b = m - a * α ∧
      (let T : ℝ → ℝ := fun y => a * y + b
       (∫ y, T y ∂gammaMeasure α 1) = m ∧
       variance T (gammaMeasure α 1) = v ∧
       skewness T (gammaMeasure α 1) = skewness id (gammaMeasure α 1) ∧
       kurtosis T (gammaMeasure α 1) = kurtosis id (gammaMeasure α 1) ∧
       (∀ q : ℝ, (gammaMeasure α 1).real {y | q < T y} =
         1 - cdf (gammaMeasure α 1) (Real.sqrt α / σ * (q - m) + α)))) ∧
    (let error : ℝ → ℝ := fun α =>
       (2 / Real.sqrt α - γ) ^ 2 + (3 + 6 / α - κ) ^ 2
     (∃! α : ℝ, 0 < α ∧
       γ * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0) ∧
     (∀ α : ℝ, 0 < α →
       ((∀ β : ℝ, 0 < β → error α ≤ error β) ↔
         γ * α ^ (3 / 2 : ℝ) - 2 * (10 - 3 * κ) * α - 36 = 0))) := by
  classical
  let S := CFC.sqrt V
  let M := Sᵀ * A * S
  let ν := multivariateGaussian μ V
  let Q := form A
  let c := cumulant Q ν
  have ss : S * S = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  have su : IsUnit S := isUnit_of_mul_isUnit_left (ss ▸ hV.isUnit : IsUnit (S * S))
  have st : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg V).posSemidef.isHermitian.eq
  have mp : M.PosSemidef := by
    simpa only [M, conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same S
  let b := mp.isHermitian.eigenvectorBasis
  let l := mp.isHermitian.eigenvalues
  have ev := mp.isHermitian.mulVec_eigenvectorBasis
  let δ (j : n) := ⟪b j, toLp 2 (S⁻¹ *ᵥ ofLp μ)⟫
  have law := shifted_law μ V A S rfl su b l ev
  have ln (i : n) : 0 ≤ l i := mp.eigenvalues_nonneg i
  have lne : l ≠ 0 := by
    intro h
    have z := mp.isHermitian.eigenvalues_eq_zero_iff.mp h
    change Sᵀ * A * S = 0 at z; rw [st] at z
    apply hA0; apply su.mul_left_cancel; apply su.mul_right_cancel
    simpa only [mul_zero, zero_mul] using z
  obtain ⟨hi, cums⟩ := quadratic_cumulants Q (meas_form A) l δ law
  obtain ⟨mean, var, third, fourth⟩ := moment_identities hi
  change centralMoment Q 3 ν = c 3 at third
  change centralMoment Q 4 ν = c 4 + 3 * (c 2) ^ 2 at fourth
  change variance Q ν = c 2 at var
  have pos (k : ℕ) (hk : 1 ≤ k) : 0 < c k := by
    rw [show c k = _ from cums k hk]
    obtain ⟨i, hip⟩ : ∃ i, 0 < l i := by
      by_contra! h; exact lne (funext fun i => le_antisymm (h i) (ln i))
    have hl : 0 < ∑ j, l j ^ k :=
      sum_pos' (fun j _ => pow_nonneg (ln j) _) ⟨i, mem_univ _, pow_pos hip k⟩
    have hd : 0 ≤ ∑ j, l j ^ k * δ j ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (pow_nonneg (ln j) _) (sq_nonneg _)
    positivity
  have pv := pos 2 (by decide); have p₃ := pos 3 (by decide); have p₄ := pos 4 (by decide)
  let γ := skewness Q ν
  let κ := kurtosis Q ν
  have sg : γ = c 3 / (c 2) ^ (3 / 2 : ℝ) := by
    change centralMoment Q 3 ν / (√(variance Q ν)) ^ 3 = _
    rw [third, var, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul pv.le]; norm_num
  have kt : κ = c 4 / (c 2) ^ 2 + 3 := by
    change centralMoment Q 4 ν / (variance Q ν) ^ 2 = _; rw [fourth, var]; field_simp [pv.ne']
  have pg : 0 < γ := sg ▸ div_pos p₃ (rpow_pos_of_pos pv _)
  have pk : 3 < κ := by rw [kt]; linarith [div_pos p₄ (sq_pos_of_pos pv)]
  dsimp only
  refine ⟨?_, integrable_pow_of_mem_interior_integrableExpSet hi, su,
    ⟨b, l, ev, ln, lne, law, ?_, cums, ?_⟩, mean, var, sg, kt, pv, p₃, p₄, pg, pk,
    fun _ h => gamma_stats h, fit _ _ _ _ (var ▸ pv) pg pk, minimize _ _ pg⟩
  · obtain ⟨ε, hε, subset⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    refine ⟨ε, hε, fun t ht => subset ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht
  · intro h; subst μ
    change (multivariateGaussian 0 V).map (form A) = _
    simpa [MathlibExt.Biology.StatisticalGenetics.BurdenSKAT.weightedChiSq] using law
  · intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    change cumulant Q (multivariateGaussian μ V) (j + 1) = _
    rw [cums _ (by omega)]
    obtain ⟨tr, mq⟩ := power_parts μ V A S ss st su b l ev j
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; rw [tr, trace_eigen_pow mp.isHermitian, mq]

end WantedExt.Biology.MomentRatioGammaWanted
