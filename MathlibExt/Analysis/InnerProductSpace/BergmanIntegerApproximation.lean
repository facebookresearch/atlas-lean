/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BergmanSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer polynomial approximation in the Bergman space of the unit disk

In the coefficient model the normalized area norm weights Taylor coefficient number $k$ by
$1/(k+1)$ in the squared error. We identify this norm with the disk integral and use it to
minimize over genuine integer polynomials.
-/

public noncomputable section
namespace MathlibExt.Analysis.InnerProductSpace.BergmanSpace
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal _root_.lp Polynomial Topology
open Complex Real MeasureTheory Set Filter Finset Polynomial

private abbrev disk := Metric.ball (0 : ℂ) 1

private abbrev box := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π

private def angular (m n : ℕ) (t : ℝ) : ℂ :=
  exp (((n : ℂ) - m) * I * t)

private def radial (k : ℕ) (r : ℝ) : ℂ := (r : ℂ) ^ k

private lemma angle (m n : ℕ) : (∫ t in Ioo (-π) π, angular m n t) =
    if m = n then ((2 * π : ℝ) : ℂ) else (0 : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  by_cases e : m = n
  · subst n; simp [angular]; ring
  · unfold angular; rw [ite_eq_right e, integral_exp_mul_complex]
    · have z : exp (((n : ℂ) - m) * I * π) = exp (((n : ℂ) - m) * I * (-π : ℝ)) := by
        have h : exp (((n : ℂ) - m) * I * π - (((n : ℂ) - m) * I * (-π : ℝ))) = 1 := by
          rw [show ((n : ℂ) - m) * I * π - (((n : ℂ) - m) * I * (-π : ℝ)) =
            n * (2 * π * I) - m * (2 * π * I) by push_cast; ring, Complex.exp_sub]
          simp [exp_nat_mul_two_pi_mul_I]
        rwa [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
      rw [z, sub_self, zero_div]
    · exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm e))) I_ne_zero

private lemma radius (k : ℕ) : (∫ r in Ioo (0 : ℝ) 1, radial k r) = ((k : ℂ) + 1)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [radial, ← ofReal_pow, intervalIntegral.integral_ofReal, integral_pow]; simp

private lemma at_polar (m n : ℕ) (p : ℝ × ℝ) :
    p.1 • (conj (Complex.polarCoord.symm p) ^ m * Complex.polarCoord.symm p ^ n) =
      radial (m + n + 1) p.1 * angular m n p.2 := by
  have form : Complex.polarCoord.symm p = (p.1 : ℂ) * exp (p.2 * I) := by
    simp [exp_mul_I, Complex.polarCoord_symm_apply]
  rw [form]; simp only [real_smul, map_mul, conj_ofReal, ← Complex.exp_conj,
    map_mul, conj_ofReal, conj_I, mul_pow, radial, angular, ← Complex.exp_nat_mul]
  rw [show ((n : ℂ) - m) * I * p.2 = m * (p.2 * -I) + n * (p.2 * I) by ring, Complex.exp_add]
  rw [pow_succ, pow_add]; ring

-- The angular integral kills off-diagonal terms. The radial moment on the diagonal is
-- $\int_0^1 r^{2k+1}\,dr=1/(2k+2)$, giving the unnormalized disk moment $\pi/(k+1)$.

private lemma moment (m n : ℕ) : (∫ z in disk, conj z ^ m * z ^ n) =
    if m = n then ((π / (m + 1) : ℝ) : ℂ) else 0 := by
  let f (z : ℂ) := conj z ^ m * z ^ n
  let g (p : ℝ × ℝ) := radial (m + n + 1) p.1 * angular m n p.2
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have red : ∀ p ∈ _root_.polarCoord.target,
      p.1 • disk.indicator f (Complex.polarCoord.symm p) = box.indicator g p := by
    intro p hp; change p.1 ∈ Ioi (0 : ℝ) ∧ p.2 ∈ Ioo (-π) π at hp
    have mem : Complex.polarCoord.symm p ∈ disk ↔ p.1 < 1 := by
      simp [disk, Metric.mem_ball, abs_of_pos hp.1]
    by_cases h : p.1 < 1
    · rw [indicator_of_mem (mem.mpr h), indicator_of_mem (show p ∈ box from ⟨⟨hp.1, h⟩, hp.2⟩)]
      exact at_polar m n p
    · rw [indicator_of_notMem (fun t ↦ h (mem.mp t)),
        indicator_of_notMem (show p ∉ box from fun t ↦ h t.1.2), smul_zero]
  change (∫ p in _root_.polarCoord.target, p.1 • disk.indicator f (Complex.polarCoord.symm p)) = _
  rw [setIntegral_congr_fun (show MeasurableSet _root_.polarCoord.target from
    measurableSet_Ioi.prod measurableSet_Ioo) red,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have sub : box ⊆ _root_.polarCoord.target := fun p hp ↦ ⟨hp.1.1, hp.2⟩
  rw [inter_eq_right.mpr sub, Measure.volume_eq_prod, setIntegral_prod_mul, radius, angle]
  by_cases e : m = n
  · subst m; simp only [ite_true, Nat.cast_add, Nat.cast_one, ofReal_div, ofReal_mul,
      ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_one]
    rw [show (n : ℂ) + n + 1 + 1 = 2 * (n + 1) by ring]
    field_simp
  · simp [e]

private abbrev μ : Measure ℂ := ENNReal.ofReal π⁻¹ • volume.restrict disk

private instance : IsFiniteMeasure (volume.restrict disk) := by
  constructor; simp [measure_ball_lt_top]

private instance : IsFiniteMeasure μ := by
  constructor; rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private def mon (k : ℕ) (z : ℂ) := (√(k + 1 : ℝ) : ℂ) * z ^ k

private lemma mon_lp (k : ℕ) : MemLp (mon k) 2 μ := by
  have h : Continuous (mon k) := by unfold mon; fun_prop
  apply MemLp.of_bound h.aestronglyMeasurable (√(k + 1 : ℝ))
  have ae : ∀ᵐ z ∂μ, z ∈ disk := Measure.ae_smul_measure_le _
    (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  filter_upwards [ae] with z hz
  rw [mon, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), norm_pow]
  have hz' : ‖z‖ < 1 := by simpa [disk, Metric.mem_ball] using hz
  exact mul_le_of_le_one_right (sqrt_nonneg _) (pow_le_one₀ (norm_nonneg _) hz'.le)

private abbrev monL (k : ℕ) := (mon_lp k).toLp (mon k)

private lemma orth : Orthonormal ℂ monL := by
  rw [orthonormal_iff_ite]; intro i j; rw [MeasureTheory.L2.inner_def]
  have ch : (∫ z, inner ℂ (monL i z) (monL j z) ∂μ) =
      ∫ z, ((√(i + 1 : ℝ) : ℂ) * (√(j + 1 : ℝ) : ℂ)) * (conj z ^ i * z ^ j) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(mon_lp i).coeFn_toLp, (mon_lp j).coeFn_toLp] with z hi hj
    rw [hi, hj, RCLike.inner_apply']; simp [mon, map_mul]; ring
  rw [ch, integral_const_mul, integral_smul_measure, moment]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr pi_pos.le), real_smul]
  split_ifs with e
  · subst j; have sq : (√(i + 1 : ℝ) : ℂ) ^ 2 = (i : ℂ) + 1 := by
      rw [← ofReal_pow, sq_sqrt (by positivity)]; push_cast; rfl
    push_cast; rw [← pow_two, sq]; field_simp
  · simp

private abbrev taylor (b : ℓ²(ℕ, ℂ)) (k : ℕ) : ℂ := b k * (√(k + 1 : ℝ) : ℂ)

private abbrev series (b : ℓ²(ℕ, ℂ)) (z : ℂ) := ∑' k, taylor b k * z ^ k

-- On the disk the Hilbert-space sum agrees almost everywhere with the pointwise Taylor sum:
-- pass to an almost-everywhere convergent subsequence of the polynomial partial sums in L².

private lemma area_id (b : ℓ²(ℕ, ℂ)) : (∫ z, ‖series b z‖ ^ 2 ∂μ) = ‖b‖ ^ 2 := by
  let F := orth.orthogonalFamily.linearIsometry b
  let trunc (N : ℕ) := ∑ i ∈ range N, b i • monL i
  have tends : Tendsto trunc atTop (𝓝 F) := by
    simpa only [trunc, LinearIsometry.toSpanSingleton_apply] using
      (orth.orthogonalFamily.hasSum_linearIsometry b).tendsto_sum_nat
  obtain ⟨ns, mono, lim⟩ := (tendstoInMeasure_of_tendsto_Lp tends).exists_seq_tendsto_ae
  have rep (N : ℕ) : ⇑(trunc N) =ᵐ[μ] (fun z ↦ ∑ k ∈ range N, taylor b k * z ^ k) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have eq (k : ℕ) : ⇑(b k • monL k) =ᵐ[μ] fun z ↦ taylor b k * z ^ k := by
      filter_upwards [Lp.coeFn_smul (b k) (monL k), (mon_lp k).coeFn_toLp] with z h g
      simp [h, g, mon, mul_assoc]
    filter_upwards [eventuallyEq_sum (s := range N) (fun k _ ↦ eq k)] with x hx
    simpa only [Finset.sum_apply] using hx
  have ae : ∀ᵐ z ∂μ, z ∈ disk := Measure.ae_smul_measure_le _
    (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  have same : ⇑F =ᵐ[μ] series b := by
    filter_upwards [lim, ae_all_iff.mpr rep, ae] with z lim pointwise hzmem
    have h : ‖z‖ < 1 := by simpa [disk, Metric.mem_ball] using hzmem
    have tsum := (summable_bergmanEval_terms z h b).hasSum.tendsto_sum_nat.comp mono.tendsto_atTop
    apply tendsto_nhds_unique lim
    exact tsum.congr (fun k ↦ (pointwise (ns k)).symm)
  have fn : ‖F‖ = ‖b‖ := orth.orthogonalFamily.linearIsometry.norm_map b
  apply Complex.ofReal_injective
  refine (integral_complex_ofReal (μ := μ) (f := fun z ↦ ‖series b z‖ ^ 2)).symm.trans ?_
  rw [ofReal_pow, ← fn]
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [same] with z h; simp [h, inner_self_eq_norm_sq_to_K]

/-- **Disk-area isometry for Bergman coefficients.** For $b\in\ell^2$, put
$f(z)=\sum_{k\ge0}b_k\sqrt{k+1}\,z^k$. Then
$\pi^{-1}\int_{|z|<1}|f(z)|^2\,dA(z)=\|b\|_2^2$.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§1, p. 2, for the area normalization. The identity for the coefficient model is proved here. -/
theorem bergman_disk_integral (b : ℓ²(ℕ, ℂ)) :
    π⁻¹ * (∫ z in Metric.ball (0 : ℂ) 1,
      ‖∑' k : ℕ, b k * (√(k + 1 : ℝ) : ℂ) * z ^ k‖ ^ 2) = ‖b‖ ^ 2 := by
  simpa [μ, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr pi_pos.le)] using area_id b

/-- **Integer polynomial in Bergman coordinates.** The $k$th coordinate in the orthonormal
basis is the ordinary coefficient of $z^k$ divided by $\sqrt{k+1}$.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, p. 7, for the approximating class. -/
noncomputable def integerPolynomial (P : ℤ[X]) : ℓ²(ℕ, ℂ) :=
  ∑ k ∈ P.support, lp.single 2 k ((P.coeff k : ℂ) / (√(k + 1 : ℝ) : ℂ))

/-- **Orthonormal coordinates of an integer polynomial.** The coefficient of the rescaled
monomial of degree $k$ is the ordinary Taylor coefficient divided by $\sqrt{k+1}$.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, p. 7, for the integer polynomial approximation problem. -/
@[simp] theorem integerPolynomial_apply (P : ℤ[X]) (k : ℕ) :
    integerPolynomial P k = (P.coeff k : ℂ) / (√(k + 1 : ℝ) : ℂ) := by
  classical
  rw [integerPolynomial, lp.coeFn_sum]; simp only [Finset.sum_apply, lp.single_apply]
  simp only [Pi.single_apply]; by_cases h : P.coeff k = 0 <;> simp [h]

private lemma root_ne (k : ℕ) : (√(k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
  (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma coeff_id (b : ℓ²(ℕ, ℂ)) (k : ℕ) :
    ‖taylor b k‖ ^ 2 / (k + 1 : ℝ) = ‖b k‖ ^ 2 := by
  rw [taylor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    sq_sqrt (by positivity), mul_div_cancel_right₀ _ (by positivity)]

private lemma coord_sum (b : ℓ²(ℕ, ℂ)) : HasSum (fun k : ℕ ↦ ‖b k‖ ^ 2) (‖b‖ ^ 2) := by
  simpa [rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) b

private lemma err_term (b : ℓ²(ℕ, ℂ)) (P : ℤ[X]) (k : ℕ) :
    ‖(b - integerPolynomial P) k‖ ^ 2 = ‖taylor b k - P.coeff k‖ ^ 2 / (k + 1 : ℝ) := by
  rw [← coeff_id]; congr 2; unfold taylor
  simp only [lp.coeFn_sub, Pi.sub_apply, integerPolynomial_apply, sub_mul,
    div_mul_cancel₀ _ (root_ne k)]

/-- **Polynomial evaluation in the disk.** Embedding an integer polynomial in Bergman coordinates
preserves its value at each point of the open unit disk.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, p. 7, specifies the integer polynomial approximation problem. Agreement of
the coefficient embedding with ordinary polynomial evaluation is proved here. -/
theorem bergmanEval_integerPolynomial (P : ℤ[X]) (z : ℂ) (hz : ‖z‖ < 1) :
    bergmanEval z hz (integerPolynomial P) = P.eval₂ (Int.castRingHom ℂ) z := by
  rw [bergmanEval_eq_tsum, Polynomial.eval₂_eq_sum]
  simp_rw [integerPolynomial_apply, div_mul_cancel₀ _ (root_ne _)]
  apply tsum_eq_sum; intro k h; simp [notMem_support_iff.mp h]

private def nearest (z : ℂ) : ℤ := round z.re

private abbrev lattice : Set ℂ := Set.range (fun m : ℤ ↦ (m : ℂ))

private lemma nearest_le (z : ℂ) (q : ℤ) : ‖z - nearest z‖ ≤ ‖z - q‖ := by
  have r := round_le z.re q
  have sq := sq_le_sq.mpr r
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, sub_im, intCast_re, intCast_im, sub_zero, nearest]; nlinarith

private lemma integer_dist (z : ℂ) : Metric.infDist z lattice = ‖z - nearest z‖ := by
  rw [← dist_eq_norm]
  apply le_antisymm (Metric.infDist_le_dist_of_mem (show (nearest z : ℂ) ∈ lattice from ⟨_, rfl⟩))
  apply (Metric.le_infDist (Set.range_nonempty _)).mpr
  rintro _ ⟨m, rfl⟩; simpa only [dist_eq_norm] using nearest_le z m

/-- **Rounded Taylor polynomial.** Keep the coefficients of orders $0$ through $n$ and round
each real part to a nearest integer; at a half-integer choose the larger integer.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, p. 7, for integer approximation. The bounded-degree choice is derived here. -/
noncomputable def roundedTaylor (b : ℓ²(ℕ, ℂ)) (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), Polynomial.monomial k (nearest (taylor b k))

private lemma rounded_coeff (b : ℓ²(ℕ, ℂ)) (n k : ℕ) :
    (roundedTaylor b n).coeff k = if k ≤ n then nearest (taylor b k) else 0 := by
  simp [roundedTaylor, coeff_monomial, Finsupp.single_apply]

/-- **Coefficients of the rounded Taylor polynomial.** For $k\le n$, the coefficient is the
integer nearest to $\Re a_k$, choosing the larger integer on a tie. For $k>n$, it is zero.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, p. 7, for the integer polynomial approximation problem.
The coefficient choice is derived here. -/
theorem coeff_roundedTaylor (b : ℓ²(ℕ, ℂ)) (n k : ℕ) :
    (roundedTaylor b n).coeff k = if k ≤ n then round (b k * (√(k + 1 : ℝ) : ℂ)).re else 0 :=
  rounded_coeff b n k

private lemma rounded_degree (b : ℓ²(ℕ, ℂ)) (n : ℕ) : (roundedTaylor b n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi; simp [rounded_coeff, hi.not_ge]

private lemma error_split (b : ℓ²(ℕ, ℂ)) (P : ℤ[X]) {n : ℕ} (deg : P.natDegree ≤ n) :
    ‖b - integerPolynomial P‖ ^ 2 =
      (∑ k ∈ range (n + 1), ‖taylor b k - P.coeff k‖ ^ 2 / (k + 1 : ℝ)) +
        ∑' j : ℕ, ‖b (j + (n + 1))‖ ^ 2 := by
  let d := b - integerPolynomial P; have h := coord_sum d
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add (n + 1)]
  congr 1
  · apply sum_congr rfl; intro i _; exact err_term b P i
  · apply tsum_congr; intro j
    have zero : P.coeff (j + (n + 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [d, integerPolynomial_apply, zero]

/-- **Best integer polynomial of bounded degree in Bergman norm.** Rounding the real parts of
Taylor coefficients through order $n$ gives an integer polynomial of degree at most $n$ with
least squared error. With $a_k=b_k\sqrt{k+1}$, this error is the sum of the squared complex
distances from $a_k$ to the integers, weighted by $1/(k+1)$, for $k\le n$, plus the omitted
Taylor energy. The omitted energy is $\sum_{k>n}|a_k|^2/(k+1)$.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, (4.2), p. 7, for the approximation criterion. The exact finite-degree minimum
and rounding formula are derived here. -/
theorem roundedTaylor_best (b : ℓ²(ℕ, ℂ)) (n : ℕ) :
    (roundedTaylor b n).natDegree ≤ n ∧
    (∀ P : ℤ[X], P.natDegree ≤ n → ‖b - integerPolynomial (roundedTaylor b n)‖ ^ 2 ≤
      ‖b - integerPolynomial P‖ ^ 2) ∧
    ‖b - integerPolynomial (roundedTaylor b n)‖ ^ 2 =
      (∑ k ∈ range (n + 1), Metric.infDist (b k * (√(k + 1 : ℝ) : ℂ))
        (Set.range (fun m : ℤ ↦ (m : ℂ))) ^ 2 / (k + 1 : ℝ)) +
      ∑' j : ℕ, ‖b (j + (n + 1))‖ ^ 2 := by
  refine ⟨rounded_degree b n, ?_, ?_⟩
  · intro P deg; rw [error_split b _ (rounded_degree b n), error_split b P deg]
    apply add_le_add_left; apply sum_le_sum; intro k hk
    rw [rounded_coeff, ite_eq_left (by simpa using hk)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (nearest_le _ _) 2)
      (by positivity)
  · rw [error_split b _ (rounded_degree b n)]; congr 1; apply sum_congr rfl; intro k hk
    rw [rounded_coeff, ite_eq_left (by simpa using hk), integer_dist]

/-- **Integer approximation criterion in the Bergman space.** The infimum of the squared
Bergman distances from $f$ to integer polynomials is zero if and only if each ordinary
Taylor coefficient of $f$ lies in the copy of $\mathbb Z$ in $\mathbb C$.

Source: I. E. Pritsker, *An areal analog of Mahler's measure*, Illinois Journal of Mathematics
52 (2008), no. 2, 347–363, read in [arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1),
§4, Theorem 4.3, (4.2), p. 7, with proof in §6.4, p. 15. This is the $p=2$ case. -/
theorem iInf_integer_error_eq_zero_iff (b : ℓ²(ℕ, ℂ)) :
    (⨅ P : ℤ[X], ‖b - integerPolynomial P‖ ^ 2) = 0 ↔
      ∀ k : ℕ, ∃ m : ℤ, b k * (√(k + 1 : ℝ) : ℂ) = (m : ℂ) := by
  constructor
  · intro h k
    have lb : ‖taylor b k - nearest (taylor b k)‖ ^ 2 / (k + 1 : ℝ) ≤
        ⨅ P : ℤ[X], ‖b - integerPolynomial P‖ ^ 2 := by
      apply le_ciInf; intro P
      have e := (coord_sum (b - integerPolynomial P)).summable.le_tsum k (fun i _ ↦ sq_nonneg _)
      rw [(coord_sum _).tsum_eq, err_term] at e
      exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (nearest_le _ _) 2) (by positivity)) e
    rw [h] at lb; refine ⟨nearest (taylor b k), sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    have bound := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp lb
    nlinarith
  · intro z; have lower : BddBelow (Set.range fun P : ℤ[X] ↦ ‖b - integerPolynomial P‖ ^ 2) :=
      ⟨0, by rintro _ ⟨P, rfl⟩; exact sq_nonneg _⟩
    apply le_antisymm _ (le_ciInf fun P ↦ sq_nonneg _)
    have tail := (tendsto_sum_nat_add (fun k : ℕ ↦ ‖b k‖ ^ 2)).comp (tendsto_add_atTop_nat 1)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds tail
    intro n
    have form := (roundedTaylor_best b n).2.2
    have zz (k : ℕ) : Metric.infDist (taylor b k) lattice = 0 := by
      obtain ⟨m, hm⟩ := z k; exact Metric.infDist_zero_of_mem ⟨m, hm.symm⟩
    change _ = (∑ k ∈ range (n + 1), Metric.infDist (taylor b k) lattice ^ 2 /
      (k + 1 : ℝ)) + _ at form
    simp only [zz, zero_pow (by decide : 2 ≠ 0), zero_div, sum_const_zero, zero_add] at form
    exact (ciInf_le lower (roundedTaylor b n)).trans_eq form

end MathlibExt.Analysis.InnerProductSpace.BergmanSpace
