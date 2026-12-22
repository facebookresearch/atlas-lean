/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Nets and the operator norm of a centered Bernoulli matrix

* `exists_net`: a volumetric `ε`-net inside a bounded subset of a subspace.
* `bernProb_opNorm_le`: Lemma 3.4 of the paper for Bernoulli entries: with probability at least
  `1 - 2⁻ⁿ` the centered `m × n` Bernoulli matrix (`m ≤ n`) has operator norm at most `C √n`.
  Proof: `1/4`-nets of both spheres (`exists_net`), Hoeffding's bound for each bilinear form
  `⟨(B - pJ) x, y⟩` (Hoeffding's lemma from `Mathlib.Probability.Moments.SubGaussian`, applied
  to the two-point law, and `wExp_prod`), and a union bound.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset Matrix MeasureTheory Metric ProbabilityTheory Real

/-! ### Volumetric nets -/

/-- **Volumetric bound for separated sets.** In a finite-dimensional real normed space, for
`R ≥ 0` and `ε > 0`, a finite set of points of norm at most `R` that are pairwise more than `ε`
apart has at most `(1 + 2R/ε)^dim` elements. -/
theorem card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Finset E} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (hF : ∀ y ∈ F, ‖y‖ ≤ R) (hsep : ∀ y ∈ F, ∀ z ∈ F, y ≠ z → ε < ‖y - z‖) :
    (F.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : ProperSpace E := FiniteDimensional.proper_real E
  set μ : Measure E := Measure.addHaar
  set d := Module.finrank ℝ E
  have hε2 : 0 < ε / 2 := by positivity
  have hdisj : (F : Set E).PairwiseDisjoint (fun y => ball y (ε / 2)) := by
    intro y hy z hz hyz
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := hsep y hy z hz hyz
    linarith
  have hsub : (⋃ y ∈ F, ball y (ε / 2)) ⊆ ball (0 : E) (R + ε / 2) := by
    intro w hw
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hw
    obtain ⟨y, hy, hw⟩ := hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ < ε / 2 + R := by linarith [hF y hy]
      _ = R + ε / 2 := by ring
  have hmeas : μ (⋃ y ∈ F, ball y (ε / 2)) = ∑ y ∈ F, μ (ball y (ε / 2)) :=
    measure_biUnion_finset hdisj (fun y _ => measurableSet_ball)
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas] at hle
  simp only [Measure.addHaar_ball_of_pos μ _ hε2,
    Measure.addHaar_ball_of_pos μ _ (by positivity : 0 < R + ε / 2), Finset.sum_const,
    nsmul_eq_mul] at hle
  have hc0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hctop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hc0 hctop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpow : 0 < (ε / 2) ^ d := by positivity
  have : (1 + 2 * R / ε) ^ d = (R + ε / 2) ^ d / (ε / 2) ^ d := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [this, le_div_iff₀ hpow]
  exact hle

/-- **Volumetric net.** For `R ≥ 0` and `ε > 0`, a subset `S` of a subspace `V` of `ℝⁿ` with
all norms at most `R` has an `ε`-net `F ⊆ S` with at most `(1 + 2R/ε)^dim V` points. -/
theorem exists_net {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSV : S ⊆ V) {R ε : ℝ} (hR : 0 ≤ R)
    (hSR : ∀ x ∈ S, ‖x‖ ≤ R) (hε : 0 < ε) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin n)), (F : Set _) ⊆ S ∧
      (F.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ V ∧
      ∀ x ∈ S, ∃ y ∈ F, ‖x - y‖ ≤ ε := by
  classical
  set B : ℝ := (1 + 2 * R / ε) ^ Module.finrank ℝ V
  -- `P k`: there is an `ε`-separated subset of `S` with `k` points.
  let P : ℕ → Prop := fun k => ∃ F : Finset (EuclideanSpace ℝ (Fin n)), (F : Set _) ⊆ S ∧
    (∀ y ∈ F, ∀ z ∈ F, y ≠ z → ε < ‖y - z‖) ∧ F.card = k
  have hbound : ∀ k, P k → (k : ℝ) ≤ B := by
    rintro k ⟨F, hFS, hsep, rfl⟩
    have hFV : ∀ y ∈ F, y ∈ V := fun y hy => hSV (hFS hy)
    let G : Finset V := F.subtype (· ∈ V)
    have hG : G.card = F.card := by
      simp only [G, Finset.card_subtype]
      exact congrArg Finset.card (Finset.filter_true_of_mem hFV)
    rw [← hG]
    refine card_le_of_separated hR hε (fun y hy => ?_) (fun y hy z hz hyz => ?_)
    · rw [Finset.mem_subtype] at hy
      simpa using hSR _ (hFS hy)
    · rw [Finset.mem_subtype] at hy hz
      have : (y : EuclideanSpace ℝ (Fin n)) ≠ z := fun h => hyz (Subtype.ext h)
      simpa using hsep _ hy _ hz this
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  -- A separated subset of maximal size is an `ε`-net.
  set k := Nat.findGreatest P ⌊B⌋₊
  obtain ⟨F, hFS, hsep, hcard⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨F, hFS, hcard ▸ hbound k ⟨F, hFS, hsep, hcard⟩, fun x hx => ?_⟩
  by_contra hfar
  push Not at hfar
  have hxF : x ∉ F := fun h => by
    have := hfar x h
    rw [sub_self, norm_zero] at this
    linarith
  have hPk : P (k + 1) := by
    refine ⟨insert x F, ?_, ?_, by rw [Finset.card_insert_of_notMem hxF, hcard]⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset hx hFS
    · intro y hy z hz hyz
      rw [Finset.mem_insert] at hy hz
      rcases hy with rfl | hy <;> rcases hz with rfl | hz
      · exact absurd rfl hyz
      · exact hfar z hz
      · rw [norm_sub_rev]; exact hfar y hy
      · exact hsep y hy z hz hyz
  have h1 : k + 1 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hbound _ hPk)
  have h2 := Nat.le_findGreatest h1 hPk
  omega

/-! ### Hoeffding's bound for Bernoulli sums -/

/-- **Hoeffding's lemma for the centered two-point law**: for `p ∈ [0, 1]` and real `s`,
`p e^{s(1-p)} + (1-p) e^{-sp} ≤ e^{s²/8}`. -/
private theorem two_point_mgf_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s : ℝ) :
    p * exp (s * (1 - p)) + (1 - p) * exp (s * (0 - p)) ≤ exp (s ^ 2 / 8) := by
  set μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac (1 - p) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-p)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp₀ (by linarith)]
    simp
  have hmeas : MeasurableSet {x : ℝ | id x ∈ Set.Icc (-p) (1 - p)} := measurableSet_Icc
  have hb : ∀ᵐ x ∂μ, id x ∈ Set.Icc (-p) (1 - p) := by
    simp only [μ, ae_add_measure_iff]
    constructor
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff hmeas]
      simp only [id, Set.mem_Icc]; constructor <;> linarith
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_iff hmeas]
      simp only [id, Set.mem_Icc]; constructor <;> linarith
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = p * f (1 - p) + (1 - p) * f (-p) := by
    intro f
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (by linarith)]
    · simp [smul_eq_mul]
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hc : μ[id] = 0 := by rw [hint]; simp; ring
  have h :=
    (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id) aemeasurable_id hb hc).mgf_le s
  rw [mgf, hint] at h
  calc p * exp (s * (1 - p)) + (1 - p) * exp (s * (0 - p))
      = p * exp (s * id (1 - p)) + (1 - p) * exp (s * id (-p)) := by simp
    _ ≤ _ := h
    _ = exp (s ^ 2 / 8) := by
      congr 1
      push_cast
      rw [show 1 - p - -p = (1 : ℝ) by ring]; norm_num; ring

/-- **Hoeffding's inequality** for a weighted sum of centered Bernoulli(`p`) variables with
`∑ cᵢ² ≤ 1`: the sum exceeds `t > 0` with probability at most `e^{-2t²}`. -/
private theorem bernProb_sum_ge_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) (c : ι → ℝ) (hc : ∑ i, c i ^ 2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    bernProb p {v : ι → Bool | t ≤ ∑ i, c i * ((if v i then 1 else 0) - p)} ≤
      exp (-(2 * t ^ 2)) := by
  set l := 4 * t with hl
  have hl0 : 0 < l := by positivity
  have hset : {v : ι → Bool | t ≤ ∑ i, c i * ((if v i then 1 else 0) - p)} =
      {v | exp (l * t) ≤ exp (l * ∑ i, c i * ((if v i then 1 else 0) - p))} := by
    ext v; simp only [Set.mem_ofPred_eq, exp_le_exp, mul_le_mul_iff_right₀ hl0]
  rw [hset]
  refine (wProb_le_wExp_div (isCoinVec_const hp₀ hp₁) (fun v => (exp_pos _).le)
    (exp_pos _)).trans ?_
  set g : ι → Bool → ℝ := fun i b => exp (l * (c i * ((if b then 1 else 0) - p))) with hg
  have hprod : (fun v : ι → Bool => exp (l * ∑ i, c i * ((if v i then 1 else 0) - p))) =
      fun v => ∏ i, g i (v i) := by
    funext v; rw [Finset.mul_sum, exp_sum]
  rw [hprod, wExp_prod]
  simp only [hg, ite_true, Bool.false_eq_true, ite_false]
  have hfac : ∏ i, (p * exp (l * (c i * (1 - p))) + (1 - p) * exp (l * (c i * (0 - p)))) ≤
      ∏ i, exp ((l * c i) ^ 2 / 8) := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
    have h := two_point_mgf_le hp₀ hp₁ (l * c i)
    rwa [show l * c i * (1 - p) = l * (c i * (1 - p)) by ring,
      show l * c i * (0 - p) = l * (c i * (0 - p)) by ring] at h
  rw [← exp_sum] at hfac
  have hsum : ∑ i, (l * c i) ^ 2 / 8 ≤ l ^ 2 / 8 := by
    have : ∑ i, (l * c i) ^ 2 / 8 = l ^ 2 / 8 * ∑ i, c i ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [this]; nlinarith [sq_nonneg l]
  rw [div_le_iff₀ (exp_pos _), ← exp_add]
  calc _ ≤ exp (∑ i, (l * c i) ^ 2 / 8) := hfac
    _ ≤ exp (l ^ 2 / 8) := exp_le_exp.2 hsum
    _ = exp (-(2 * t ^ 2) + l * t) := by congr 1; rw [hl]; ring

/-! ### The operator norm through nets -/

/-- **Operator norm from `1/4`-nets of both spheres.** Let `f : E →ₗ[ℝ] F` be a linear map
between real inner product spaces with `E` finite-dimensional, and let `t ≥ 0`. If every unit
vector of `E` is within `1/4` of a point of `Nx`, every unit vector of `F` is within `1/4` of a
point of `Ny`, and `⟨y', f x'⟩ < t` for all `x' ∈ Nx`, `y' ∈ Ny`, then `‖f x‖ ≤ (16/9) t ‖x‖`
for every `x`. -/
theorem norm_apply_le_of_nets {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗ[ℝ] F) {Nx : Finset E} {Ny : Finset F}
    (hNx : ∀ x, ‖x‖ = 1 → ∃ x' ∈ Nx, ‖x - x'‖ ≤ 1 / 4)
    (hNy : ∀ y, ‖y‖ = 1 → ∃ y' ∈ Ny, ‖y - y'‖ ≤ 1 / 4) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x' ∈ Nx, ∀ y' ∈ Ny, inner ℝ y' (f x') < t) (x : E) :
    ‖f x‖ ≤ 16 / 9 * t * ‖x‖ := by
  set T : E →L[ℝ] F := LinearMap.toContinuousLinearMap f
  have hT : ∀ x, T x = f x := fun x => rfl
  -- Net points: `‖f x'‖ ≤ (4/3) t`.
  have h1 : ∀ x' ∈ Nx, ‖T x'‖ ≤ 4 / 3 * t := by
    intro x' hx'
    by_cases h0 : T x' = 0
    · rw [h0, norm_zero]; positivity
    set u := ‖T x'‖
    have hu : 0 < u := norm_pos_iff.2 h0
    set y : F := u⁻¹ • T x'
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu.ne']
    obtain ⟨y', hy', hyy'⟩ := hNy y hy
    have hin : inner ℝ y (T x') = u := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      change u⁻¹ * u ^ 2 = u
      field_simp
    have hsplit : inner ℝ y (T x') = inner ℝ y' (T x') + inner ℝ (y - y') (T x') := by
      rw [inner_sub_left]; ring
    have hcs : inner ℝ (y - y') (T x') ≤ 1 / 4 * u :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hyy' (norm_nonneg _))
    have := h x' hx' y' hy'
    rw [← hT] at this
    linarith
  -- Unit vectors: `‖f x‖ ≤ (4/3) t + ‖T‖/4`.
  have h2 : ∀ x : E, ‖x‖ = 1 → ‖T x‖ ≤ 4 / 3 * t + ‖T‖ / 4 := by
    intro x hx
    obtain ⟨x', hx', hxx'⟩ := hNx x hx
    calc ‖T x‖ = ‖T x' + T (x - x')‖ := by rw [map_sub, add_sub_cancel]
      _ ≤ ‖T x'‖ + ‖T (x - x')‖ := norm_add_le _ _
      _ ≤ 4 / 3 * t + ‖T‖ * (1 / 4) :=
        add_le_add (h1 x' hx') ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hxx' (norm_nonneg _)))
      _ = 4 / 3 * t + ‖T‖ / 4 := by ring
  have h3 : ∀ x : E, ‖T x‖ ≤ (4 / 3 * t + ‖T‖ / 4) * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    have := h2 _ hu
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hxn] at this
    linarith
  have h4 : ‖T‖ ≤ 4 / 3 * t + ‖T‖ / 4 :=
    T.opNorm_le_bound (by positivity) h3
  calc ‖f x‖ = ‖T x‖ := rfl
    _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ 16 / 9 * t * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- The bilinear form of the centered Bernoulli matrix as a sum over entries. -/
private theorem inner_toEuclideanLin_shifted {m n : ℕ} (p : ℝ) (b : Fin m × Fin n → Bool)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ y ((boolMat b - constMat p).toEuclideanLin x) =
      ∑ ij : Fin m × Fin n, (y ij.1 * x ij.2) * ((if b ij then 1 else 0) - p) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, boolMat,
    constMat, Fintype.sum_prod_type]
  simp only [Matrix.sub_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `∑ᵢⱼ (yᵢ xⱼ)² = ‖y‖² ‖x‖²`. -/
private theorem sum_sq_mul_eq {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ∑ ij : Fin m × Fin n, (y ij.1 * x ij.2) ^ 2 = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_pow]

/-- A `1/4`-net of the unit sphere of `ℝⁿ` with at most `9ⁿ` points. -/
theorem exists_quarter_net_sphere (n : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)), (∀ x ∈ N, ‖x‖ = 1) ∧ (N.card : ℝ) ≤ 9 ^ n ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4 := by
  obtain ⟨N, hNS, hcard, hnet⟩ := exists_net (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (S := {x | ‖x‖ = 1}) (fun _ _ => Submodule.mem_top) zero_le_one
    (fun x hx => le_of_eq hx) (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨N, fun x hx => hNS hx, ?_, fun x hx => hnet x hx⟩
  rw [finrank_top, finrank_euclideanSpace_fin] at hcard
  convert hcard using 2
  norm_num

/-- **Lemma 3.4 of the paper** (operator norm of the centered Bernoulli matrix). For
`p ∈ (0, 1/2]` there is `C > 0` such that for `m ≤ n` with `n ≥ 1`, with probability at least
`1 - 2⁻ⁿ` the `m × n` matrix `B - p J`, `B` with i.i.d. Bernoulli(`p`) entries, has operator norm
at most `C √n`. -/
theorem bernProb_opNorm_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, m ≤ n → 1 ≤ n →
      1 - (1 / 2) ^ n ≤ bernProb p {b : Fin m × Fin n → Bool |
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖(boolMat b - constMat p).toEuclideanLin x‖ ≤ C * Real.sqrt n * ‖x‖} := by
  refine ⟨4, by norm_num, fun m n hmn hn => ?_⟩
  have hp1 : p ≤ 1 := by linarith
  have hq := isCoinVec_const (ι := Fin m × Fin n) hp₀.le hp1
  obtain ⟨Nx, hNx1, hNxc, hNx⟩ := exists_quarter_net_sphere n
  obtain ⟨Ny, hNy1, hNyc, hNy⟩ := exists_quarter_net_sphere m
  set t := 2 * Real.sqrt n
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have ht : 0 < t := by positivity
  -- The bad event: some pair of net points has a large bilinear form.
  set Bad : Set (Fin m × Fin n → Bool) := ⋃ q ∈ Nx ×ˢ Ny,
    {v | t ≤ ∑ ij : Fin m × Fin n, (q.2 ij.1 * q.1 ij.2) * ((if v ij then 1 else 0) - p)}
  have hgood : Badᶜ ⊆ {b : Fin m × Fin n → Bool | ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(boolMat b - constMat p).toEuclideanLin x‖ ≤ 4 * Real.sqrt n * ‖x‖} := by
    intro v hv x
    have hlt : ∀ x' ∈ Nx, ∀ y' ∈ Ny,
        inner ℝ y' ((boolMat v - constMat p).toEuclideanLin x') < t := by
      intro x' hx' y' hy'
      rw [inner_toEuclideanLin_shifted]
      by_contra hcon
      push Not at hcon
      exact hv (Set.mem_biUnion (x := (x', y')) (Finset.mem_product.2 ⟨hx', hy'⟩) hcon)
    refine (norm_apply_le_of_nets _ hNx hNy ht.le hlt x).trans ?_
    have : 16 / 9 * t ≤ 4 * Real.sqrt n := by simp only [t]; nlinarith
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  -- Union bound.
  have hbad : bernProb p Bad ≤ ((Nx ×ˢ Ny).card : ℝ) * exp (-(2 * t ^ 2)) := by
    refine (wProb_biUnion_le hq _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq' => ?_
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hq'
    refine bernProb_sum_ge_le hp₀.le hp1 _ ?_ ht
    rw [sum_sq_mul_eq, hNx1 _ hx, hNy1 _ hy]
    norm_num
  have hcard : ((Nx ×ˢ Ny).card : ℝ) ≤ 81 ^ n := by
    rw [Finset.card_product, Nat.cast_mul]
    calc (Nx.card : ℝ) * Ny.card ≤ 9 ^ n * 9 ^ m :=
          mul_le_mul hNxc hNyc (by positivity) (by positivity)
      _ ≤ 9 ^ n * 9 ^ n := by gcongr; norm_num
      _ = 81 ^ n := by rw [← mul_pow]; norm_num
  have hexp : exp (-(2 * t ^ 2)) = exp (-8) ^ n := by
    rw [← exp_nat_mul]; congr 1
    simp only [t, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have he8 : 162 ≤ exp 8 := by
    have h4 : 13 ≤ exp 4 := by
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have : exp 8 = exp 4 * exp 4 := by rw [← exp_add]; norm_num
    rw [this]; nlinarith
  have hbase : 81 * exp (-8) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; linarith
  have hfinal : bernProb p Bad ≤ (1 / 2) ^ n :=
    calc bernProb p Bad ≤ 81 ^ n * exp (-8) ^ n := by
          rw [← hexp]; exact hbad.trans (mul_le_mul_of_nonneg_right hcard (exp_pos _).le)
      _ = (81 * exp (-8)) ^ n := by rw [mul_pow]
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) hbase n
  calc 1 - (1 / 2) ^ n ≤ 1 - bernProb p Bad := by linarith
    _ = bernProb p Badᶜ := (wProb_compl _).symm
    _ ≤ _ := wProb_mono hq hgood

end MathlibExt.Probability.RandomBernoulliMatrices
