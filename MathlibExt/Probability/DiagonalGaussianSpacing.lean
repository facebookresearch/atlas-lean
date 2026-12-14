/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spacing of two independent diagonal Gaussian levels

We compute the gap from the ordered Hermitian eigenvalues, fold the law of the signed
difference, and then change to units of the mean spacing. The value of the density at zero
refers to its continuous representative on the closed half-line. The small-gap probability
is independent of the choice of density representative.
-/

open MeasureTheory Real Set Filter Matrix Polynomial
open scoped ENNReal NNReal Topology Asymptotics

namespace ProbabilityTheory.DiagonalGaussian

/-- **Spacing of the decoupled two-level matrix.** For the Hermitian matrix with real diagonal
entries $x,y$ and zero off-diagonal entries, the gap is its larger eigenvalue minus its smaller
one, counting multiplicities.

Sources:
- T. Tao, *Topics in Random Matrix Theory*, §2.6, p. 182 (not read; unverified).
- Mathlib, [`Matrix.IsHermitian.eigenvalues₀` and `eigenvalues₀_antitone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L59-L64),
  for the decreasing ordering. The two-level diagonal gap is defined here. -/
@[expose] public noncomputable def diagonalGap (x y : ℝ) : ℝ :=
  let H := diagonal (![(x : ℂ), (y : ℂ)])
  have hH : H.IsHermitian :=
    isHermitian_diagonal_iff.2 (fun i ↦ by fin_cases i <;> simp [IsSelfAdjoint])
  hH.eigenvalues₀ 0 - hH.eigenvalues₀ 1

/-- **Spacing equals the absolute difference of diagonal entries.** The gap between the ordered
Hermitian eigenvalues of $\mathrm{diag}(x,y)$ is $|x-y|$, including when $x=y$.

Sources:
- T. Tao, *Topics in Random Matrix Theory*, §2.6, p. 187 (not read; unverified).
- Mathlib, [`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L168-L172),
  for the multiset of eigenvalues. The two-entry absolute-difference formula is proved here. -/
public theorem diagonalGap_eq_abs_sub (x y : ℝ) : diagonalGap x y = |x - y| := by
  let H := diagonal (![(x : ℂ), (y : ℂ)])
  have hH : H.IsHermitian :=
    isHermitian_diagonal_iff.2 (fun i ↦ by fin_cases i <;> simp [IsSelfAdjoint])
  have hpoly : H.charpoly.roots = {(x : ℂ), (y : ℂ)} := by
    simp [H, charpoly_diagonal, Fin.prod_univ_two, roots_mul, X_sub_C_ne_zero]
  let l := hH.eigenvalues₀
  have hl : l 1 ≤ l 0 := hH.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)
  have hr := hH.roots_charpoly_eq_eigenvalues₀
  rw [hpoly] at hr
  have he : ({x, y} : Multiset ℝ) = {l 0, l 1} := by
    have h := congrArg (Multiset.map Complex.re) hr
    suffices ({x, y} : Multiset ℝ) = ↑[l 0, l (Fin.cast (by simp) (1 : Fin 2))] from this
    simpa [l, Fin.univ_val_map, List.ofFn_succ] using h
  have hp : [x, y].Perm [l 0, l 1] := Multiset.coe_eq_coe.mp he
  change l 0 - l 1 = |x - y|
  rcases List.perm_pair.mp hp with h | h <;> simp only [List.cons.injEq, and_true] at h
  · rw [h.1, h.2, abs_of_nonneg (sub_nonneg.mpr hl)]
  · rw [h.1, h.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]

private lemma fold_law {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).map abs = (volume.restrict (Ici (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (2 * gaussianPDFReal 0 v r)) := by
  let G := gaussianReal 0 v
  have : NullSingletonClass G := nullSingletonClass_gaussianReal hv
  ext s hs
  rw [Measure.map_apply (show Measurable (abs : ℝ → ℝ) by fun_prop) hs]
  let A := s ∩ Ici (0 : ℝ)
  let B := s ∩ Ioi (0 : ℝ)
  have hneg : G ((fun r : ℝ ↦ -r) ⁻¹' B) = G B := by
    rw [← Measure.map_apply measurable_neg (hs.inter measurableSet_Ioi)]
    simp [G, B, gaussianReal_map_neg]
  have hAB : G B = G A := measure_congr (Filter.EventuallyEqSet.inter (.refl _ _) Ioi_ae_eq_Ici)
  have hun : abs ⁻¹' s = A ∪ (fun r : ℝ ↦ -r) ⁻¹' B := by
    ext r; by_cases hr : 0 ≤ r
    · simp [A, B, abs_of_nonneg hr, hr, not_lt.mpr hr]
    · simp [A, B, abs_of_neg (lt_of_not_ge hr), hr, lt_of_not_ge hr]
  have hd : Disjoint A ((fun r : ℝ ↦ -r) ⁻¹' B) :=
    Set.disjoint_left.2 fun r ha hb ↦ (neg_pos.1 hb.2).not_ge ha.2
  change G (abs ⁻¹' s) = _
  rw [hun, measure_union hd ((hs.inter measurableSet_Ioi).preimage measurable_neg), hneg, hAB,
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  change G A + G A = ∫⁻ r in A, ENNReal.ofReal (2 * gaussianPDFReal 0 v r)
  rw [← two_mul, show G A = ∫⁻ r in A, gaussianPDF 0 v r from gaussianReal_apply 0 hv A]
  simp only [gaussianPDF_def, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [lintegral_const_mul _ (by fun_prop)]

private lemma transform_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) (f : ℝ → ℝ)
    (hf : ∀ r, 2 * gaussianPDFReal 0 v r = f r) :
    HasLaw (fun ω ↦ |X ω|) ((volume.restrict (Ici (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (f r))) P := by
  have h := (hasLaw_map (show Measurable (abs : ℝ → ℝ) by fun_prop).aemeasurable).comp hX
  rw [fold_law hv] at h
  simp_rw [hf] at h
  exact h

private lemma integral_radial {b : ℝ} (hb : 0 < b) :
    (∫ r : ℝ in Ioi 0, r * exp (-b * r ^ 2)) = (2 * b)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (by norm_num) (by norm_num) hb
  norm_num [Real.rpow_two, Real.rpow_neg_one] at h
  simpa only [neg_mul, _root_.mul_inv_rev, div_eq_mul_inv, one_mul] using h

/-- **Density of the unit-mean diagonal Gaussian gap.** Define $p(s)=(2/\pi)\exp(-s^2/\pi)$
for real $s$. Its restriction to $[0,\infty)$ is the density of the unit-mean gap of two
independent standard normal diagonal levels. The spacing law gives no mass to negative values.

Source: Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Folded Normal Distribution, The Half-Normal Distribution](https://www.randomservices.org/random/special/FoldedNormal.html#hlf),
for the half-normal family; the mean-spacing normalization is specialized here. -/
@[expose] public noncomputable def spacingDensity (s : ℝ) : ℝ := 2 / π * exp (-s ^ 2 / π)

private lemma raw_pdf (r : ℝ) : 2 * gaussianPDFReal 0 2 r = (sqrt π)⁻¹ * exp (-r ^ 2 / 4) := by
  simp only [gaussianPDFReal_def, NNReal.coe_ofNat, sub_zero]
  rw [show 2 * π * 2 = 4 * π by ring, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num; ring

private lemma scaled_pdf (r : ℝ) : 2 * gaussianPDFReal 0 (π / 2).toNNReal r = spacingDensity r := by
  simp only [spacingDensity, gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity : 0 ≤ π / 2),
    sub_zero]
  rw [show 2 * π * (π / 2) = π ^ 2 by ring, sqrt_sq pi_pos.le, show 2 * (π / 2) = π by ring]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private lemma integral_half_law {F : Ω → ℝ} {f : ℝ → ℝ} (hm : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (h : HasLaw F ((volume.restrict (Ici (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (f r))) P) :
    (∫ ω, F ω ∂P) = ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [h.integral_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), integral_Ici_eq_integral_Ioi]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_comm]

private lemma pdf_mass {F : Ω → ℝ}
    (h : HasLaw F ((volume.restrict (Ici (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (spacingDensity r))) P) {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (F ⁻¹' s) = ∫ r in s ∩ Ici 0, spacingDensity r := by
  have hn (r : ℝ) : 0 ≤ spacingDensity r := by unfold spacingDensity; positivity
  change P.real {ω | F ω ∈ s} = _
  rw [h.measureReal_eq (p := fun x ↦ x ∈ s) hs, Set.ofPred_mem_eq,
    withDensity_real_apply_eq_integral (by unfold spacingDensity; fun_prop)
      (.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top) hs.nullMeasurableSet,
    Measure.restrict_restrict hs]
  simp only [ENNReal.toReal_ofReal (hn _)]

private lemma small_gap {F : Ω → ℝ}
    (h : HasLaw F ((volume.restrict (Ici (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (spacingDensity r))) P) :
    (fun ε : ℝ ↦ P.real {ω | F ω ≤ ε} - 2 / π * ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
  apply Asymptotics.IsBigO.of_bound (2 / π ^ 2)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have heq : P.real {ω | F ω ≤ ε} = ∫ r in (0 : ℝ)..ε, spacingDensity r := by
    have hset : Iic ε ∩ Ici (0 : ℝ) = Icc 0 ε := by ext; simp [and_comm]
    rw [intervalIntegral.integral_of_le he.le, ← integral_Icc_eq_integral_Ioc, ← hset]
    exact pdf_mass h measurableSet_Iic
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos he 3)]
  have hc : Continuous spacingDensity := by unfold spacingDensity; fun_prop
  have hdef : (∫ r in (0 : ℝ)..ε, spacingDensity r) - 2 / π * ε =
      ∫ r in (0 : ℝ)..ε, spacingDensity r - 2 / π := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const]; simp [mul_comm]
  rw [hdef]
  have hpoint (r : ℝ) (hr : r ∈ Icc 0 ε) : ‖spacingDensity r - 2 / π‖ ≤ (2 / π ^ 2) * ε ^ 2 := by
    have h₁ : exp (-r ^ 2 / π) ≤ 1 := exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg r)) pi_pos.le)
    have h₂ := add_one_le_exp (-r ^ 2 / π)
    have h₃ := pow_le_pow_left₀ hr.1 hr.2 2
    have hk : 0 ≤ 2 / π := by positivity
    rw [Real.norm_eq_abs, spacingDensity, abs_of_nonpos
      (sub_nonpos.2 (mul_le_of_le_one_right hk h₁)), neg_sub]
    calc
      _ = (2 / π) * (1 - exp (-r ^ 2 / π)) := by ring
      _ ≤ (2 / π) * (r ^ 2 / π) :=
        mul_le_mul_of_nonneg_left (by rw [neg_div] at h₂ ⊢; linarith only [h₂]) hk
      _ = (2 / π ^ 2) * r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
    (C := (2 / π ^ 2) * ε ^ 2) (fun r hr ↦ hpoint r (uIcc_of_le he.le ▸ uIoc_subset_uIcc hr))
  simpa [Real.norm_eq_abs, abs_of_pos he, pow_succ, mul_assoc] using hh

/-- **Distribution and mean of the unscaled diagonal gap.** For independent standard normal
entries $X,Y$, the signed difference has law $N(0,2)$ and the ordered eigenvalue gap $D$ has
density $e^{-r^2/4}/\sqrt\pi$ on $[0,\infty)$. Its mean is
$\pi^{-1/2}\int_0^\infty r e^{-r^2/4}\,dr=2/\sqrt\pi$.

Sources:
- T. Tao, *Topics in Random Matrix Theory*, §2.6, p. 182 (not read; unverified).
- Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
  [The Half-Normal Distribution, Distribution Functions and Moments](https://www.randomservices.org/random/special/FoldedNormal.html#hlf),
  for the half-normal density and first moment. The Gaussian difference law and diagonal-gap
  specialization are derived here from the stated independence and standard-normal hypotheses. -/
public theorem diagonalGap_law (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hi : IndepFun X Y P) :
    let D := fun ω ↦ diagonalGap (X ω) (Y ω)
    let m := ∫ ω, D ω ∂P
    HasLaw (X - Y) (gaussianReal 0 2) P ∧
      HasLaw D ((volume.restrict (Ici (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal ((sqrt π)⁻¹ * exp (-r ^ 2 / 4)))) P ∧
      m = (sqrt π)⁻¹ * (∫ r : ℝ in Ioi 0, r * exp (-r ^ 2 / 4)) ∧ m = 2 / sqrt π := by
  intro D m
  have hdiff : HasLaw (X - Y) (gaussianReal 0 2) P := by
    refine ⟨hX.aemeasurable.sub hY.aemeasurable, ?_⟩
    simpa only [sub_eq_add_neg, neg_zero, add_zero, one_add_one_eq_two] using
      gaussianReal_add_gaussianReal_of_indepFun hi.neg_right hX (gaussianReal_neg hY)
  have he (ω) : D ω = |X ω - Y ω| := diagonalGap_eq_abs_sub ..
  have hD := (transform_pdf (v := 2) (by norm_num) hdiff _ raw_pdf).congr
    (.of_forall he)
  have hm₁ : m = (sqrt π)⁻¹ * (∫ r : ℝ in Ioi 0, r * exp (-r ^ 2 / 4)) := by
    calc m = ∫ r in Ioi (0 : ℝ), r * ((sqrt π)⁻¹ * exp (-r ^ 2 / 4)) :=
            integral_half_law (by fun_prop) (fun t ↦ by positivity) hD
         _ = _ := by rw [← integral_const_mul]; congr 1; funext t; ring
  have hm : m = 2 / sqrt π := by
    rw [hm₁]
    have hh := integral_radial (b := 1 / 4) (by norm_num)
    simp_rw [show ∀ r : ℝ, -(1 / 4) * r ^ 2 = -r ^ 2 / 4 from fun r ↦ by ring] at hh
    rw [hh]; ring
  exact ⟨hdiff, hD, hm₁, hm⟩

/-- **Unit-mean diagonal spacing and absence of level repulsion.** For independent standard
normal diagonal entries, the gap $D$ divided by its mean is $S=(\sqrt\pi/2)D$. Its density
$p(s)=(2/\pi)e^{-s^2/\pi}$ on $[0,\infty)$ integrates to one and has first moment one. In
particular $E[S]=1$, $p(0)=2/\pi>0$, and the small-gap probability is
$\Pr(S\le\varepsilon)=(2/\pi)\varepsilon+O(\varepsilon^3)$ as $\varepsilon\downarrow0$.

Source: Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*,
[The Half-Normal Distribution, Distribution Functions and Moments](https://www.randomservices.org/random/special/FoldedNormal.html#hlf),
for the half-normal family; the normalization and the cubic error for the diagonal matrix are
derived here. -/
public theorem normalizedGap_law (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hi : IndepFun X Y P) :
    let D := fun ω ↦ diagonalGap (X ω) (Y ω)
    let m := ∫ ω, D ω ∂P
    let S := fun ω ↦ D ω / m
    (∀ ω, S ω = (sqrt π / 2) * D ω) ∧ HasLaw S ((volume.restrict (Ici (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (spacingDensity r))) P ∧
    (∫ s in Ioi (0 : ℝ), spacingDensity s) = 1 ∧ (∫ s in Ioi (0 : ℝ), s * spacingDensity s) = 1 ∧
    (∫ ω, S ω ∂P) = 1 ∧ spacingDensity 0 = 2 / π ∧ 0 < spacingDensity 0 ∧
    (fun ε : ℝ ↦ P.real {ω | S ω ≤ ε} - 2 / π * ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
  intro D m S
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨hdiff, _, _, hm⟩ := diagonalGap_law hX hY hi
  change m = 2 / sqrt π at hm
  have he (ω) : D ω = |X ω - Y ω| := diagonalGap_eq_abs_sub ..
  have hS (ω) : S ω = sqrt π / 2 * D ω := by dsimp only [S]; rw [hm]; field_simp
  have hscale := gaussianReal_const_mul hdiff (sqrt π / 2)
  have hv : NNReal.mk ((sqrt π / 2) ^ 2) (sq_nonneg _) * (2 : ℝ≥0) = (π / 2).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity),
      div_pow, Real.sq_sqrt pi_pos.le]; ring
  rw [mul_zero, hv] at hscale
  have hSlaw : HasLaw S ((volume.restrict (Ici (0 : ℝ))).withDensity
      (fun r ↦ ENNReal.ofReal (spacingDensity r))) P := by
    have hvpos : 0 < (π / 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
    apply (transform_pdf hvpos.ne' hscale _ scaled_pdf).congr
    filter_upwards with ω
    change S ω = |sqrt π / 2 * (X ω - Y ω)|
    rw [hS, he, abs_mul, abs_of_pos (by positivity : 0 < sqrt π / 2)]
  have hmS : (∫ ω, S ω ∂P) = 1 := by
    simp_rw [hS]; rw [integral_const_mul, show (∫ ω, D ω ∂P) = 2 / sqrt π from hm]; field_simp
  have hmS₂ := integral_half_law (f := spacingDensity) (by unfold spacingDensity; fun_prop)
    (fun r ↦ by unfold spacingDensity; positivity) hSlaw
  have hmass := pdf_mass hSlaw MeasurableSet.univ
  have h0 : spacingDensity 0 = 2 / π := by simp [spacingDensity]
  exact ⟨hS, hSlaw, by simpa [integral_Ici_eq_integral_Ioi] using hmass.symm,
    hmS₂.symm.trans hmS, hmS, h0, h0 ▸ div_pos (by norm_num) pi_pos, small_gap hSlaw⟩

end ProbabilityTheory.DiagonalGaussian
