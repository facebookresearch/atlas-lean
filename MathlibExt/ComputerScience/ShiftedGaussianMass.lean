/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.DiscreteGaussian
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Shifted lattice Gaussian mass

## Main results

* `Cslib.Crypto.DiscreteGaussian.shiftedGaussianMass_le`: for a discrete subgroup of a
  finite-dimensional real inner-product space and positive width, the Gaussian mass is
  maximized at the origin. The proof uses Gaussian autocorrelation in the real span of
  the lattice and orthogonal projection for centers outside that span.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007.
-/

/-
The real-span lattice construction in
`Cslib.Crypto.DiscreteGaussian.shiftedGaussianMass_le` is adapted from
`Mathlib/Algebra/Module/ZLattice/Summable.lean` in leanprover-community/mathlib4,
at commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under the Apache License, Version 2.0. Authors: Andrew Yang.
The construction is used with orthogonal projection to compare Gaussian masses.
-/

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

private noncomputable def periodize {E : Type*} [AddCommGroup E] (L : Submodule ℤ E)
    (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ := ∑' z : L, f (x + z)

private lemma periodize_add {E : Type*} [AddCommGroup E] (L : Submodule ℤ E)
    (f : E → ℝ≥0∞) (x : E) (z : L) : periodize L f (x + z) = periodize L f x := by
  simpa only [periodize, Equiv.coe_addLeft, Submodule.coe_add, add_assoc] using
    (Equiv.addLeft z).tsum_eq (fun w : L => f (x + w))

private lemma periodize_measurable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [Countable L]
    (f : E → ℝ≥0∞) (hf : Measurable f) : Measurable (periodize L f) := by
  exact Measurable.tsum fun z => hf.comp (measurable_id.add measurable_const)

private lemma periodize_mul_integral {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (L : Submodule ℤ E) [Countable L] (F : Set E)
    (hF : IsAddFundamentalDomain L F volume) (f g : E → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (hgp : ∀ (z : L) (x : E), g (x + z) = g x) :
    (∫⁻ x in F, periodize L f x * g x) = ∫⁻ x, f x * g x := by
  have : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)
  calc
    (∫⁻ x in F, periodize L f x * g x) =
        ∫⁻ x in F, ∑' z : L, f (x + z) * g (x + z) := by
      apply lintegral_congr
      intro x
      simp only [periodize, ENNReal.tsum_mul_right, hgp]
    _ = ∑' z : L, ∫⁻ x in F, f (x + z) * g (x + z) :=
      lintegral_tsum fun z => ((hf.mul hg).comp
        (measurable_id.add measurable_const)).aemeasurable
    _ = ∫⁻ x, f x * g x := by
      simpa only [Submodule.vadd_def, vadd_eq_add, add_comm] using
        (hF.lintegral_eq_tsum'' (fun x => f x * g x)).symm

private lemma periodize_sub {E : Type*} [AddCommGroup E] (L : Submodule ℤ E)
    (f : E → ℝ≥0∞) (x c : E) :
    periodize L (fun y => f (y - c)) x = periodize L f (x - c) := by
  apply tsum_congr
  intro z
  abel_nf

private lemma autocorrelation {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (L : Submodule ℤ E) [Countable L] (F : Set E)
    (hF : IsAddFundamentalDomain L F volume) (f : E → ℝ≥0∞)
    (hf : Measurable f) (c : E) :
    (∫⁻ x in F, periodize L f x * periodize L f (x - c)) =
      ∑' z : L, ∫⁻ x, f x * f (x + z - c) := by
  rw [periodize_mul_integral L F hF f (fun x => periodize L f (x - c)) hf]
  · simp only [periodize, ← sub_add_eq_add_sub]
    simp_rw [← ENNReal.tsum_mul_left]
    exact lintegral_tsum fun (z : L) => (hf.mul (hf.comp
      ((measurable_id.sub measurable_const).add measurable_const))).aemeasurable
  · exact (periodize_measurable L f hf).comp (measurable_id.sub measurable_const)
  · intro z x
    simpa only [sub_add_eq_add_sub] using periodize_add L f (x - c) z

private lemma square_translate {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (L : Submodule ℤ E) [Countable L] (F : Set E)
    (hF : IsAddFundamentalDomain L F volume) (f : E → ℝ≥0∞)
    (hf : Measurable f) (c : E) :
    (∫⁻ x in F, periodize L f (x - c) * periodize L f (x - c)) =
      ∫⁻ x in F, periodize L f x * periodize L f x := by
  have hpm := periodize_measurable L f hf
  calc
    (∫⁻ x in F, periodize L f (x - c) * periodize L f (x - c)) =
        ∫⁻ x, f (x - c) * periodize L f (x - c) := by
      simp_rw [← periodize_sub L f]
      apply periodize_mul_integral L F hF _ _
      · exact hf.comp (measurable_id.sub measurable_const)
      · exact periodize_measurable L _ (hf.comp (measurable_id.sub measurable_const))
      · intro z x
        exact periodize_add L _ x z
    _ = ∫⁻ x, f x * periodize L f x := by
      simpa only [sub_eq_add_neg] using
        lintegral_add_right_eq_self (fun x => f x * periodize L f x) (-c)
    _ = ∫⁻ x in F, periodize L f x * periodize L f x :=
      (periodize_mul_integral L F hF f _ hf hpm (fun z x => periodize_add L f x z)).symm

private noncomputable def kernel {E : Type*} [NormedAddCommGroup E]
    (a : ℝ) (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a * ‖x‖ ^ 2))

private lemma kernel_measurable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (a : ℝ) : Measurable (kernel (E := E) a) := by
  unfold kernel
  fun_prop

private lemma kernel_product {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ℝ) (x y : E) :
    kernel a x * kernel a (x + y) =
      kernel (a / 2) y * kernel (2 * a) (x + (1 / 2 : ℝ) • y) := by
  have hn : ‖x‖ ^ 2 + ‖x + y‖ ^ 2 =
      2 * ‖x + (1 / 2 : ℝ) • y‖ ^ 2 + ‖y‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul]
    norm_num
    ring
  simp only [kernel, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  calc
    -a * ‖x‖ ^ 2 + -a * ‖x + y‖ ^ 2 = -a * (‖x‖ ^ 2 + ‖x + y‖ ^ 2) := by ring
    _ = -a * (2 * ‖x + (1 / 2 : ℝ) • y‖ ^ 2 + ‖y‖ ^ 2 / 2) := by rw [hn]
    _ = -(a / 2) * ‖y‖ ^ 2 + -(2 * a) * ‖x + (1 / 2 : ℝ) • y‖ ^ 2 := by ring

private lemma kernel_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : ℝ) (ha : 0 < a) :
    (∫⁻ x : E, kernel a x) =
      ENNReal.ofReal ((Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hi : Integrable (fun x : E => Real.exp (-a * ‖x‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := E) (b := (a : ℂ)) (by simpa using ha) 0 0).norm
    simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg,
      Complex.norm_exp, Complex.ofReal_re] using h
  simp only [kernel]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]

private lemma kernel_convolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a : ℝ) (ha : 0 < a) (y : E) :
    (∫⁻ x : E, kernel a x * kernel a (x + y)) =
      ENNReal.ofReal ((Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        kernel (a / 2) y := by
  simp_rw [kernel_product]
  have hm : Measurable (fun x : E => kernel (2 * a) (x + (1 / 2 : ℝ) • y)) :=
    (kernel_measurable (2 * a)).comp (measurable_id.add measurable_const)
  rw [lintegral_const_mul (f := fun x : E => kernel (2 * a) (x + (1 / 2 : ℝ) • y)) _ hm]
  rw [lintegral_add_right_eq_self (μ := volume), kernel_integral (2 * a) (by positivity)]
  exact mul_comm _ _

private lemma two_mul_le_sq {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    2 * a * b ≤ a * a + b * b := by
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, pow_two] using
    two_mul_le_add_sq a.toReal b.toReal

private lemma fullRank_mass_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (hs : 0 < s) (c : E) :
    gaussianMass s c (L : Set E) ≤ gaussianMass s 0 (L : Set E) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let a := 2 * Real.pi / s ^ 2
  have ha : 0 < a := div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hs 2)
  let f := kernel (E := E) a
  let F := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume
  let A := ENNReal.ofReal ((Real.pi / (2 * a)) ^ ((Module.finrank ℝ E : ℝ) / 2))
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfm := kernel_measurable (E := E) a
  have hpm := periodize_measurable L f hfm
  have hP (x : E) : periodize L f x = gaussianMass (s / Real.sqrt 2) (-x) (L : Set E) := by
    apply tsum_congr
    intro z
    simp only [f, kernel, gaussianFunction]
    congr 2
    rw [sub_neg_eq_add, add_comm (z : E) x]
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hPt (x : E) : periodize L f x ≠ ⊤ := by
    rw [hP]
    exact (discreteGaussian_exists L _ (div_pos hs (Real.sqrt_pos.mpr (by norm_num))) _).2.1
  have hC (p : E) :
      (∫⁻ x in F, periodize L f x * periodize L f (x - p)) =
        A * gaussianMass s p (L : Set E) := by
    rw [autocorrelation L F hF f hfm p]
    change (∑' z : L, ∫⁻ x, f x * f (x + z - p)) = A *
      (∑' z : L, ENNReal.ofReal (gaussianFunction s p z))
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    rw [show (fun x : E => f x * f (x + z - p)) =
      (fun x : E => kernel a x * kernel a (x + ((z : E) - p))) from
      funext (fun x => by simp only [f, add_sub_assoc])]
    rw [kernel_convolution a ha]
    congr 1
    simp only [kernel, gaussianFunction]
    congr 2
    dsimp [a]
    ring
  have hS := square_translate L F hF f hfm c
  have hm : Measurable (fun x : E => periodize L f x * periodize L f (x - c)) :=
    hpm.mul (hpm.comp (measurable_id.sub measurable_const))
  have hI : 2 * (A * gaussianMass s c (L : Set E)) ≤
      2 * (A * gaussianMass s 0 (L : Set E)) := by
    calc
      2 * (A * gaussianMass s c (L : Set E)) =
          ∫⁻ x in F, 2 * (periodize L f x * periodize L f (x - c)) := by
        rw [lintegral_const_mul (f := fun x : E =>
          periodize L f x * periodize L f (x - c)) _ hm, hC c]
      _ ≤ ∫⁻ x in F, periodize L f x * periodize L f x +
          periodize L f (x - c) * periodize L f (x - c) :=
        lintegral_mono fun x => by simpa only [mul_assoc] using
          (two_mul_le_sq (hPt x) (hPt (x - c)))
      _ = (∫⁻ x in F, periodize L f x * periodize L f x) +
          ∫⁻ x in F, periodize L f (x - c) * periodize L f (x - c) :=
        lintegral_add_left (f := fun x : E => periodize L f x * periodize L f x)
          (hpm.mul hpm) _
      _ = 2 * (A * gaussianMass s 0 (L : Set E)) := by
        rw [hS, ← two_mul]
        congr 1
        simpa only [sub_zero] using hC 0
  exact (ENNReal.mul_le_mul_iff_right hA hAt).mp
    ((ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hI)

/-- **Shifted lattice Gaussian mass is maximized at the origin.** For every discrete subgroup
`L` of a finite-dimensional real inner-product space, every width `s > 0` and every center `c`,
the Gaussian mass of `L` centered at `c` is at most the zero-centered mass:
`ρ_{s,c}(L) ≤ ρ_{s,0}(L)`. No full-rank hypothesis is needed. Micciancio and Regev, Lemma 2.9,
prove the full-rank case. The source does not prove the version stated here for a proper lattice
span and a centre outside that span.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007. -/
public theorem shiftedGaussianMass_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    gaussianMass s c (L : Set E) ≤ gaussianMass s 0 (L : Set E) := by
  let V := Submodule.span ℝ (L : Set E)
  let K : Submodule ℤ V := ZLattice.comap ℝ L V.subtype
  have : DiscreteTopology K := ZLattice.comap_discreteTopology _ _
    (by fun_prop) Subtype.val_injective
  have : IsZLattice ℝ K :=
    ⟨Submodule.map_injective_of_injective V.subtype_injective (by simp [V, K])⟩
  let e : K ≃ₗ[ℤ] L := Submodule.comapSubtypeEquivOfLe
    (p := L) (q := V.restrictScalars ℤ) Submodule.subset_span
  have hm (p : V) : gaussianMass s (p : E) (L : Set E) = gaussianMass s p (K : Set V) := by
    change (∑' z : L, ENNReal.ofReal (gaussianFunction s (p : E) z)) = _
    rw [← e.toEquiv.tsum_eq]
    rfl
  calc
    gaussianMass s c (L : Set E) ≤
        gaussianMass s (V.orthogonalProjectionOnto c : E) (L : Set E) := by
      apply tsum_le_tsum
      intro z
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (sq_nonneg s)
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
      apply pow_le_pow_left₀ (norm_nonneg _) _
      have hp := V.norm_orthogonalProjectionOnto_apply_le ((z : E) - c)
      change ‖(V.orthogonalProjectionOnto ((z : E) - c) : E)‖ ≤ ‖(z : E) - c‖ at hp
      simpa only [map_sub, V.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨z, Submodule.subset_span z.2⟩, Submodule.coe_sub] using hp
    _ = gaussianMass s (V.orthogonalProjectionOnto c) (K : Set V) := hm _
    _ ≤ gaussianMass s 0 (K : Set V) := fullRank_mass_le K s hs _
    _ = gaussianMass s 0 (L : Set E) := (hm 0).symm

end Cslib.Crypto.DiscreteGaussian
