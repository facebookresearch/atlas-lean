/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import MathlibExt.Analysis.Fourier.RectangularDFTAdapter
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fourier coefficients of resistant cell counts

The complex generating function is the expectation of the population monomial for the existing
continuous-time jump–hold process. Its Fourier coefficients on the unit torus select the joint
resistant-count masses. A finite frequency grid distinguishes the two counts only modulo its size.

## References

* F. Fu, M. A. Nowak and S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
  facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
  e1004142, <https://doi.org/10.1371/journal.pcbi.1004142>, Eq. (5) and the following trapezoid sum.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DrugSanctuaryBranching

open MeasureTheory Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Analysis.Fourier.RectangularDFTAdapter
open UnitAddTorus

/-- The four population counts at a fixed time are a measurable function of the steps. -/
theorem measurable_population (P : Params) (n₀ : CellType → ℕ) (t : ℝ) :
    Measurable (fun ω ↦ population P n₀ ω t) :=
  JumpHold.measurable_path _ _ _

/-- The expectation of the complex population monomial under `stepLaw`. On the closed unit
polydisc the integrand is integrable. -/
noncomputable def populationComplexGF (P : Params) (hP : P.IsValid) (x : CellType → ℂ)
    (n₀ : CellType → ℕ) (t : ℝ) : ℂ :=
  ∫ ω, ∏ k, x k ^ population P n₀ ω t k ∂stepLaw P hP

/-- Complex generating function of a lineage from one cell of type `k`. -/
noncomputable def complexGeneratingFunction (P : Params) (hP : P.IsValid) (x : CellType → ℂ)
    (k : CellType) (t : ℝ) : ℂ :=
  populationComplexGF P hP x (Pi.single k 1) t

private theorem norm_populationMonomial_le_one (P : Params) (x : CellType → ℂ)
    (hx : ∀ k, ‖x k‖ ≤ 1) (n₀ : CellType → ℕ) (t : ℝ) (ω : _) :
    ‖∏ k, x k ^ population P n₀ ω t k‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hx k)

/-- The complex population monomial is integrable for dummy variables in the closed unit disc. -/
theorem integrable_populationComplexMonomial (P : Params) (hP : P.IsValid) (x : CellType → ℂ)
    (hx : ∀ k, ‖x k‖ ≤ 1) (n₀ : CellType → ℕ) (t : ℝ) :
    Integrable (fun ω ↦ ∏ k, x k ^ population P n₀ ω t k) (stepLaw P hP) := by
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  have hm : Measurable (fun n : CellType → ℕ ↦ ∏ k, x k ^ n k) := Measurable.of_discrete
  exact (integrable_const (1 : ℝ)).mono'
    (hm.comp (measurable_population P n₀ t)).aestronglyMeasurable
    (ae_of_all _ (norm_populationMonomial_le_one P x hx n₀ t))

/-- The complex population generating function has norm at most one on the unit polydisc. -/
theorem norm_populationComplexGF_le_one (P : Params) (hP : P.IsValid) (x : CellType → ℂ)
    (hx : ∀ k, ‖x k‖ ≤ 1) (n₀ : CellType → ℕ) (t : ℝ) :
    ‖populationComplexGF P hP x n₀ t‖ ≤ 1 := by
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  simpa only [populationComplexGF, integral_const, probReal_univ, smul_eq_mul, mul_one] using
    norm_integral_le_of_norm_le_const (μ := stepLaw P hP)
      (ae_of_all _ (norm_populationMonomial_le_one P x hx n₀ t))

/-- On real dummy variables the complex and real population generating functions agree. -/
theorem populationComplexGF_ofReal (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (n₀ : CellType → ℕ) (t : ℝ) :
    populationComplexGF P hP (fun k ↦ (x k : ℂ)) n₀ t = (populationGF P hP x n₀ t : ℂ) := by
  simpa only [populationComplexGF, populationGF, Complex.ofReal_prod, Complex.ofReal_pow] using
    (integral_complex_ofReal (μ := stepLaw P hP)
      (f := fun ω ↦ ∏ k, x k ^ population P n₀ ω t k))

/-- At time zero the monomial of the prescribed population is the generating function. -/
theorem populationComplexGF_zero (P : Params) (hP : P.IsValid) (x : CellType → ℂ)
    (n₀ : CellType → ℕ) : populationComplexGF P hP x n₀ 0 = ∏ k, x k ^ n₀ k := by
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  have h : (fun ω ↦ ∏ k, x k ^ population P n₀ ω 0 k) =ᵐ[stepLaw P hP]
      fun _ ↦ ∏ k, x k ^ n₀ k := by
    filter_upwards [population_zero_ae hP n₀] with ω hω
    change population P n₀ ω 0 = n₀ at hω
    simp only [hω]
  rw [populationComplexGF, integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- The joint law of the resistant counts, in compartment order `0, 1`, under the actual
population process driven by `stepLaw`. -/
noncomputable def resistantCountLaw (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ)
    (t : ℝ) : Measure (ℕ × ℕ) :=
  (stepLaw P hP).map fun ω ↦ (population P n₀ ω t (1, 0), population P n₀ ω t (1, 1))

private theorem measurable_resistantCounts (P : Params) (n₀ : CellType → ℕ) (t : ℝ) :
    Measurable (fun ω ↦ (population P n₀ ω t (1, 0), population P n₀ ω t (1, 1))) :=
  ((measurable_pi_apply _).comp (measurable_population P n₀ t)).prodMk
    ((measurable_pi_apply _).comp (measurable_population P n₀ t))

instance (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ) (t : ℝ) :
    IsProbabilityMeasure (resistantCountLaw P hP n₀ t) := by
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  exact ⟨by
    rw [resistantCountLaw, Measure.map_apply (measurable_resistantCounts P n₀ t)
      MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- At time zero the resistant-count law is the point mass at the prescribed resistant counts. -/
theorem resistantCountLaw_zero (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ) :
    resistantCountLaw P hP n₀ 0 = Measure.dirac (n₀ (1, 0), n₀ (1, 1)) := by
  have : IsProbabilityMeasure (stepLaw P hP) := by unfold stepLaw; infer_instance
  have h : (fun ω ↦ (population P n₀ ω 0 (1, 0), population P n₀ ω 0 (1, 1)))
      =ᵐ[stepLaw P hP] fun _ ↦ (n₀ (1, 0), n₀ (1, 1)) := by
    filter_upwards [population_zero_ae hP n₀] with ω hω
    change population P n₀ ω 0 = n₀ at hω
    simp only [hω]
  rw [resistantCountLaw, Measure.map_congr h]
  ext s hs
  simp

/-- Set both sensitive dummy variables to one, leaving the resistant variables in compartment
order. -/
def resistantInput (x y : ℂ) (k : CellType) : ℂ :=
  if k.1 = 0 then 1 else if k.2 = 0 then x else y

private theorem populationComplexGF_resistantInput (P : Params) (hP : P.IsValid) (x y : ℂ)
    (n₀ : CellType → ℕ) (t : ℝ) :
    populationComplexGF P hP (resistantInput x y) n₀ t =
      ∫ n, x ^ n.1 * y ^ n.2 ∂resistantCountLaw P hP n₀ t := by
  have hm : Measurable (fun n : ℕ × ℕ ↦ x ^ n.1 * y ^ n.2) := Measurable.of_discrete
  rw [resistantCountLaw, integral_map (measurable_resistantCounts P n₀ t).aemeasurable
    hm.aestronglyMeasurable, populationComplexGF]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [resistantInput, Fintype.prod_prod_type, Fin.prod_univ_two]

private theorem fourier_natCast_eq_pow (x : UnitAddCircle) (n : ℕ) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- Integer Fourier frequencies for two natural counts, in compartment order. -/
def resistantFrequency (n : ℕ × ℕ) : Fin 2 → ℤ := ![(n.1 : ℤ), (n.2 : ℤ)]

/-- The two-variable function in Eq. (5), on the normalized two-dimensional torus.
The starting cell is `(0, 1)`, sensitive in compartment `1`. -/
noncomputable def resistantTorusGF (P : Params) (hP : P.IsValid) (t : ℝ)
    (z : UnitAddTorus (Fin 2)) : ℂ :=
  complexGeneratingFunction P hP (resistantInput (fourier 1 (z 0)) (fourier 1 (z 1))) (0, 1) t

private theorem resistantTorusGF_eq_integral (P : Params) (hP : P.IsValid) (t : ℝ)
    (z : UnitAddTorus (Fin 2)) :
    resistantTorusGF P hP t z =
      ∫ n, mFourier (resistantFrequency n) z ∂resistantCountLaw P hP (Pi.single (0, 1) 1) t := by
  rw [resistantTorusGF, complexGeneratingFunction, populationComplexGF_resistantInput]
  refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
  change fourier 1 (z 0) ^ n.1 * fourier 1 (z 1) ^ n.2 = _
  rw [← fourier_natCast_eq_pow, ← fourier_natCast_eq_pow]
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, resistantFrequency,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem norm_mFourier_apply_le_one (n : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) :
    ‖mFourier n z‖ ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm (mFourier n) z).trans_eq mFourier_norm

section Torus

-- Use the same Haar probability as the Fourier-coefficient API.
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem integral_mFourier_pair (m n : Fin 2 → ℤ) :
    (∫ z : UnitAddTorus (Fin 2), mFourier (-m) z * mFourier n z) = if m = n then 1 else 0 := by
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, mul_comm] using
    (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) m n

/-- Fourier recovery of the joint resistant-count point mass for the lineage from one sensitive
cell in compartment `1` (Fu–Nowak–Bonhoeffer, Eq. (5)). Haar probability on `UnitAddTorus (Fin 2)`
is the angular measure `dθ₁ dθ₂ / (4π²)` in the coordinates `θᵢ = 2π zᵢ`.
`mFourierCoeff` uses the negative exponent at the requested frequency. -/
theorem resistantTorusGF_fourierCoeff (P : Params) (hP : P.IsValid) (t : ℝ) (m n : ℕ) :
    mFourierCoeff (resistantTorusGF P hP t) (resistantFrequency (m, n)) =
      (resistantCountLaw P hP (Pi.single (0, 1) 1) t).real {(m, n)} := by
  classical
  let μ := resistantCountLaw P hP (Pi.single (0, 1) 1) t
  let f := fun (z : UnitAddTorus (Fin 2)) (r : ℕ × ℕ) ↦
    mFourier (-resistantFrequency (m, n)) z * mFourier (resistantFrequency r) z
  have hf : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_left fun r ↦
      ((mFourier (-resistantFrequency (m, n))).continuous.mul
        (mFourier (resistantFrequency r)).continuous).measurable
  have hi : Integrable (Function.uncurry f) (volume.prod μ) :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      change ‖mFourier (-resistantFrequency (m, n)) z.1 * mFourier (resistantFrequency z.2) z.1‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_mFourier_apply_le_one _ _) (norm_nonneg _)).trans
        (by simpa only [mul_one] using norm_mFourier_apply_le_one _ _))
  have hinj : Function.Injective resistantFrequency := by
    intro a b h
    exact Prod.ext (by simpa [resistantFrequency] using congrFun h 0)
      (by simpa [resistantFrequency] using congrFun h 1)
  calc
    _ = ∫ z, ∫ r, f z r ∂μ := by
      simp only [mFourierCoeff, resistantTorusGF_eq_integral, smul_eq_mul, f, integral_const_mul, μ]
    _ = ∫ r, ∫ z, f z r ∂volume ∂μ := integral_integral_swap hi
    _ = ∫ r, (if r ∈ ({(m, n)} : Set (ℕ × ℕ)) then (1 : ℂ) else 0) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      change (∫ z, f z r ∂volume) = _
      rw [show (∫ z, f z r ∂volume) = _ from integral_mFourier_pair _ _]
      simp [hinj.eq_iff, eq_comm]
    _ = _ := by
      have h := congrArg Complex.ofReal
        (integral_indicator_one (μ := μ) (measurableSet_singleton (m, n)))
      rw [← integral_complex_ofReal] at h
      simpa [Set.indicator_apply, apply_ite] using h

private theorem integral_unitCircle (g : UnitAddCircle → ℂ) :
    (∫ z, g z ∂AddCircle.haarAddCircle) = ∫ a in (0 : ℝ)..1, g (a : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  simpa only [zero_add] using (AddCircle.intervalIntegral_preimage (1 : ℝ) 0 g).symm

/-- Eq. (5) in its angular coordinates: the kernel has negative exponent in each variable,
and the integrals over `[0, 2π]` are normalized by `1/(4π²)`. -/
theorem resistantCountLaw_angularIntegral (P : Params) (hP : P.IsValid) (t : ℝ) (m n : ℕ) :
    ((4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi,
      ∫ b in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-(m : ℂ) * a * Complex.I) * Complex.exp (-(n : ℂ) * b * Complex.I) *
        complexGeneratingFunction P hP
          (resistantInput (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))) (0, 1) t) =
      (resistantCountLaw P hP (Pi.single (0, 1) 1) t).real {(m, n)} := by
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  let G (a b : ℝ) :=
    Complex.exp (-(m : ℂ) * a * Complex.I) * Complex.exp (-(n : ℂ) * b * Complex.I) *
    complexGeneratingFunction P hP
      (resistantInput (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I))) (0, 1) t
  let f (z : UnitAddTorus (Fin 2)) :=
    mFourier (-resistantFrequency (m, n)) z * resistantTorusGF P hP t z
  let e : UnitAddTorus (Fin 2) ≃ᵐ UnitAddCircle × UnitAddCircle := MeasurableEquiv.finTwoArrow
  let ν : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hmp : MeasurePreserving e volume (ν.prod ν) := measurePreserving_finTwoArrow ν
  have hg : Measurable (resistantTorusGF P hP t) := by
    have hm : Measurable (fun p : UnitAddTorus (Fin 2) × (ℕ × ℕ) ↦
        mFourier (resistantFrequency p.2) p.1) :=
      measurable_from_prod_countable_left fun r ↦
        (mFourier (resistantFrequency r)).continuous.measurable
    rw [funext (resistantTorusGF_eq_integral P hP t)]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hb (z) : ‖resistantTorusGF P hP t z‖ ≤ 1 := by
    unfold resistantTorusGF complexGeneratingFunction
    refine norm_populationComplexGF_le_one _ _ _ (fun k ↦ ?_) _ _
    unfold resistantInput
    split_ifs
    · rw [norm_one]
    all_goals rw [fourier_apply, Circle.norm_coe]
  have hmi : Measurable f := (mFourier _).continuous.measurable.mul hg
  have hfi : Integrable (f ∘ e.symm) (ν.prod ν) := by
    have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
    refine (integrable_const (1 : ℝ)).mono' (hmi.comp e.symm.measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun p ↦ by
      change ‖mFourier (-resistantFrequency (m, n)) (e.symm p) *
        resistantTorusGF P hP t (e.symm p)‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)).trans
        (by simpa only [mul_one] using norm_mFourier_apply_le_one _ _)
  have harg (a b : ℝ) : f (e.symm (a, b)) = G (c * a) (c * b) := by
    have he (x y : UnitAddCircle) : e.symm (x, y) = ![x, y] := rfl
    simp only [he, f, G, resistantTorusGF, mFourier, ContinuousMap.coe_mk,
      Fin.prod_univ_two, resistantFrequency, Pi.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one, Int.cast_one, Int.cast_neg, Int.cast_natCast, div_one, c]
    congr 2 <;> ring
  have scale (g : ℝ → ℂ) : (∫ a in (0 : ℝ)..1, g (c * a)) =
      c⁻¹ • ∫ a in (0 : ℝ)..c, g a := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g hc)
  symm
  calc
    _ = mFourierCoeff (resistantTorusGF P hP t) (resistantFrequency (m, n)) :=
      (resistantTorusGF_fourierCoeff P hP t m n).symm
    _ = ∫ p, f (e.symm p) ∂ν.prod ν := by
      rw [mFourierCoeff]
      exact hmp.symm.integral_comp' f |>.symm
    _ = ∫ x, ∫ y, f (e.symm (x, y)) ∂ν ∂ν := integral_prod _ hfi
    _ = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, G (c * a) (c * b) := by
      simp_rw [ν, integral_unitCircle, harg]
    _ = _ := by
      simp_rw [scale (G (c * _)), intervalIntegral.integral_smul]
      have ho := scale (fun x ↦ ∫ y in (0 : ℝ)..c, G x y)
      rw [ho, smul_smul, Complex.real_smul]
      change ((↑(c⁻¹ * c⁻¹) : ℂ) * ∫ a in (0 : ℝ)..c, ∫ b in (0 : ℝ)..c, G a b) = _
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, c, mul_inv]
      ring

end Torus

/-- Reduce the two counts componentwise modulo the grid size. -/
def resistantResidue (N : ℕ) (r : ℕ × ℕ) : ZMod N × ZMod N := (r.1, r.2)

private theorem stdAddChar_pow_natCast {N : ℕ} [NeZero N] (a : ZMod N) (n : ℕ) :
    ZMod.stdAddChar a ^ n = ZMod.stdAddChar (a * (n : ZMod N)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul]

/-- The positive-exponent samples of Eq. (5)'s generating function on the common `N`-point grid.
The standard character at grid index `a` is `exp (2π i a.val/N)`. -/
noncomputable def resistantGrid (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ) (t : ℝ)
    {N : ℕ} [NeZero N] (a : ZMod N × ZMod N) : ℂ :=
  populationComplexGF P hP
    (resistantInput (ZMod.stdAddChar a.1) (ZMod.stdAddChar a.2)) n₀ t

/-- The normalized negative-exponent grid coefficient. The DFT is applied to the positive
samples (not its positive-exponent inverse). -/
noncomputable def resistantGridCoefficient (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ)
    (t : ℝ) {N : ℕ} [NeZero N] (a : ZMod N × ZMod N) : ℂ :=
  ((N : ℂ) * N)⁻¹ * dft2Sum (resistantGrid P hP n₀ t) a

private theorem rectangularInvDFT_neg {N : ℕ} [NeZero N] (X : ZMod N × ZMod N → ℂ)
    (a : ZMod N × ZMod N) :
    rectangularInvDFT (fun p ↦ X (-p.1, -p.2)) a = ((N : ℂ) * N)⁻¹ * dft2Sum X a := by
  rw [← rowColumnDFT_eq_dft2Sum]
  have hinv (Y : ZMod N → ℂ) (b : ZMod N) :
      ZMod.dft.symm (fun j ↦ Y (-j)) b = (N : ℂ)⁻¹ • ZMod.dft Y b := by
    rw [ZMod.invDFT_apply', ZMod.dft_comp_neg]
    simp only [neg_neg]
  have hcol (l : ZMod N) :
      columnInvDFT (fun p ↦ X (-p.1, -p.2)) (a.1, l) =
        (N : ℂ)⁻¹ • ZMod.dft (fun k ↦ X (k, -l)) a.1 :=
    hinv (fun k ↦ X (k, -l)) a.1
  let Y : ZMod N → ℂ := fun l ↦ (N : ℂ)⁻¹ • ZMod.dft (fun k ↦ X (k, l)) a.1
  unfold rectangularInvDFT rowInvDFT
  simp_rw [hcol]
  change ZMod.dft.symm (fun l ↦ Y (-l)) a.2 = _
  rw [hinv, show Y = (N : ℂ)⁻¹ • (fun l ↦ ZMod.dft (fun k ↦ X (k, l)) a.1) from rfl,
    map_smul, mul_inv]
  simp only [smul_eq_mul, Pi.smul_apply, mul_assoc, rowColumnDFT, columnDFT, rowDFT]
  congr 1
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The finite grid recovers the mass of the joint residue class, not necessarily the point
mass. This is the aliasing in the trapezoid sum following Eq. (5) of Fu–Nowak–Bonhoeffer. -/
theorem resistantGridCoefficient_eq_residueMass (P : Params) (hP : P.IsValid)
    (n₀ : CellType → ℕ) (t : ℝ) {N : ℕ} [NeZero N] (a : ZMod N × ZMod N) :
    resistantGridCoefficient P hP n₀ t a =
      (resistantCountLaw P hP n₀ t).real {r | resistantResidue N r = a} := by
  classical
  let : MeasurableSpace (ZMod N × ZMod N) := ⊤
  let μ := resistantCountLaw P hP n₀ t
  let ν := μ.map (resistantResidue N)
  let mass : ZMod N × ZMod N → ℂ := fun b ↦ ν.real {b}
  have hres : Measurable (resistantResidue N) := Measurable.of_discrete
  have hmass : (fun b ↦ resistantGrid P hP n₀ t (-b.1, -b.2)) = rowColumnDFT mass := by
    funext b
    rw [resistantGrid, populationComplexGF_resistantInput]
    simp only [stdAddChar_pow_natCast]
    let f : ZMod N × ZMod N → ℂ := fun r ↦
      ZMod.stdAddChar (-b.1 * r.1) * ZMod.stdAddChar (-b.2 * r.2)
    change ∫ r, f (resistantResidue N r) ∂μ = _
    have hm : Measurable f := Measurable.of_discrete
    have : IsProbabilityMeasure ν := ⟨by
      change μ.map (resistantResidue N) univ = 1
      rw [Measure.map_apply hres MeasurableSet.univ, preimage_univ, measure_univ]⟩
    rw [← integral_map hres.aemeasurable hm.aestronglyMeasurable]
    rw [integral_countable (show Integrable f ν from Integrable.of_finite), tsum_fintype,
      Fintype.sum_prod_type]
    simp only [rowColumnDFT, columnDFT, rowDFT, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, mass, RCLike.real_smul_eq_coe_mul, neg_mul]
    rw [mul_comm b.1 i, mul_comm b.2 j]
    ac_rfl
  rw [resistantGridCoefficient, ← rectangularInvDFT_neg, hmass,
    rectangularInvDFT_rowColumnDFT]
  unfold mass ν
  rw [map_measureReal_apply hres (measurableSet_singleton a)]
  rfl

/-- For a target in the grid's base square, the excess over its point mass is nonnegative and
bounded by the probability that at least one resistant count reaches the grid size. -/
theorem resistantGrid_alias_bound (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ) (t : ℝ)
    {N m n : ℕ} [NeZero N] (hm : m < N) (hn : n < N) :
    let μ := resistantCountLaw P hP n₀ t
    let excess := (resistantGridCoefficient P hP n₀ t (resistantResidue N (m, n))).re -
      μ.real {(m, n)}
    0 ≤ excess ∧ excess ≤ μ.real {r | N ≤ r.1 ∨ N ≤ r.2} := by
  classical
  let μ := resistantCountLaw P hP n₀ t
  let A : Set (ℕ × ℕ) := {r | resistantResidue N r = resistantResidue N (m, n)}
  let B : Set (ℕ × ℕ) := {(m, n)}
  dsimp only
  simp only [resistantGridCoefficient_eq_residueMass, Complex.ofReal_re]
  change 0 ≤ μ.real A - μ.real B ∧ μ.real A - μ.real B ≤ _
  have hBA : B ⊆ A := by rintro r (rfl : r = (m, n)); rfl
  rw [← measureReal_sdiff hBA (measurableSet_singleton _)]
  refine ⟨measureReal_nonneg, measureReal_mono ?_⟩
  intro r hr
  change N ≤ r.1 ∨ N ≤ r.2
  by_contra! h
  have hEq : resistantResidue N r = resistantResidue N (m, n) := hr.1
  apply hr.2
  apply Prod.ext
  · have h₁ := congrArg (fun x : ZMod N × ZMod N ↦ x.1.val) hEq
    simpa only [resistantResidue, ZMod.val_natCast, Nat.mod_eq_of_lt h.1,
      Nat.mod_eq_of_lt hm] using h₁
  · have h₂ := congrArg (fun x : ZMod N × ZMod N ↦ x.2.val) hEq
    simpa only [resistantResidue, ZMod.val_natCast, Nat.mod_eq_of_lt h.2,
      Nat.mod_eq_of_lt hn] using h₂

/-- At a fixed target, the common-grid coefficient converges to the true point mass as the
positive grid size tends to infinity. No bounded-support hypothesis or numerical rate is used. -/
theorem tendsto_resistantGridCoefficient (P : Params) (hP : P.IsValid) (n₀ : CellType → ℕ)
    (t : ℝ) (m n : ℕ) :
    Tendsto (fun k : ℕ ↦ resistantGridCoefficient P hP n₀ t (resistantResidue (k + 1) (m, n)))
      atTop (𝓝 ((resistantCountLaw P hP n₀ t).real {(m, n)} : ℂ)) := by
  classical
  let μ := resistantCountLaw P hP n₀ t
  let A (k : ℕ) : Set (ℕ × ℕ) := {r | k + 1 ≤ r.1 ∨ k + 1 ≤ r.2}
  have hanti : Antitone A := by
    intro i j hij r hr
    exact hr.imp ((Nat.succ_le_succ hij).trans ·) ((Nat.succ_le_succ hij).trans ·)
  have hEmpty : (⋂ k, A k) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_
    have h := Set.mem_iInter.mp hr (max r.1 r.2)
    rcases h with h | h
    · exact (Nat.not_succ_le_self _) (h.trans (le_max_left _ _))
    · exact (Nat.not_succ_le_self _) (h.trans (le_max_right _ _))
  have ht : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
    simpa only [hEmpty, measure_empty, Function.comp_def] using
      (tendsto_measure_iInter_atTop (μ := μ) (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩)
  have htReal : Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  let v (k : ℕ) := μ.real {r | resistantResidue (k + 1) r = resistantResidue (k + 1) (m, n)}
  have hbd : ∀ᶠ k : ℕ in atTop, 0 ≤ v k - μ.real {(m, n)} ∧
      v k - μ.real {(m, n)} ≤ μ.real (A k) := by
    filter_upwards [eventually_ge_atTop (max m n)] with k hk
    have hm : m < k + 1 := Nat.lt_succ_of_le ((le_max_left m n).trans hk)
    have hn : n < k + 1 := Nat.lt_succ_of_le ((le_max_right m n).trans hk)
    simpa only [resistantGridCoefficient_eq_residueMass, Complex.ofReal_re] using
      resistantGrid_alias_bound P hP n₀ t hm hn
  have he : Tendsto (fun k ↦ v k - μ.real {(m, n)}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htReal
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  have hv : Tendsto v atTop (𝓝 (μ.real {(m, n)})) := by
    simpa only [sub_add_cancel, zero_add] using
      he.add (tendsto_const_nhds (x := μ.real {(m, n)}))
  simpa only [resistantGridCoefficient_eq_residueMass, Function.comp_def, v, μ] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hv

end Domains.Biology.CancerGenomics.DrugSanctuaryBranching
