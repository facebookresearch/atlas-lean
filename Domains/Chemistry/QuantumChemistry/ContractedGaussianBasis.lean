/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Contracted Cartesian Gaussian basis functions

One centre and one Cartesian monomial are shared by every term of a contraction.
The shell degree labels that monomial, not an angular-momentum eigenstate. The physical
parameters are a nonempty family of primitives with positive exponents. The effective coefficient
is `d * N`; `N` is a normalization factor only if it gives the primitive unit `L²` norm.
The definitions also allow empty sums, repeated exponents, and arbitrary real parameters.
Neither normalization of the contraction nor linear independence is automatic.

For positive exponents the contraction is Schwartz and belongs to `H¹`. A Gaussian envelope
controls its tails. The Coulomb results apply to Schwartz orbitals at arbitrary centres.
For spherical orbitals the angular factor may be the restriction of any homogeneous polynomial
of degree `ℓ`, not only a solid harmonic. If `n - 1 = ℓ + 2*q` for some `q : ℕ` and `ζ > 0`,
the orbital extends to a Schwartz function. In contrast, the `2s` factor `c * ρ * exp (-ζ*ρ²)`
with `c ≠ 0` is not differentiable at zero.

Sources: Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*,
[Appendix A, Eqs. (88)–(90)](https://arxiv.org/abs/1812.09976v2);
T. Tamayo-Mendoza et al., *Automatic Differentiation in Quantum Chemistry with Applications
to Fully Variational Hartree–Fock*,
[section “Fully Variational Hartree–Fock”](https://doi.org/10.1021/acscentsci.7b00586).
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

open MeasureTheory
open scoped ContDiff SchwartzMap

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
/-- The unnormalized Cartesian primitive with centre `A` and angular exponents `l,m,n`,
evaluated at `r`. The formula is total in `α`; a physical exponent is strictly positive. -/
def primitiveCartesianGaussian (l m n : ℕ) (α : ℝ) (A r : ℝ³) : ℝ :=
  (r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n * Real.exp (-α * ‖r - A‖ ^ 2)

/-- A contraction sums `d k * N k` times each primitive of the same centre and angular part.
Each `N k` is an arbitrary real multiplier. It normalizes the primitive only when the scaled
primitive has unit `L²` norm; use `N k = 1` if `d k` is already the effective coefficient.
The sum is defined for all real data and all `K`; physically `0 < K` and every `α k > 0`. -/
def contractedCartesianGaussian {K : ℕ} (l m n : ℕ) (α d N : Fin K → ℝ) (A r : ℝ³) : ℝ :=
  ∑ k, d k * N k * primitiveCartesianGaussian l m n (α k) A r

/-- Simultaneous translation preserves a primitive for every real exponent. -/
theorem primitive_translate (l m n : ℕ) (α : ℝ) (A r v : ℝ³) :
    primitiveCartesianGaussian l m n α (A + v) (r + v) =
      primitiveCartesianGaussian l m n α A r := by
  simp [primitiveCartesianGaussian]

/-- Simultaneous translation preserves any finite contraction, without sign assumptions. -/
theorem contracted_translate {K : ℕ} (l m n : ℕ) (α d N : Fin K → ℝ) (A r v : ℝ³) :
    contractedCartesianGaussian l m n α d N (A + v) (r + v) =
      contractedCartesianGaussian l m n α d N A r := by
  simp [contractedCartesianGaussian, primitive_translate]

/-- Inversion about the centre acts on a primitive by the parity of its total Cartesian
degree, for every real exponent. -/
theorem primitive_inversion (l m n : ℕ) (α : ℝ) (A r : ℝ³) :
    primitiveCartesianGaussian l m n α A (2 • A - r) =
      (-1) ^ (l + m + n) * primitiveCartesianGaussian l m n α A r := by
  rw [primitiveCartesianGaussian, show (2 : ℕ) • A - r - A = -(r - A) by abel, norm_neg,
    primitiveCartesianGaussian]
  have h (x : ℝ) (k : ℕ) : (-x) ^ k = (-1) ^ k * x ^ k := by rw [← mul_pow, neg_one_mul]
  simp only [PiLp.neg_apply, pow_add]
  rw [h _ l, h _ m, h _ n]
  ring

/-- Inversion gives the same shell parity for any real contraction coefficients and exponents. -/
theorem contracted_inversion {K : ℕ} (l m n : ℕ) (α d N : Fin K → ℝ) (A r : ℝ³) :
    contractedCartesianGaussian l m n α d N A (2 • A - r) =
      (-1) ^ (l + m + n) * contractedCartesianGaussian l m n α d N A r := by
  simp only [contractedCartesianGaussian, primitive_inversion, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- If at least one angular exponent is positive, the primitive vanishes at its centre,
regardless of the real orbital exponent. -/
theorem primitive_at_center {l m n : ℕ} (h : 0 < l + m + n) (α : ℝ) (A : ℝ³) :
    primitiveCartesianGaussian l m n α A A = 0 := by
  simp [primitiveCartesianGaussian]
  omega

/-- An unnormalized `s` primitive is strictly positive at every point for any real exponent. -/
theorem primitive_s_pos (α : ℝ) (A r : ℝ³) : 0 < primitiveCartesianGaussian 0 0 0 α A r := by
  simp [primitiveCartesianGaussian, Real.exp_pos]

/-- At degree `L`, the number of Cartesian angular triples with sum `L` is the triangular
number `(L + 1) * (L + 2) / 2`. It agrees with the spherical count `2 * L + 1` for `L = 0, 1`
and first differs at `L = 2`: six Cartesian functions versus five spherical ones. -/
theorem cartesianShell_card (L : ℕ) :
    (Finset.Nat.antidiagonalTuple 3 L).card = (L + 1) * (L + 2) / 2 := by
  rw [Chemistry.FiniteEnsembles.card_antidiagonalTuple 3 L, show 3 + L - 1 = L + 2 by omega,
    Nat.choose_symm_add, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Every contraction of positive degree vanishes at its centre, for any real parameters. -/
theorem contracted_at_center {K l m n : ℕ} (h : 0 < l + m + n) (α d N : Fin K → ℝ) (A : ℝ³) :
    contractedCartesianGaussian l m n α d N A A = 0 := by
  simp [contractedCartesianGaussian, primitive_at_center h]

/-- For a single primitive the contraction is the weighted primitive, for all real data. -/
theorem contracted_single (l m n : ℕ) (α d N : Fin 1 → ℝ) (A r : ℝ³) :
    contractedCartesianGaussian l m n α d N A r =
      d 0 * N 0 * primitiveCartesianGaussian l m n (α 0) A r := by
  simp [contractedCartesianGaussian]

/-- With fixed exponents and normalization factors, contraction preserves linear combinations
of real coefficient vectors pointwise, including for the empty contraction. -/
theorem contracted_linear {K : ℕ} (l m n : ℕ) (α d e N : Fin K → ℝ) (a b : ℝ) (A r : ℝ³) :
    contractedCartesianGaussian l m n α (fun k ↦ a * d k + b * e k) N A r =
      a * contractedCartesianGaussian l m n α d N A r +
        b * contractedCartesianGaussian l m n α e N A r := by
  simp only [contractedCartesianGaussian, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem angular_temperate (l m n : ℕ) (A : ℝ³) :
    (fun r : ℝ³ ↦ (r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n).HasTemperateGrowth := by
  have hc (i : Fin 3) : (fun r : ℝ³ ↦ (r - A) i).HasTemperateGrowth :=
    ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasTemperateGrowth).comp
      (show (fun r : ℝ³ ↦ r - A).HasTemperateGrowth by fun_prop)
  exact (((hc 0).pow l).mul ((hc 1).pow m)).mul ((hc 2).pow n)

private theorem gaussian_schwartz {α : ℝ} (hα : 0 < α) (A : ℝ³) :
    ∃ f : 𝓢(ℝ³, ℝ), ∀ r, f r = Real.exp (-α * ‖r - A‖ ^ 2) := by
  obtain ⟨g, hg⟩ := MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz
    (E := ℝ³)
  let e := (LinearEquiv.smulOfUnit (M := ℝ³) (Units.mk0 (Real.sqrt α)
    (Real.sqrt_pos.2 hα).ne')).toContinuousLinearEquiv
  refine ⟨(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g).compSubConstCLM ℝ A, fun r ↦ ?_⟩
  change g (Real.sqrt α • (r - A)) = _
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hα.le]
  ring_nf

/-- Positive orbital exponent makes each unnormalized Cartesian primitive a Schwartz function:
all its derivatives decay faster than every inverse power. No normalization is needed. -/
theorem primitive_schwartz (l m n : ℕ) {α : ℝ} (hα : 0 < α) (A : ℝ³) :
    ∃ f : 𝓢(ℝ³, ℝ), ⇑f = primitiveCartesianGaussian l m n α A := by
  obtain ⟨g, hg⟩ := gaussian_schwartz hα A
  refine ⟨SchwartzMap.smulLeftCLM ℝ
    (fun r : ℝ³ ↦ (r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n) g, funext fun r ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply (angular_temperate l m n A), hg]
  rfl

/-- When `α > 0`, a positive multiplier `N` gives the primitive unit squared `L²` norm on
three-space, for every Cartesian angular triple and centre. -/
theorem primitive_normalization (l m n : ℕ) {α : ℝ} (hα : 0 < α) (A : ℝ³) :
    ∃ N > 0, ∫ r, (N * primitiveCartesianGaussian l m n α A r) ^ 2 = 1 := by
  obtain ⟨g, hg⟩ := primitive_schwartz l m n hα A
  rw [← hg]
  let I := ∫ r, g r ^ 2
  have hI : 0 < I := by
    apply integral_pos_of_integrable_nonneg_ne_zero (μ := volume) (f := fun r ↦ g r ^ 2)
      (g.continuous.pow 2)
      ((g.memLp 2).integrable_sq) (fun _ ↦ sq_nonneg _) (x := A + WithLp.toLp 2 (fun _ ↦ 1))
    rw [congrFun hg, primitiveCartesianGaussian, add_sub_cancel_left]
    simp [Real.exp_ne_zero]
  refine ⟨(Real.sqrt I)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hI), ?_⟩
  simp_rw [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hI.le]
  exact inv_mul_cancel₀ hI.ne'


/-- For positive exponents, any finite real contraction is Schwartz on three-dimensional
space. Neither nonzero coefficients nor distinct exponents are required. -/
theorem contracted_schwartz {K : ℕ} (l m n : ℕ) (α d N : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (A : ℝ³) : ∃ f : 𝓢(ℝ³, ℝ), ⇑f = contractedCartesianGaussian l m n α d N A := by
  choose g hg using fun k ↦ primitive_schwartz l m n (hα k) A
  refine ⟨∑ k, (d k * N k) • g k, funext fun r ↦ ?_⟩
  simp only [sum_apply, smul_apply, smul_eq_mul, contractedCartesianGaussian]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hg k]

private theorem schwartz_h1 (f : 𝓢(ℝ³, ℝ)) :
    MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On Set.univ f := by
  simp only [MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On, Measure.restrict_univ]
  refine ⟨f.memLp 2, fun i ↦ ?_⟩
  let v := EuclideanSpace.single i (1 : ℝ)
  let g := LineDeriv.lineDerivOp v f
  refine ⟨g, g.memLp 2, fun φ hφ ↦ ?_⟩
  simp only [Measure.restrict_univ]
  exact f.integral_mul_lineDerivOp_right_eq_neg_left (hφ.2.1.toSchwartzMap hφ.1) v

/-- On all of three-dimensional space a finite contraction with positive exponents belongs
to `H¹`: the function and its weak first partial derivatives are square integrable. -/
theorem contracted_memH1 {K : ℕ} (l m n : ℕ) (α d N : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (A : ℝ³) : MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On Set.univ
      (contractedCartesianGaussian l m n α d N A) := by
  obtain ⟨f, hf⟩ := contracted_schwartz l m n α d N hα A
  rw [← hf]
  exact schwartz_h1 f

/-- Even outside the physical range of exponents the primitive is smooth in position;
positivity is needed for decay, not for differentiability. -/
theorem primitive_contDiff (l m n : ℕ) (α : ℝ) (A : ℝ³) :
    ContDiff ℝ ∞ (primitiveCartesianGaussian l m n α A) := by
  have hs : ContDiff ℝ ∞ (fun r : ℝ³ ↦ ‖r - A‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq ℝ³).1.comp (contDiff_id.sub contDiff_const)
  exact (angular_temperate l m n A).1.mul ((contDiff_const.mul hs).exp)

/-- An `s`-type Cartesian primitive has zero first derivative at its centre for all real
exponents: unlike a radial exponential in the distance, it has no nuclear cusp. -/
theorem primitive_s_fderiv_center (α : ℝ) (A : ℝ³) :
    fderiv ℝ (primitiveCartesianGaussian 0 0 0 α A) A = 0 := by
  have h : HasFDerivAt (fun r : ℝ³ ↦ ‖r - A‖ ^ 2) (0 : ℝ³ →L[ℝ] ℝ) A := by
    simpa using ((hasFDerivAt_id A).sub_const A).norm_sq
  have he := ((h.const_mul (-α)).exp).fderiv
  rw [show primitiveCartesianGaussian 0 0 0 α A = (fun r ↦ Real.exp (-α * ‖r - A‖ ^ 2)) from
    funext fun r ↦ by simp [primitiveCartesianGaussian]]
  simpa using he


/-- A contraction with arbitrary real parameters is smooth, hence continuous in position. -/
theorem contracted_contDiff {K : ℕ} (l m n : ℕ) (α d N : Fin K → ℝ) (A : ℝ³) :
    ContDiff ℝ ∞ (contractedCartesianGaussian l m n α d N A) := by
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (primitive_contDiff l m n (α k) A)

/-- If `0 < K` and every primitive exponent is positive, the absolute value of the
contraction is bounded by `C * exp (-c * ‖r - A‖²)` for some positive `c,C`. -/
theorem contracted_gaussian_bound {K : ℕ} (hK : 0 < K) (l m n : ℕ) (α d N : Fin K → ℝ)
    (hα : ∀ k, 0 < α k) (A : ℝ³) : ∃ c > 0, ∃ C > 0, ∀ r,
      |contractedCartesianGaussian l m n α d N A r| ≤ C * Real.exp (-c * ‖r - A‖ ^ 2) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ α ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let c := α i / 2
  have hc : 0 < c := half_pos (hα i)
  have hβ (k : Fin K) : 0 < α k - c := by
    have := hi k (Finset.mem_univ _)
    dsimp [c]
    linarith [hα i]
  obtain ⟨f, hf⟩ := contracted_schwartz l m n (fun k ↦ α k - c) d N hβ A
  refine ⟨c, hc, _, add_pos_of_nonneg_of_pos (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f)
    zero_lt_one, fun r ↦ ?_⟩
  have heq : contractedCartesianGaussian l m n α d N A r = f r * Real.exp (-c * ‖r - A‖ ^ 2) := by
    rw [congrFun hf r, contractedCartesianGaussian, contractedCartesianGaussian, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [primitiveCartesianGaussian, mul_assoc, ← Real.exp_add]
    ring_nf
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  exact (f.norm_le_seminorm ℝ r).trans (by linarith)

private def nearKernel (x : ℝ³) : ℝ :=
  (Metric.ball (0 : ℝ³) 1).indicator (fun y : ℝ³ ↦ ‖y‖⁻¹) x

private theorem nearKernel_integrable : Integrable nearKernel := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
  apply (integrableOn_fun_norm_addHaar volume (f := fun t : ℝ ↦ t⁻¹)).2
  have h : IntegrableOn (fun t : ℝ ↦ t) (Set.Ioo 0 1) :=
    continuous_id.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  apply h.congr_fun _ measurableSet_Ioo
  intro t ht
  simp [sq, ht.1.ne']

private theorem kernel_majorant (f : 𝓢(ℝ³, ℝ)) (x z : ℝ³) :
    ‖f x * ‖z‖⁻¹‖ ≤ SchwartzMap.seminorm ℝ 0 0 f * nearKernel z + ‖f x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  by_cases hz : z ∈ Metric.ball 0 1
  · rw [nearKernel, Set.indicator_of_mem hz]
    exact (mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ x) (by positivity)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · rw [nearKernel, Set.indicator_of_notMem hz, mul_zero, zero_add]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀
      (le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)))

private theorem density_schwartz (f g : 𝓢(ℝ³, ℝ)) :
    ∃ h : 𝓢(ℝ³, ℝ), ∀ x, h x = f x * g x :=
  ⟨SchwartzMap.smulLeftCLM ℝ (⇑f) g, fun x ↦ SchwartzMap.smulLeftCLM_apply_apply
    f.hasTemperateGrowth g x⟩

/-- For two real Schwartz orbitals (in particular positive-exponent contractions) and any
nucleus `A`, the nuclear-attraction integrand is absolutely integrable on three-space.
The total inverse is zero at the nucleus, a set of volume zero. -/
theorem nuclearAttraction_integrable (f g : 𝓢(ℝ³, ℝ)) (A : ℝ³) :
    Integrable (fun x ↦ f x * g x * ‖x - A‖⁻¹) := by
  obtain ⟨h, hh⟩ := density_schwartz f g
  have hM := ((nearKernel_integrable.comp_sub_right A).const_mul (SchwartzMap.seminorm ℝ 0 0 h)).add
    h.integrable.norm
  apply hM.mono' (((f.continuous.mul g.continuous).measurable.mul
    (continuous_id.sub continuous_const).norm.measurable.inv).aestronglyMeasurable)
  filter_upwards with x
  change ‖f x * g x * ‖x - A‖⁻¹‖ ≤ _ * nearKernel (x - A) + ‖h x‖
  rw [← hh]
  exact kernel_majorant h x (x - A)

private theorem kernel_uniform (h : 𝓢(ℝ³, ℝ)) (x : ℝ³) :
    Integrable (fun y ↦ h y * ‖x - y‖⁻¹) ∧
    ∫ y, ‖h y * ‖x - y‖⁻¹‖ ≤
      SchwartzMap.seminorm ℝ 0 0 h * (∫ z, nearKernel z) + ∫ y, ‖h y‖ := by
  let B := SchwartzMap.seminorm ℝ 0 0 h
  have hB := (nearKernel_integrable.comp_sub_left x).const_mul B
  have hM := hB.add h.integrable.norm
  have hmeas : Measurable (fun y ↦ h y * ‖x - y‖⁻¹) :=
    h.continuous.measurable.mul (continuous_const.sub continuous_id).norm.measurable.inv
  have hle := Filter.Eventually.of_forall (f := ae volume) fun y ↦ kernel_majorant h y (x - y)
  refine ⟨hM.mono' hmeas.aestronglyMeasurable hle, ?_⟩
  calc
    _ ≤ ∫ y, B * nearKernel (x - y) + ‖h y‖ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hM hle
    _ = _ := by rw [integral_add hB h.integrable.norm, integral_const_mul,
                     integral_sub_left_eq_self nearKernel volume x]

/-- For four real Schwartz orbitals (hence for any four physical Cartesian contractions),
the two-electron Coulomb integrand is absolutely integrable on the product of two copies
of three-space. No separation of the orbital centres is assumed. -/
theorem electronRepulsion_integrable (f g h j : 𝓢(ℝ³, ℝ)) :
    Integrable (fun p : ℝ³ × ℝ³ ↦ (f p.1 * g p.1) * (h p.2 * j p.2 * ‖p.1 - p.2‖⁻¹)) := by
  obtain ⟨a, ha⟩ := density_schwartz f g
  obtain ⟨b, hb⟩ := density_schwartz h j
  simp_rw [← ha, ← hb]
  rw [Measure.volume_eq_prod]
  have hm : Measurable (fun p : ℝ³ × ℝ³ ↦ a p.1 * (b p.2 * ‖p.1 - p.2‖⁻¹)) :=
    (a.continuous.comp continuous_fst).measurable.mul
      ((b.continuous.comp continuous_snd).measurable.mul (continuous_fst.sub continuous_snd
        |>.norm.measurable.inv))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Filter.Eventually.of_forall fun x ↦ ((kernel_uniform b x).1.const_mul (a x)), ?_⟩
  let C := SchwartzMap.seminorm ℝ 0 0 b * (∫ z, nearKernel z) + ∫ y, ‖b y‖
  apply (a.integrable.norm.mul_const C).mono' hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards with x
  change ‖∫ y, ‖a x * (b y * ‖x - y‖⁻¹)‖‖ ≤ ‖a x‖ * C
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [norm_mul (a x), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (kernel_uniform b x).2 (norm_nonneg (a x))

private theorem polynomial_temperate {𝕜 : Type*} [RCLike 𝕜] (P : MvPolynomial (Fin 3) 𝕜) :
    (fun r : ℝ³ ↦ MvPolynomial.eval (fun i ↦ (r i : 𝕜)) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (show (fun _ : ℝ³ ↦ c).HasTemperateGrowth by fun_prop)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((RCLike.ofRealCLM (K := 𝕜)).hasTemperateGrowth.comp
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasTemperateGrowth)

/-- Let the angular factor be the restriction to the unit sphere of a real or complex
homogeneous polynomial `P` of degree `ℓ`. Solid harmonics are a special case; harmonicity is
not required. If `n - 1 = ℓ + 2*q` for some `q : ℕ`, the radial power minus `ℓ` is a
nonnegative even integer. For `ζ > 0` and real `N`, the orbital with radial factor
`N * ρ^(n-1) * exp (-ζ*ρ²)` extends across zero as a Schwartz function. The angular formula
holds off the origin. -/
theorem spherical_schwartz_of_solid {𝕜 : Type*} [RCLike 𝕜] (P : MvPolynomial (Fin 3) 𝕜)
    {ℓ : ℕ} {q : ℕ} (hP : P.IsHomogeneous ℓ) (N : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ f : 𝓢(ℝ³, 𝕜), ∀ r ≠ 0, f r = (N * ‖r‖ ^ (ℓ + 2 * q) * Real.exp (-ζ * ‖r‖ ^ 2)) •
      MvPolynomial.eval (fun i ↦ ((‖r‖⁻¹ * r i : ℝ) : 𝕜)) P := by
  obtain ⟨g, hg⟩ := gaussian_schwartz hζ 0
  let p (r : ℝ³) := ((N * (‖r‖ ^ 2) ^ q : ℝ) : 𝕜) * MvPolynomial.eval (fun i ↦ (r i : 𝕜)) P
  have hp₀ : (fun r : ℝ³ ↦ N * (‖r‖ ^ 2) ^ q).HasTemperateGrowth :=
    (show (fun _ : ℝ³ ↦ N).HasTemperateGrowth by fun_prop).mul
      ((Function.hasTemperateGrowth_norm_sq ℝ³).pow q)
  have hp : p.HasTemperateGrowth :=
    ((RCLike.ofRealCLM (K := 𝕜)).hasTemperateGrowth.comp hp₀).mul (polynomial_temperate P)
  refine ⟨SchwartzMap.smulLeftCLM 𝕜 p (g.postcompCLM RCLike.ofRealCLM), fun r hr ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hp, SchwartzMap.postcompCLM_apply,
    RCLike.ofRealCLM_apply, hg, sub_zero, RCLike.real_smul_eq_coe_mul]
  have he := hP.eval_smul ((‖r‖⁻¹ : ℝ) : 𝕜) (fun i ↦ (r i : 𝕜))
  simp only [Pi.smul_def, smul_eq_mul, RCLike.ofReal_inv] at he
  simp only [RCLike.ofReal_mul, he, smul_eq_mul, p, pow_add, pow_mul, RCLike.ofReal_pow,
    RCLike.ofReal_inv, inv_pow]
  field_simp [RCLike.ofReal_eq_zero.not.mpr (norm_ne_zero_iff.mpr hr)]

/-- The `n = 2, ℓ = 0` spherical radial factor times any nonzero constant angular value
is not differentiable at the origin, for every real exponent (including positive ones). -/
theorem spherical_two_s_not_differentiable (ζ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun r : ℝ³ ↦ ‖r‖ * (c * Real.exp (-ζ * ‖r‖ ^ 2))) 0 := by
  intro h
  let w (r : ℝ³) := c * Real.exp (-ζ * ‖r‖ ^ 2)
  have hw : DifferentiableAt ℝ w 0 := by
    have hs : DifferentiableAt ℝ (fun r : ℝ³ ↦ ‖r‖ ^ 2) 0 :=
      (Function.hasTemperateGrowth_norm_sq ℝ³).1.differentiable (by simp) 0
    dsimp [w]
    fun_prop
  have hw₀ (r : ℝ³) : w r ≠ 0 := mul_ne_zero hc (Real.exp_ne_zero _)
  have hd := h.fun_mul (hw.fun_inv (hw₀ 0))
  apply not_differentiableAt_norm_zero ℝ³
  convert hd using 1
  funext r
  exact (mul_inv_cancel_right₀ (hw₀ r) ‖r‖).symm

/-- Shell degree is not an angular-momentum eigenvalue assertion: `x²` is not an eigenvector
of the squared orbital angular momentum on Cartesian polynomials (in units `ℏ = 1`).
Here `J i j = xᵢ ∂ⱼ - xⱼ ∂ᵢ`; the angular operator is the negative sum of their squares. -/
theorem cartesian_x_sq_not_angular_eigenvector :
    let J (i j : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :=
      MvPolynomial.X i * MvPolynomial.pderiv j p - MvPolynomial.X j * MvPolynomial.pderiv i p
    let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2
    ¬ ∃ c : ℝ, -(J 0 1 (J 0 1 p) + J 0 2 (J 0 2 p) + J 1 2 (J 1 2 p)) =
      MvPolynomial.C c * p := by
  dsimp only
  rintro ⟨c, hc⟩
  have hv := congrArg (MvPolynomial.eval ![(0 : ℝ), 1, 0]) hc
  norm_num [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul,
    Pi.single_apply] at hv

end Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

end
