/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DiscreteGaussianFreeField
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Distributions.GaussianDensity

/-! # Green covariance of a discrete Dirichlet field -/

open MeasureTheory ProbabilityTheory Matrix Finset WithLp
open scoped BigOperators Matrix

namespace WantedExt.Probability.DiscreteGaussianFreeField

-- Two positive multiples of the same density cannot both have mass one unless they agree.
private lemma eq_of_proportional_densities {E : Type*} [MeasurableSpace E]
    {m μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : E → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : μ = m.withDensity (fun x ↦ ENNReal.ofReal (a * p x)))
    (hν : ν = m.withDensity (fun x ↦ ENNReal.ofReal (b * p x))) : μ = ν := by
  let r := ENNReal.ofReal (a / b)
  have prop : μ = r • ν := by
    rw [hμ, hν, ← withDensity_smul' r _ ENNReal.ofReal_ne_top]
    congr 1; funext x; change _ = r * ENNReal.ofReal (b * p x)
    rw [show a * p x = (a / b) * (b * p x) by field_simp, ENNReal.ofReal_mul (div_pos ha hb).le]
  have mass := congrArg (fun ρ : Measure E ↦ ρ Set.univ) prop
  have hr : r = 1 := by simpa only [smul_apply, measure_univ, smul_eq_mul, mul_one] using mass.symm
  simpa only [hr, one_smul] using prop

-- In an orthonormal eigenbasis each heat mode integrates to the reciprocal eigenvalue.
private lemma heat_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (i j : ι) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((-t) • A) i j) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp ((-t) • A) i j) = A⁻¹ i j := by
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have hd (k : ι) : 0 < d k := hA.eigenvalues_pos k
  have hu : IsUnit U := Unitary.isUnit_coe
  have hstar : star U = U⁻¹ := (Matrix.inv_eq_left_inv
    (Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary)).symm
  have spec : A = U * diagonal d * U⁻¹ := by
    rw [← hstar]
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.isHermitian.spectral_theorem
  have extract (v : ι → ℝ) : (U * diagonal v * U⁻¹) i j =
      ∑ k, U i k * v k * U⁻¹ k j := by rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
  have mode (t : ℝ) : NormedSpace.exp ((-t) • A) i j =
      ∑ k, U i k * Real.exp ((-d k) * t) * U⁻¹ k j := by
    have scale : (-t) • A = U * diagonal ((-t) • d) * U⁻¹ := by
      rw [spec, diagonal_smul, ← Matrix.smul_mul, Matrix.mul_smul]
    rw [scale, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, extract, Pi.exp_def]
    apply Finset.sum_congr rfl; intro k _
    simp only [Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]; ring_nf
  have oneMode (k : ι) : IntegrableOn (fun t : ℝ ↦ U i k * Real.exp ((-d k) * t) * U⁻¹ k j)
      (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hA.eigenvalues_pos k)) 0).const_mul _).mul_const _
  simp_rw [mode]; refine ⟨integrable_finsetSum _ (fun k _ ↦ oneMode k), ?_⟩
  rw [integral_finsetSum _ (fun k _ ↦ oneMode k)]
  have inv : A⁻¹ = U * diagonal (fun k ↦ (d k)⁻¹) * U⁻¹ := by
    have unit : IsUnit d := Pi.isUnit_iff.mpr fun k ↦ (hd k).ne'.isUnit
    have pointwise : Ring.inverse d = fun k ↦ (d k)⁻¹ := by
      funext k; simpa only [Pi.evalMonoidHom_apply, Ring.inverse_eq_inv] using
        unit.map_ringInverse (Pi.evalMonoidHom (fun _ : ι ↦ ℝ) k)
    rw [spec, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hu),
      Matrix.inv_diagonal, pointwise, Matrix.mul_assoc]
  rw [inv, extract]; apply Finset.sum_congr rfl; intro k _
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr
    (hd k))]; simp

/-- **Green-function covariance of the discrete Gaussian free field.** On a finite connected
weighted graph with positive symmetric edge conductances and a nonempty boundary, suppose
an interior field has density proportional to $\exp(-\mathcal E(\tilde h)/2)$ relative to
Lebesgue measure on its interior coordinates, where $\tilde h$ extends $h$ by zero.
Let $A$ be the interior block of the negative conductance Laplacian. The covariance at
interior vertices $i,j$ is $A^{-1}(i,j)$. It also equals the integral over positive times
of the integrable killed heat kernel $e^{-tA}(i,j)$.

Source: N. Berestycki and E. Powell, *Gaussian free field and Liouville quantum gravity*,
[§1.1, Proposition 1.2(1) and (1.2), pp. 12–14](https://arxiv.org/pdf/2404.16642v2#page=12),
identify the inverse with the integrated heat kernel for the walk with edge jump rates
$c_{xy}$. [Definition 1.5, p. 15](https://arxiv.org/pdf/2404.16642v2#page=15), defines the
field by its Green covariance; [Theorem 1.8, p. 17](https://arxiv.org/pdf/2404.16642v2#page=17),
gives the proportional density of that law. Here the covariance is recovered from the
proportional density of an arbitrary probability law. -/
public theorem covariance_eq_green {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (c : V → V → ℝ)
    (hsym : ∀ x y, G.Adj x y → c x y = c y x) (hpos : ∀ x y, G.Adj x y → 0 < c x y)
    (B : Finset V) (hB : B.Nonempty) (μ : Measure (Interior B → ℝ)) [IsProbabilityMeasure μ]
    (density : ∃ a : ℝ, 0 < a ∧ μ = volume.withDensity (fun h ↦ ENNReal.ofReal
      (a * Real.exp (-energy G c (zeroExtension B h) / 2)))) (i j : Interior B) :
    let A := dirichletLaplacian G c B
    cov[fun h ↦ h i, fun h ↦ h j; μ] = A⁻¹ i j ∧
      IntegrableOn (fun t : ℝ ↦ NormedSpace.exp ((-t) • A) i j) (Set.Ioi 0) ∧
      cov[fun h ↦ h i, fun h ↦ h j; μ] =
        ∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp ((-t) • A) i j := by
  intro A
  classical
  obtain ⟨a, ha, hμ⟩ := density
  have proper : B ≠ univ := fun e ↦ i.property ((Finset.eq_univ_iff_forall.mp e) i.val)
  obtain ⟨he, hact, _, pos, _⟩ := discreteGaussianFreeField G hc c hsym hpos B hB proper
  have hA : A.PosDef := pos
  have quad (h : Interior B → ℝ) : energy G c (zeroExtension B h) = h ⬝ᵥ A *ᵥ h := by
    rw [he _ (fun x hx ↦ by simp [zeroExtension, hx]), show A *ᵥ h = _ from hact h]
    exact sum_congr rfl fun x _ ↦ by simp [zeroExtension, x.property]
  let e := (MeasurableEquiv.toLp 2 (Interior B → ℝ)).symm
  let ν := (multivariateGaussian (0 : EuclideanSpace ℝ (Interior B)) A⁻¹).map e
  let b := ((√(2 * Real.pi)) ^ Fintype.card (Interior B))⁻¹ * (√A⁻¹.det)⁻¹
  have hb : 0 < b := by dsimp [b]; have := hA.inv.det_pos; positivity
  have hEq : μ = ν := by
    refine eq_of_proportional_densities ha hb hμ ?_
    dsimp only [ν]
    rw [MetaMathlibExt.multivariateGaussian_eq_withDensity 0 hA.inv,
      MetaMathlibExt.map_withDensity_measurableEquiv,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).map_eq]
    congr 1; funext h
    simp [MetaMathlibExt.multivariateGaussianPDFReal, b, e, quad,
      Matrix.nonsing_inv_nonsing_inv A hA.det_pos.ne'.isUnit]
  have cv : cov[fun h ↦ h i, fun h ↦ h j; ν] = A⁻¹ i j := by
    rw [show ν = _ from rfl, covariance_map_equiv]
    exact covariance_eval_multivariateGaussian hA.inv.posSemidef i j
  obtain ⟨ht, hint⟩ := heat_integral hA i j
  rw [hEq]; exact ⟨cv, ht, cv.trans hint.symm⟩

end WantedExt.Probability.DiscreteGaussianFreeField
