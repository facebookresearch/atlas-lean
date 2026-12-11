/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RiemannThetaBound

/-!
# Gaussian winding probabilities

An angle is represented by any real lift in each coordinate. A change of lift permutes the
integer winding vectors. The sums below use the ordinary multivariate Gaussian density, in
radians (period `2π`), not a Gaussian on the covering space with unit lattice spacing.
-/

@[expose] public section

open Matrix WithLp

namespace ProbabilityTheory.AngularGaussian

variable {p : ℕ}

/-- For real angle coordinates `x` and an integer winding vector `k`, the corresponding lift is
`x + 2πk`, coordinate by coordinate. No principal representative is required.

Sources: García-Portugués et al., *Toroidal Diffusions and Protein Structure Evolution*,
arXiv:1804.00285v2, §2, Definition 1 and the winding decomposition following it. -/
noncomputable def liftAngle (x : Fin p → ℝ) (k : Fin p → ℤ) : Fin p → ℝ :=
  x + (2 * Real.pi) • (Int.cast ∘ k)

/-- Lifting real angle coordinates `x` first by integer windings `k` and then `m` adds their
winding vectors: the result is `x + 2π(k+m)`.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, lifted from Definition 1. -/
theorem liftAngle_add (x : Fin p → ℝ) (k m : Fin p → ℤ) :
    liftAngle (liftAngle x k) m = liftAngle x (k + m) := by
  ext i
  simp [liftAngle, mul_add, add_assoc]

/-- The sum of the Gaussian density of mean `μ` and covariance `C` at all lifts `x+2πk` of
`x`. For positive definite `C` this is the wrapped normal density. Outside that domain this is
only the formula using the totalized multivariate Gaussian density and real infinite sum.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, definition just before (8). -/
noncomputable def wrappedNormalDensity (μ : Fin p → ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) : ℝ :=
  ∑' k, MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle x k))

/-- For positive definite covariance `C`, any real mean `μ` and angle representative `x`,
the sum of the Euclidean Gaussian densities at `x+2πk`, `k ∈ ℤᵖ`, converges.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, wrapped normal sum before (8);
convergence derived here from the positive-definite lattice Gaussian bound. -/
theorem summable_liftDensity (μ x : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosDef) :
    Summable fun k : Fin p → ℤ =>
      MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle x k)) := by
  let r := 2 * Real.pi
  have hr : 0 < r := mul_pos two_pos Real.pi_pos
  let b : Fin p → ℝ := fun i => (x i - μ i) / r
  have hs := Javanpeykar.summable_exp_neg_pi_quadForm (hC.inv.smul hr) b
  refine (hs.mul_left (((Real.sqrt r) ^ Fintype.card (Fin p))⁻¹ * (Real.sqrt C.det)⁻¹)).congr ?_
  intro k
  let u : Fin p → ℝ := fun i => (k i : ℝ) + b i
  have he : liftAngle x k - μ = r • u := by
    ext i
    simp only [liftAngle, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, u, b]
    change x i + r * (k i : ℝ) - μ i = r * ((k i : ℝ) + (x i - μ i) / r)
    field_simp [hr.ne']
    ring
  change _ * Real.exp (-Real.pi * (u ⬝ᵥ (r • C⁻¹) *ᵥ u)) =
    _ * Real.exp (-((liftAngle x k - μ) ⬝ᵥ C⁻¹ *ᵥ (liftAngle x k - μ)) / 2)
  simp only [he, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, r]
  ring_nf

private theorem liftDensity_pos (μ x : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) (k : Fin p → ℤ) :
    0 < MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle x k)) := by
  unfold MetaMathlibExt.multivariateGaussianPDFReal
  have := hC.det_pos
  positivity

/-- With positive definite `C`, the wrapped Gaussian of mean `μ` is positive at every lift `x`.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, denominator of (8). -/
theorem wrappedNormalDensity_pos (μ x : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) : 0 < wrappedNormalDensity μ C x :=
  (summable_liftDensity μ x hC).tsum_pos (fun k => (liftDensity_pos μ x hC k).le) 0
    (liftDensity_pos μ x hC 0)

/-- For every `μ,C,x`, shifting `x` by `2πk` leaves its Gaussian lattice sum unchanged, also
for the totalized series when `C` is not positive definite.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, wrapped normal sum before (8). -/
theorem wrappedNormalDensity_lift (μ : Fin p → ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (k : Fin p → ℤ) :
    wrappedNormalDensity μ C (liftAngle x k) = wrappedNormalDensity μ C x := by
  unfold wrappedNormalDensity
  simp only [liftAngle_add]
  exact (Equiv.addLeft k).tsum_eq (fun m : Fin p → ℤ =>
    MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle x m)))

/-- For mean `μ`, covariance `C`, angle `x` and integer winding `k`, the winding weight is the
Gaussian density at `x + 2πk` divided by the sum over all lifts. Positive definite covariance
gives probability weights; otherwise division and the series are totalized.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, equation (8). -/
noncomputable def windingWeight (μ : Fin p → ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (k : Fin p → ℤ) : ℝ :=
  MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C (toLp 2 (liftAngle x k)) /
    wrappedNormalDensity μ C x

/-- For positive definite covariance `C`, all the winding weights of the Gaussian with mean `μ`
at angle `x` are strictly positive, and their sum over `ℤᵖ` is one.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, equation (8); §2.2.2, equation (12). -/
theorem windingWeight_probability (μ x : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) : (∀ k, 0 < windingWeight μ C x k) ∧ HasSum (windingWeight μ C x) 1 := by
  have hx := wrappedNormalDensity_pos μ x hC
  refine ⟨fun k => div_pos (liftDensity_pos μ x hC k) hx, ?_⟩
  have hs := (summable_liftDensity μ x hC).hasSum.div_const (wrappedNormalDensity μ C x)
  change HasSum (windingWeight μ C x)
    (wrappedNormalDensity μ C x / wrappedNormalDensity μ C x) at hs
  rwa [div_self hx.ne'] at hs

open MeasureTheory
open scoped ENNReal

private abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- The fundamental angular cell consists of the vectors `x` all of whose coordinates lie in
`[-π,π)`. The positive endpoint is omitted in every coordinate.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2, Definition 1. -/
def angleCell (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ i, x i ∈ Set.Ico (-Real.pi) Real.pi}

private lemma measurableSet_cell : MeasurableSet (angleCell p) := by
  unfold angleCell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico

private noncomputable def shift (k : Fin p → ℤ) : E p :=
  toLp 2 ((2 * Real.pi) • (Int.cast ∘ k))

private lemma mod_shift (x : E p) (hx : x ∈ angleCell p) (k : Fin p → ℤ) (i : Fin p) :
    toIcoMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) ((x + shift k) i) = x i := by
  change toIcoMod _ _ (x i + 2 * Real.pi * (k i : ℝ)) = x i
  rw [mul_comm (2 * Real.pi), ← zsmul_eq_mul, toIcoMod_add_zsmul, toIcoMod_eq_self]
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hx i

private lemma disjoint_shifts : Pairwise (Function.onFun Disjoint fun k : Fin p → ℤ =>
    (fun x => x + shift k) '' angleCell p) := by
  intro k m hne
  rw [Function.onFun, Set.disjoint_left]
  rintro y ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  apply hne
  change v + shift m = u + shift k at he
  have huv : v = u := by
    ext i
    rw [← mod_shift v hv m i, he, mod_shift u hu k i]
  subst v
  have hs := add_left_cancel he
  funext i
  have hi := congrArg (fun z : E p => z i) hs
  change 2 * Real.pi * (m i : ℝ) = 2 * Real.pi * (k i : ℝ) at hi
  exact_mod_cast (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hi).symm

private lemma shifts_cover :
    (⋃ k : Fin p → ℤ, (fun x => x + shift k) '' angleCell p) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  have hr : 0 < 2 * Real.pi := by positivity
  refine Set.mem_iUnion.mpr ⟨fun i => toIcoDiv hr (-Real.pi) (y i), ?_⟩
  refine ⟨toLp 2 (fun i => toIcoMod hr (-Real.pi) (y i)), ?_, ?_⟩
  · intro i
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      toIcoMod_mem_Ico hr (-Real.pi) (y i)
  · ext i
    change toIcoMod hr (-Real.pi) (y i) + 2 * Real.pi * (toIcoDiv hr (-Real.pi) (y i) : ℝ) = y i
    simpa only [zsmul_eq_mul, mul_comm (2 * Real.pi)] using
      toIcoMod_add_toIcoDiv_zsmul hr (-Real.pi) (y i)

private lemma measurable_gaussianPDF (μ : Fin p → ℝ) (C : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C) := by
  unfold MetaMathlibExt.multivariateGaussianPDFReal
  fun_prop

/-- For positive definite `C`, real mean `μ`, and any measurable nonnegative extended-real
function `g` on the covering space, integrate the winding average `∑ₖ wₖ(x) g(x+2πk)` against
the wrapped Gaussian on `[-π,π)ᵖ`. The result is exactly the integral of `g` against `N(μ,C)`.
This disintegration identifies the weights as conditional winding probabilities without assuming
that the test function is periodic.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, (8), and §2.2.2, (12);
the integral identity is derived here by tiling the covering space. -/
theorem lintegral_windingWeight (μ : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) {g : EuclideanSpace ℝ (Fin p) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in angleCell p, ENNReal.ofReal (wrappedNormalDensity μ C (ofLp x)) *
      ∑' k, ENNReal.ofReal (windingWeight μ C (ofLp x) k) * g (toLp 2 (liftAngle (ofLp x) k)) =
      ∫⁻ x, g x ∂multivariateGaussian (toLp 2 μ) C := by
  let φ := MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C
  have hm : Measurable φ := measurable_gaussianPDF μ C
  have hterm (k : Fin p → ℤ) : Measurable fun x : E p =>
      ENNReal.ofReal (φ (x + shift k)) * g (x + shift k) :=
    (ENNReal.measurable_ofReal.comp (hm.comp (measurable_add_const _))).mul
      (hg.comp (measurable_add_const _))
  have hsum (x : E p) : ENNReal.ofReal (wrappedNormalDensity μ C (ofLp x)) *
      (∑' k, ENNReal.ofReal (windingWeight μ C (ofLp x) k) * g (toLp 2 (liftAngle (ofLp x) k))) =
      ∑' k : Fin p → ℤ, ENNReal.ofReal (φ (x + shift k)) * g (x + shift k) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    rw [← mul_assoc, ← ENNReal.ofReal_mul (wrappedNormalDensity_pos μ (ofLp x) hC).le]
    have hx := (wrappedNormalDensity_pos μ (ofLp x) hC).ne'
    have hc : wrappedNormalDensity μ C (ofLp x) * windingWeight μ C (ofLp x) k =
        MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 μ) C
          (toLp 2 (liftAngle (ofLp x) k)) := by
      unfold windingWeight
      field_simp [hx]
    rw [hc]
    rfl
  let S := fun k : Fin p → ℤ => (fun x => x + shift k) '' angleCell p
  have hemb (k : Fin p → ℤ) : MeasurableEmbedding (fun x : E p => x + shift k) :=
    (MeasurableEquiv.addRight (shift k)).measurableEmbedding
  have hsm (k) : MeasurableSet (S k) := (hemb k).measurableSet_image.mpr measurableSet_cell
  have changeVar (k : Fin p → ℤ) :
      ∫⁻ x in angleCell p, ENNReal.ofReal (φ (x + shift k)) * g (x + shift k) =
        ∫⁻ y in S k, ENNReal.ofReal (φ y) * g y :=
    (measurePreserving_add_right volume (shift k)).setLIntegral_comp_emb (hemb k)
      (fun y => ENNReal.ofReal (φ y) * g y) (angleCell p)
  simp_rw [hsum]
  rw [lintegral_tsum (fun k => (hterm k).aemeasurable)]
  simp_rw [changeVar]
  change ∑' k, ∫⁻ y in S k, ENNReal.ofReal (φ y) * g y = _
  rw [← lintegral_iUnion hsm disjoint_shifts]
  change ∫⁻ y in ⋃ k : Fin p → ℤ, (fun x => x + shift k) '' angleCell p,
    ENNReal.ofReal (φ y) * g y = _
  rw [shifts_cover, Measure.restrict_univ, MetaMathlibExt.multivariateGaussian_eq_withDensity _ hC]
  exact (lintegral_withDensity_eq_lintegral_mul volume (ENNReal.measurable_ofReal.comp hm) hg).symm

/-- For any positive definite covariance `C`, real mean `μ` and nonnegative extended-real
measurable test `g` unchanged by each coordinate winding `x ↦ x + 2πk`, integrating `g` against
the wrapped density on `[-π,π)ᵖ` gives its integral against the Euclidean Gaussian `N(μ,C)`.

Sources: García-Portugués et al., arXiv:1804.00285v2, §2.1, wrapped normal density before (8). -/
theorem lintegral_wrappedNormalDensity (μ : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) {g : EuclideanSpace ℝ (Fin p) → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ x k, g (toLp 2 (liftAngle (ofLp x) k)) = g x) :
    ∫⁻ x in angleCell p, ENNReal.ofReal (wrappedNormalDensity μ C (ofLp x)) * g x =
      ∫⁻ x, g x ∂multivariateGaussian (toLp 2 μ) C := by
  have h (x : E p) : ∑' k, ENNReal.ofReal (windingWeight μ C (ofLp x) k) = 1 := by
    have hw := windingWeight_probability μ (ofLp x) hC
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hw.1 k).le) hw.2.summable, hw.2.tsum_eq,
      ENNReal.ofReal_one]
  simpa only [hper, ENNReal.tsum_mul_right, h, one_mul] using lintegral_windingWeight μ hC hg

end ProbabilityTheory.AngularGaussian
