/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import MathlibExt.Probability.KernelMeanEmbedding

/-!
# Oriented varifold kernel distance between curves

For ordered endpoints an oriented arc is integrated with **positive arc length**, not signed
velocity: orientation is recorded by the unit tangent supplied to the test function. Reversing
only the integration limits negates the interval integral. The kernel distance is a
pseudometric on parametrizations, since even distinct parametrizations can represent the same arc.

## References

* E. Maignant, T. Conrad and C. von Tycowicz, *Tree inference with varifold distances*, GSI 2025,
  290–299, §3, equations (3)–(7), <https://doi.org/10.1007/978-3-032-03921-7_30>.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric NormedSpace Filter
open MathlibExt.Analysis.InnerProductSpace.PositiveDefiniteKernel
open MathlibExt.Probability.KernelMeanEmbedding
open scoped RealInnerProductSpace Topology

namespace OrientedVarifold

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For a nonzero vector in a real normed space, its unit direction is `v / ‖v‖`, as a point
of the unit sphere.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
def direction (v : E) (hv : v ≠ 0) : sphere (0 : E) 1 :=
  ⟨normalize v, by simpa [mem_sphere] using norm_normalize hv⟩

/-- For a test function `f` on position and unit tangent with values in a real normed space,
its arc-length density at position `x` and velocity `v` in a real normed space is
`‖v‖ • f (x, v / ‖v‖)` for `v ≠ 0`, and zero at rest.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
def density (f : E × sphere (0 : E) 1 → F) (x v : E) : F := by
  classical
  exact if hv : v = 0 then 0 else ‖v‖ • f (x, direction v hv)

/-- At a unit velocity the density of any normed-space-valued test is its value, with no
speed factor. The position is arbitrary in the same real normed space as the velocity.
Sources: derived from Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equation (3). -/
theorem density_unit (f : E × sphere (0 : E) 1 → F) (x : E) (t : sphere (0 : E) 1) :
    density f x t = f (x, t) := by
  classical
  have ht : ‖(t : E)‖ = 1 := by simp
  have hn : (t : E) ≠ 0 := by intro h; simp [h] at ht
  have he : direction (t : E) hn = t := Subtype.ext (normalize_eq_self_of_norm_eq_one ht)
  simp [density, hn, he, ht]

/-- The oriented varifold integral along `c : ℝ → E` from `a` to `b`, with a test function on
positions and unit tangents valued in a real normed space. On a regular differentiable arc with
`a ≤ b` this integrates the test against positive arc length. Stationary points contribute zero;
if `b < a`, the integral is the negative of that on `[b,a]`. The integral is zero when the
density is not interval integrable or when the target space is not complete.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(4). -/
def arcIntegral (c : ℝ → E) (a b : ℝ) (f : E × sphere (0 : E) 1 → F) : F :=
  ∫ s in a..b, density f (c s) (deriv c s)

private theorem density_smul_pos (f : E × sphere (0 : E) 1 → F) (x v : E) {r : ℝ} (hr : 0 < r) :
    density f x (r • v) = r • density f x v := by
  classical
  by_cases hv : v = 0
  · simp [density, hv]
  · have hrv : r • v ≠ 0 := smul_ne_zero hr.ne' hv
    have he : direction (r • v) hrv = direction v hv :=
      Subtype.ext (normalize_smul_of_pos hr v)
    simp [density, hv, hrv, he, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]

private theorem density_neg (f : E × sphere (0 : E) 1 → F) (x v : E) :
    density f x (-v) = density (fun p => f (p.1, -p.2)) x v := by
  classical
  by_cases hv : v = 0
  · simp [density, hv]
  · have hn : -v ≠ 0 := neg_ne_zero.mpr hv
    have he : direction (-v) hn = -direction v hv := Subtype.ext (normalize_neg v)
    simp [density, hv, hn, he]

/-- An increasing differentiable change of parameter leaves the varifold integral unchanged:
`c ∘ g` on `[a,b]` gives `c` on `[g a,g b]`. The derivative of `g` is positive throughout the
unordered interval, and `c` is differentiable at each of its images. The test is arbitrary.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, after (3). -/
theorem arcIntegral_comp_increasing (c : ℝ → E) (g : ℝ → ℝ) {a b : ℝ}
    (hg : ∀ s ∈ uIcc a b, DifferentiableAt ℝ g s)
    (hpos : ∀ s ∈ uIcc a b, 0 < deriv g s)
    (hc : ∀ s ∈ uIcc a b, DifferentiableAt ℝ c (g s)) (f : E × sphere (0 : E) 1 → F) :
    arcIntegral (c ∘ g) a b f = arcIntegral c (g a) (g b) f := by
  unfold arcIntegral
  calc
    _ = ∫ s in a..b, deriv g s • ((fun u => density f (c u) (deriv c u)) ∘ g) s := by
      apply intervalIntegral.integral_congr
      intro s hs
      change density f (c (g s)) (deriv (c ∘ g) s) =
        deriv g s • density f (c (g s)) (deriv c (g s))
      rw [((hc s hs).hasDerivAt.scomp s (hg s hs).hasDerivAt).deriv]
      exact density_smul_pos _ _ _ (hpos s hs)
    _ = _ := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (Ioo_subset_Icc_self hs)).hasDerivAt)
      (fun s hs => (hpos s (Ioo_subset_Icc_self hs)).le)

/-- Reversing the parameter interchanges the endpoints and negates the tangent argument of the
arbitrary test function, without a minus sign on arc length. The curve must be differentiable at
`d - s` for each `s` between `a` and `b`.
Sources: derived from Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equation (3). -/
theorem arcIntegral_reverse (c : ℝ → E) (a b d : ℝ)
    (hc : ∀ s ∈ uIcc a b, DifferentiableAt ℝ c (d - s)) (f : E × sphere (0 : E) 1 → F) :
    arcIntegral (c ∘ fun s => d - s) a b f =
      arcIntegral c (d - b) (d - a) (fun p => f (p.1, -p.2)) := by
  unfold arcIntegral
  rw [← intervalIntegral.integral_comp_sub_left _ d]
  apply intervalIntegral.integral_congr
  intro s hs
  have hg : HasDerivAt (fun t : ℝ => d - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub d
  change density f (c (d - s)) (deriv (c ∘ fun t : ℝ => d - t) s) = _
  rw [((hc s hs).hasDerivAt.scomp s hg).deriv, neg_one_smul]
  exact density_neg _ _ _

/-- Arc integrals add on adjoining parameter intervals if the test densities are interval
integrable on both pieces. With increasing endpoints this splits the arc-length integral.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, after (3). -/
theorem arcIntegral_append (c : ℝ → E) (a b d : ℝ) (f : E × sphere (0 : E) 1 → F)
    (hab : IntervalIntegrable (fun s => density f (c s) (deriv c s)) volume a b)
    (hbd : IntervalIntegrable (fun s => density f (c s) (deriv c s)) volume b d) :
    arcIntegral c a b f + arcIntegral c b d f = arcIntegral c a d f :=
  intervalIntegral.integral_add_adjacent_intervals hab hbd

/-- Two parametrizations that agree on the open interval between `a` and `b` have equal
varifold integrals there, for every test. Endpoint values and velocities need not agree.
Sources: derived from Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equation (3). -/
theorem arcIntegral_congr (c d : ℝ → E) {a b : ℝ} (h : EqOn c d (uIoo a b))
    (f : E × sphere (0 : E) 1 → F) : arcIntegral c a b f = arcIntegral d a b f := by
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  have he : c =ᶠ[nhds s] d := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) h
  change density f (c s) (deriv c s) = density f (d s) (deriv d s)
  rw [h hs, he.deriv_eq]

/-- A continuous test along an arc has integrable arc-length density on a compact parameter
interval if its position and velocity are continuous there and its velocity never vanishes there.
The test takes values in a real normed space.
Sources: derived from Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equations (3)–(4). -/
theorem intervalIntegrable_density (c : ℝ → E) (a b : ℝ) (f : E × sphere (0 : E) 1 → F)
    (hf : Continuous f) (hc : ContinuousOn c (uIcc a b)) (hv : ContinuousOn (deriv c) (uIcc a b))
    (hr : ∀ s ∈ uIcc a b, deriv c s ≠ 0) :
    IntervalIntegrable (fun s => density f (c s) (deriv c s)) volume a b := by
  classical
  apply ContinuousOn.intervalIntegrable
  rw [continuousOn_iff_continuous_domRestrict] at hc hv ⊢
  let t (s : uIcc a b) := direction (deriv c s) (hr s s.property)
  have ht : Continuous t := by
    apply Continuous.subtype_mk
    exact (hv.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (hr s s.property))).smul hv
  have h := hv.norm.smul (hf.comp (hc.prodMk ht))
  convert h using 1
  funext s
  change density f (c s) (deriv c s) = ‖deriv c s‖ • f (c s, t s)
  simp [density, hr s s.property, t]

private theorem map_arcIntegral [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℝ] G) (c : ℝ → E) (a b : ℝ) (f : E × sphere (0 : E) 1 → F)
    (hf : IntervalIntegrable (fun s => density f (c s) (deriv c s)) volume a b) :
    L (arcIntegral c a b f) = arcIntegral c a b (L ∘ f) := by
  classical
  unfold arcIntegral
  rw [← L.intervalIntegral_comp_comm hf]
  apply intervalIntegral.integral_congr
  intro s _
  by_cases hz : deriv c s = 0 <;> simp [density, hz]

section GeometricUnion
omit [NormedSpace ℝ E]
open scoped MeasureTheory
variable [MeasurableSpace E] [BorelSpace E]

/-- The lifted length measure of an oriented image `S` in a real normed Borel space is the
pushforward of one-dimensional Hausdorff measure restricted to `S` by `x ↦ (x,T(x))`. For a
rectifiable oriented curve, `T` is its measurable unit tangent almost everywhere. This construction
also makes sense for measurable unit fields on other sets; it uses no ordered parametrization.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
def liftedLength (S : Set E) (T : E → sphere (0 : E) 1) : Measure (E × sphere (0 : E) 1) :=
  (μH[1].restrict S).map fun x => (x, T x)

/-- For two Borel images meeting in a set of one-dimensional Hausdorff measure zero, lift each
image using its own measurable unit tangent field. On their union use the first field on the
first image and the second elsewhere. The resulting measure is the sum of the two lifts, even
when the images are disjoint and the tangent fields have no common global extension.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, after
(3). -/
theorem liftedLength_union {S U : Set E} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hnull : μH[1] (S ∩ U) = 0) {T R : E → sphere (0 : E) 1} (hT : Measurable T)
    (hR : Measurable R) [DecidablePred (· ∈ S)] :
    liftedLength (S ∪ U) (S.piecewise T R) = liftedLength S T + liftedLength U R := by
  have hm : Measurable (fun x : E => (x, S.piecewise T R x)) :=
    measurable_id.prodMk (hT.piecewise hS hR)
  simp only [liftedLength, Measure.restrict_union₀ hnull hU.nullMeasurableSet,
    Measure.map_add _ _ hm]
  congr 1
  · apply Measure.map_congr
    filter_upwards [ae_restrict_mem hS] with x hx
    simp [hx]
  · apply Measure.map_congr
    change ∀ᵐ x ∂μH[1].restrict U, (x, S.piecewise T R x) = (x, R x)
    rw [ae_restrict_iff' hU]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    intro hxu
    simp [show x ∉ S from fun hxs => hx ⟨hxs, hxu⟩]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (E × sphere (0 : E) 1) ℝ]

/-- For a curve image with measurable unit tangent and integrable RKHS sections against
lifted length, testing the mean embedding against `w` gives the integral of `w(x,T(x))` against
one-dimensional Hausdorff measure on the image. No choice of parametrization occurs.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3)–(4).
-/
theorem inner_liftedLength (S : Set E) (T : E → sphere (0 : E) 1) (hT : Measurable T) (w : H)
    (hw : Integrable (featureMap H) (liftedLength S T)) :
    ⟪w, meanEmbedding H (liftedLength S T)⟫ = ∫ x in S, w (x, T x) ∂μH[1] := by
  rw [inner_meanEmbedding hw]
  exact integral_map (measurable_id.prodMk hT).aemeasurable (integrable_apply hw w).1

/-- A shared oriented piece cancels from the RKHS distance of two geometric unions. The common
piece and both remainders are Borel, each remainder meets the common piece in a length-null set,
their own unit tangent fields are measurable, and the feature map is integrable on all three
lifts. No disjointness of the two remainders is required.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, after
(3). -/
theorem dist_liftedLength_union {S U V : Set E} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hSU : μH[1] (S ∩ U) = 0) (hSV : μH[1] (S ∩ V) = 0)
    {T R Q : E → sphere (0 : E) 1} (hT : Measurable T) (hR : Measurable R) (hQ : Measurable Q)
    (h₁ : Integrable (featureMap H) (liftedLength S T))
    (h₂ : Integrable (featureMap H) (liftedLength U R))
    (h₃ : Integrable (featureMap H) (liftedLength V Q)) [DecidablePred (· ∈ S)] :
    dist (meanEmbedding H (liftedLength (S ∪ U) (S.piecewise T R)))
        (meanEmbedding H (liftedLength (S ∪ V) (S.piecewise T Q))) =
      dist (meanEmbedding H (liftedLength U R)) (meanEmbedding H (liftedLength V Q)) := by
  rw [liftedLength_union hS hU hSU hT hR, liftedLength_union hS hV hSV hT hQ]
  simp only [meanEmbedding, integral_add_measure h₁ h₂, integral_add_measure h₁ h₃, dist_add_left]

end GeometricUnion

section Kernel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For real bandwidths `σx, σt` the separable oriented kernel multiplies
`exp (-‖x-y‖²/σx²)` and `exp (-‖t-u‖²/σt²)` on position/unit-tangent pairs in a real inner
product space. Positive widths give the Gaussian of the source; at zero Lean divides by zero
as zero, making that factor constant one.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (5). -/
def gaussianKernel (σx σt : ℝ) (p q : V × sphere (0 : V) 1) : ℝ :=
  Real.exp (-‖p.1 - q.1‖ ^ 2 / σx ^ 2) * Real.exp (-‖(p.2 : V) - q.2‖ ^ 2 / σt ^ 2)

private theorem exp_entrywise_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : A.PosSemidef) :
    (Matrix.of fun i j => Real.exp (A i j)).PosSemidef := by
  let P (m : ℕ) := Matrix.of fun i j => A i j ^ m
  have hP (m : ℕ) : (P m).PosSemidef := by
    induction m with
    | zero => simpa [P, Matrix.gram] using Matrix.posSemidef_gram ℝ (fun _ : Fin n => (1 : ℝ))
    | succ m ih => simpa [P, Matrix.hadamard, pow_succ] using ih.hadamard h
  let S (m : ℕ) := ((m.factorial : ℝ)⁻¹) • P m
  have hS (m : ℕ) : (S m).PosSemidef := (hP m).smul (by positivity : 0 ≤ (m.factorial : ℝ)⁻¹)
  apply isClosed_setOfPred_posSemidef.mem_of_tendsto
    (f := fun N : ℕ => ∑ m ∈ Finset.range N, S m) (b := Filter.atTop)
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [S, P, Matrix.sum_apply, div_eq_inv_mul, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
  · exact Filter.Eventually.of_forall fun N => Matrix.posSemidef_sum _ (fun m _ => hS m)

private theorem gaussian_gram_psd {n : ℕ} (z : Fin n → V) (σ : ℝ) :
    (Matrix.of fun i j => Real.exp (-‖z i - z j‖ ^ 2 / σ ^ 2)).PosSemidef := by
  let u (i : Fin n) := Real.exp (-‖z i‖ ^ 2 / σ ^ 2)
  let A := (2 / σ ^ 2) • Matrix.gram ℝ z
  have hA : A.PosSemidef := (Matrix.posSemidef_gram ℝ z).smul (by positivity : 0 ≤ 2 / σ ^ 2)
  have hu := Matrix.posSemidef_gram ℝ u
  convert hu.hadamard (exp_entrywise_psd A hA) using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.gram_apply, RCLike.inner_apply,
    conj_trivial, Matrix.smul_apply, smul_eq_mul, A, u]
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring

/-- On any real inner product space, for all real bandwidths, the separable Gaussian on
position/unit-tangent pairs is positive definite in the kernel sense: every finite Gram matrix
is positive semidefinite, including lists with repeated samples.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (5);
positive semidefiniteness is derived here by Schur products and the exponential series. -/
theorem gaussianKernel_posDef (σx σt : ℝ) :
    IsPosDefKernel (gaussianKernel (V := V) σx σt) := by
  intro n p
  exact (gaussian_gram_psd (fun i => (p i).1) σx).hadamard
    (gaussian_gram_psd (fun i => ((p i).2 : V)) σt)

private def radialWeight (σx σt : ℝ) (p : V × V) : ℝ :=
  Real.exp (-‖p.1‖ ^ 2 / σx ^ 2 - ‖p.2‖ ^ 2 / σt ^ 2)

private def character (σx σt : ℝ) (p : V × V) : Multiplicative (V × V) →* ℝ where
  toFun z := Real.exp (2 * ⟪p.1, z.toAdd.1⟫ / σx ^ 2 + 2 * ⟪p.2, z.toAdd.2⟫ / σt ^ 2)
  map_one' := by simp
  map_mul' a b := by
    change Real.exp (2 * ⟪p.1, a.toAdd.1 + b.toAdd.1⟫ / σx ^ 2 +
      2 * ⟪p.2, a.toAdd.2 + b.toAdd.2⟫ / σt ^ 2) = _
    rw [← Real.exp_add, inner_add_right, inner_add_right]
    congr 1
    ring

private theorem character_injective {σx σt : ℝ} (hx : 0 < σx) (ht : 0 < σt) :
    Function.Injective (character (V := V) σx σt) := by
  intro p q h
  apply Prod.ext <;> apply ext_inner_right ℝ <;> intro r
  · have e := DFunLike.congr_fun h (Multiplicative.ofAdd (r, (0 : V)))
    simpa [character, hx.ne', ht.ne'] using e
  · have e := DFunLike.congr_fun h (Multiplicative.ofAdd ((0 : V), r))
    simpa [character, hx.ne', ht.ne'] using e

private def fullGaussian (σx σt : ℝ) (p q : V × V) : ℝ :=
  Real.exp (-‖p.1 - q.1‖ ^ 2 / σx ^ 2) * Real.exp (-‖p.2 - q.2‖ ^ 2 / σt ^ 2)

private theorem fullGaussian_factor (σx σt : ℝ) (p q : V × V) :
    fullGaussian σx σt p q = radialWeight σx σt p *
      character σx σt p (Multiplicative.ofAdd q) * radialWeight σx σt q := by
  simp only [fullGaussian, radialWeight, character, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring

/-- With strictly positive spatial and tangent bandwidths, the Gaussian matrix indexed by distinct
position/unit-tangent pairs in a real inner product space is strictly positive definite: every
nonzero, finitely supported real coefficient vector gives a strictly positive quadratic form.
This is a finite-data separation result, not a universality assertion on arbitrary measures.
Sources: derived for the Gaussian of Maignant, Conrad and von Tycowicz, *Tree inference with
varifold distances*, §3, (5), using Dedekind's independence of characters (Stacks Project, 0CKL). -/
theorem gaussianKernel_strictPosDef {σx σt : ℝ} (hx : 0 < σx) (ht : 0 < σt) :
    (Matrix.of (gaussianKernel (V := V) σx σt)).PosDef := by
  classical
  have hk : IsPosDefKernel (fullGaussian (V := V) σx σt) := fun n p =>
    (gaussian_gram_psd (fun i => (p i).1) σx).hadamard (gaussian_gram_psd (fun i => (p i).2) σt)
  obtain ⟨H, _, _, _, φ, hφ⟩ := exists_featureMap_of_isPosDefKernel hk
  have hχ := (linearIndependent_monoidHom (Multiplicative (V × V)) ℝ).comp
    (character σx σt) (character_injective hx ht)
  have hlin : LinearIndependent ℝ φ := by
    refine linearIndependent_iff'.2 fun s w hw i hi => ?_
    have hz : ∑ j ∈ s, (w j * radialWeight σx σt j) •
        (character σx σt j : Multiplicative (V × V) → ℝ) = 0 := by
      funext z
      have h0 := congrArg (fun v : H => ⟪v, φ z.toAdd⟫) hw
      simp only [sum_inner, real_inner_smul_left, inner_zero_left, ← hφ, fullGaussian_factor,
        ofAdd_toAdd] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      apply (mul_eq_zero.mp ?_).resolve_right (Real.exp_ne_zero _ : radialWeight σx σt z.toAdd ≠ 0)
      rw [Finset.sum_mul]
      simpa only [radialWeight, mul_assoc] using h0
    have hi0 := linearIndependent_iff'.mp hχ s (fun j => w j * radialWeight σx σt j) hz i hi
    exact (mul_eq_zero.mp hi0).resolve_right (Real.exp_ne_zero _)
  have hp : (Matrix.of (fullGaussian (V := V) σx σt)).PosDef := by
    simpa only [Matrix.gram, ← hφ] using Matrix.posDef_gram_of_linearIndependent hlin
  let lift (p : V × sphere (0 : V) 1) : V × V := (p.1, p.2.val)
  exact hp.submatrix (e := lift) (fun p q e =>
    Prod.ext (congrArg (fun t : V × V => t.1) e)
      (Subtype.ext (congrArg (fun t : V × V => t.2) e)))

/-- The length-weighted midpoint quadrature for a finite family of directed segments `xᵢ → yᵢ`
assigns mass `‖yᵢ-xᵢ‖` to the midpoint with tangent `(yᵢ-xᵢ)/‖yᵢ-xᵢ‖`. A zero-length segment
contributes nothing and coincident oriented midpoint samples have their weights added. This is an
atomic approximation, not the continuous line measure of a straight segment.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3 following
(6); Kaltenmark, Charlier and Charon, *A general framework for curve and surface comparison
and registration with oriented varifolds*, CVPR 2017, §3.2, (2). -/
def polygonalAtoms {ι : Type*} [Fintype ι] (x y : ι → V) : (V × sphere (0 : V) 1) →₀ ℝ := by
  classical
  exact ∑ i, if h : y i - x i = 0 then 0 else
    Finsupp.single ((2 : ℝ)⁻¹ • (x i + y i), direction (y i - x i) h) ‖y i - x i‖

/-- The Gaussian varifold distance for two parametrizations on `[a,b]`, with real spatial and
angular widths, is the square root of `K(c,c) - 2 K(c,d) + K(d,d)`, where `K` integrates the
separable Gaussian against positive arc length on both lifted curves when `a ≤ b`. This formula
requires no choice of
an RKHS. For general inputs it uses the totalized interval integral and real square root.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equations (4)–(6). -/
def gaussianDistance (σx σt : ℝ) (a b : ℝ) (c d : ℝ → V) : ℝ :=
  let K (x y : ℝ → V) := arcIntegral y a b (fun q =>
    arcIntegral x a b (fun p => gaussianKernel σx σt p q))
  Real.sqrt (K c c - 2 * K c d + K d d)

end Kernel

section Hilbert
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (E × sphere (0 : E) 1) ℝ]

/-- For a real scalar RKHS on positions and unit tangents, the oriented varifold of an arc
`c` with `a ≤ b` is the continuous linear functional represented by the arc-length integral of
its kernel sections. This uses the Bochner interval integral, zero for a nonintegrable density
on an increasing interval. Reversing only the integration limits negates this functional.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(4). -/
def varifold (c : ℝ → E) (a b : ℝ) : StrongDual ℝ H :=
  InnerProductSpace.toDual ℝ H (arcIntegral c a b (featureMap H))

/-- If the kernel-section density of `c` is interval integrable from `a` to `b`, the functional
acts on `w` by the signed interval integral of `w` along the lifted arc: this is positive
arc-length weighting for `a ≤ b`, and its negative for reversed limits.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
theorem varifold_apply (c : ℝ → E) (a b : ℝ) (w : H)
    (hc : IntervalIntegrable (fun s => density (featureMap H) (c s) (deriv c s)) volume a b) :
    varifold H c a b w = arcIntegral c a b (fun p => w p) := by
  rw [varifold, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simpa [Function.comp_def, inner_featureMap] using
    map_arcIntegral (innerSL ℝ w) c a b (featureMap H) hc

/-- On ordered endpoints `a ≤ b`, if the kernel-section density is integrable on `(a,b]`,
the continuous linear functional on a real RKHS is integration of the speed-weighted test
against positive Lebesgue measure on `(a,b]`.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
theorem varifold_apply_of_le (c : ℝ → E) {a b : ℝ} (hab : a ≤ b) (w : H)
    (hc : IntegrableOn (fun s => density (featureMap H) (c s) (deriv c s)) (Ioc a b)) :
    varifold H c a b w = ∫ s in Ioc a b, density (fun p => w p) (c s) (deriv c s) := by
  rw [varifold_apply H c a b w ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hc)]
  exact intervalIntegral.integral_of_le hab

/-- For `c,d` with interval-integrable kernel-section densities on `a..b` and `u..v`, the inner
product of their Riesz representatives equals the signed iterated interval integral of the scalar
RKHS kernel on positions and oriented unit tangents. If `a ≤ b` and `u ≤ v`, both arc-length
weights are positive.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (4)–(5). -/
theorem inner_arcIntegral (c d : ℝ → E) (a b u v : ℝ)
    (hc : IntervalIntegrable (fun s => density (featureMap H) (c s) (deriv c s)) volume a b)
    (hd : IntervalIntegrable (fun s => density (featureMap H) (d s) (deriv d s)) volume u v) :
    ⟪arcIntegral c a b (featureMap H), arcIntegral d u v (featureMap H)⟫ =
      arcIntegral d u v (fun q => arcIntegral c a b (fun p => kernelValue H p q)) := by
  rw [real_inner_comm]
  change varifold H d u v (arcIntegral c a b (featureMap H)) = _
  rw [varifold_apply H d u v _ hd]
  congr 1
  funext q
  rw [← inner_featureMap, real_inner_comm]
  simpa [Function.comp_def, kernelValue, real_inner_comm (featureMap H q)] using
    map_arcIntegral (innerSL ℝ (featureMap H q)) c a b (featureMap H) hc

/-- The RKHS distance on parametrized arcs, on a fixed interval with real endpoints, is the
pullback of the dual norm distance by the oriented varifold. This is a pseudometric, not a metric
on parametrizations: nonnegativity, symmetry, zero self-distance and the triangle inequality do
not require injectivity.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (6). -/
@[instance_reducible] def pseudoMetric (a b : ℝ) : PseudoMetricSpace (ℝ → E) :=
  PseudoMetricSpace.induced (fun c => varifold H c a b) inferInstance

/-- For any two parametrizations on the same interval, their varifold pseudodistance equals the
norm of the difference of the two continuous linear functionals on the real RKHS.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (6). -/
theorem dist_eq_norm (a b : ℝ) (c d : ℝ → E) :
    (pseudoMetric (E := E) H a b).dist c d = ‖varifold H c a b - varifold H d a b‖ :=
  dist_eq_norm_sub (varifold H c a b) (varifold H d a b)

/-- When both kernel-section densities are interval integrable, zero pseudodistance between
two parametrized arcs is equivalent to equality of the signed integrals on every RKHS test
(ordinary arc-length integrals for `a ≤ b`).
Sources: derived from Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3) and (6). -/
theorem dist_eq_zero_iff (a b : ℝ) (c d : ℝ → E)
    (hc : IntervalIntegrable (fun s => density (featureMap H) (c s) (deriv c s)) volume a b)
    (hd : IntervalIntegrable (fun s => density (featureMap H) (d s) (deriv d s)) volume a b) :
    (pseudoMetric H a b).dist c d = 0 ↔
      ∀ w : H, arcIntegral c a b (fun p => w p) = arcIntegral d a b (fun p => w p) := by
  rw [dist_eq_norm, norm_eq_zero, sub_eq_zero]
  simp only [← varifold_apply H c a b _ hc, ← varifold_apply H d a b _ hd]
  exact ⟨fun h w => DFunLike.congr_fun h w, fun h => ContinuousLinearMap.ext h⟩

/-- A common initial arc cancels from the dual norm distance. The parametrizations agree between
`a` and `b`, the endpoints satisfy `a ≤ b ≤ e`, and both kernel-section densities are integrable
on each of `(a,b]` and `(b,e]`.
Endpoint velocities need not agree at the branching point.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(6). -/
theorem dist_cancel_initial {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e) (c d : ℝ → E)
    (heq : EqOn c d (Ioo a b))
    (hc₁ : IntegrableOn (fun s => density (featureMap H) (c s) (deriv c s)) (Ioc a b))
    (hc₂ : IntegrableOn (fun s => density (featureMap H) (c s) (deriv c s)) (Ioc b e))
    (hd₁ : IntegrableOn (fun s => density (featureMap H) (d s) (deriv d s)) (Ioc a b))
    (hd₂ : IntegrableOn (fun s => density (featureMap H) (d s) (deriv d s)) (Ioc b e)) :
    (pseudoMetric H a e).dist c d = (pseudoMetric H b e).dist c d := by
  rw [← uIoo_of_le hab] at heq
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hc₁ hd₁
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hbe] at hc₂ hd₂
  rw [dist_eq_norm, dist_eq_norm]
  simp only [varifold, ← arcIntegral_append c a b e _ hc₁ hc₂,
    ← arcIntegral_append d a b e _ hd₁ hd₂, arcIntegral_congr c d heq, map_add,
    add_sub_add_left_eq_sub]

end Hilbert

section GaussianPairing
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (V × sphere (0 : V) 1) ℝ]

/-- Evaluating the finite polygonal approximation in a real RKHS gives the sum of the
kernel sections at the oriented segment midpoints, weighted by segment lengths. The finite
family may be empty, and zero-length segments contribute zero.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3 after
(6); Kaltenmark, Charlier and Charon, *A general framework for curve and surface comparison
and registration with oriented varifolds*, CVPR 2017, §3.2, (2). -/
theorem polygonalAtoms_embedding {ι : Type*} [Fintype ι] (x y : ι → V) :
    Finsupp.linearCombination ℝ (featureMap H) (polygonalAtoms x y) =
      ∑ i, density (featureMap H) ((2 : ℝ)⁻¹ • (x i + y i)) (y i - x i) := by
  classical
  simp only [polygonalAtoms, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : y i - x i = 0 <;> simp [h, density]

/-- The Gaussian pairing of two polygonal midpoint approximations is the finite double sum of
segment-length products times the Gaussian on their midpoints and oriented unit directions.
Both endpoint families are finite, possibly empty, and each segment has nonzero length. The real
RKHS has the stated Gaussian kernel. This evaluates midpoint quadrature, not exact integration
along the segments.
Sources: Kaltenmark, Charlier and Charon, *A general framework for curve and surface comparison
and registration with oriented varifolds*, CVPR 2017, §3.2; Maignant, Conrad and von Tycowicz,
*Tree inference with varifold distances*,
§3, (5)–(6). -/
theorem inner_polygonalAtoms {ι κ : Type*} [Fintype ι] [Fintype κ] (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (x y : ι → V) (u v : κ → V) (hx : ∀ i, y i - x i ≠ 0) (hu : ∀ j, v j - u j ≠ 0) :
    ⟪Finsupp.linearCombination ℝ (featureMap H) (polygonalAtoms x y),
      Finsupp.linearCombination ℝ (featureMap H) (polygonalAtoms u v)⟫ =
      ∑ i, ∑ j, ‖y i - x i‖ * ‖v j - u j‖ * gaussianKernel σx σt
        ((2 : ℝ)⁻¹ • (x i + y i), direction (y i - x i) (hx i))
        ((2 : ℝ)⁻¹ • (u j + v j), direction (v j - u j) (hu j)) := by
  classical
  have hinner (p q : V × sphere (0 : V) 1) :
      ⟪featureMap H p, featureMap H q⟫ = gaussianKernel σx σt p q := hk p q
  simp only [polygonalAtoms_embedding, sum_inner, inner_sum, density, dite_eq_right (hx _),
    dite_eq_right (hu _), real_inner_smul_left, real_inner_smul_right, hinner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For positive spatial and angular widths in a real Gaussian RKHS, two finitely supported
real weight assignments to positions and unit tangents have distance zero exactly when their
weights agree at every oriented point. In particular, this separates polygonal midpoint atomic
varifolds after combining coincident samples, not polygonal parametrizations or segment lists.
Sources: finite atomic case derived from Maignant, Conrad and von Tycowicz, *Tree inference with
varifold distances*, §3, (5)–(6), by strict positivity of the Gaussian Gram form. -/
theorem atomic_dist_eq_zero_iff {σx σt : ℝ} (hx : 0 < σx) (ht : 0 < σt)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (μ ν : (V × sphere (0 : V) 1) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (featureMap H) μ - Finsupp.linearCombination ℝ (featureMap H) ν‖
      = 0 ↔ μ = ν := by
  have hG : (Matrix.gram ℝ (featureMap H : V × sphere (0 : V) 1 → H)).PosDef := by
    change (Matrix.of (kernelValue H : _ → _ → ℝ)).PosDef
    have he : (kernelValue H : _ → _ → ℝ) = gaussianKernel σx σt := funext fun p => funext (hk p)
    rw [he]
    exact gaussianKernel_strictPosDef hx ht
  rw [norm_eq_zero, sub_eq_zero]
  exact (Matrix.linearIndependent_of_posDef_gram hG).eq_iff

/-- For a real RKHS with the separable Gaussian kernel, the pairing of the Riesz representatives
of two oriented arcs is the double arc-length integral of that Gaussian. Each arc and its
velocity are continuous on its ordered compact interval (`a ≤ b`, `u ≤ v`), with velocity nonzero
there. The
real bandwidths may be arbitrary under the division-by-zero convention of `gaussianKernel`.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (4)–(5). -/
theorem inner_arcIntegral_gaussian (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (c d : ℝ → V) (a b u v : ℝ) (hab : a ≤ b) (huv : u ≤ v) (hc : ContinuousOn c (Icc a b))
    (hc' : ContinuousOn (deriv c) (Icc a b)) (hc₀ : ∀ s ∈ Icc a b, deriv c s ≠ 0)
    (hd : ContinuousOn d (Icc u v)) (hd' : ContinuousOn (deriv d) (Icc u v))
    (hd₀ : ∀ s ∈ Icc u v, deriv d s ≠ 0) :
    ⟪arcIntegral c a b (featureMap H), arcIntegral d u v (featureMap H)⟫ =
      arcIntegral d u v (fun q => arcIntegral c a b (fun p => gaussianKernel σx σt p q)) := by
  rw [← uIcc_of_le hab] at hc hc' hc₀
  rw [← uIcc_of_le huv] at hd hd' hd₀
  have hf : Continuous (featureMap H : V × sphere (0 : V) 1 → H) := by
    apply continuous_featureMap_of_continuous_kernelValue
    simp only [hk, gaussianKernel]
    fun_prop
  simpa only [hk] using inner_arcIntegral H c d a b u v
    (intervalIntegrable_density c a b _ hf hc hc' hc₀)
    (intervalIntegrable_density d u v _ hf hd hd' hd₀)

/-- For two arcs with continuous positions and continuous nowhere-zero velocities on `[a,b]` with
`a ≤ b`,
the double-integral Gaussian distance equals their dual norm distance in any real RKHS with the
specified Gaussian kernel and real bandwidths.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equations (5)–(6). -/
theorem gaussianDistance_eq_dist (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (c d : ℝ → V) (a b : ℝ) (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hc' : ContinuousOn (deriv c) (Icc a b)) (hc₀ : ∀ s ∈ Icc a b, deriv c s ≠ 0)
    (hd : ContinuousOn d (Icc a b)) (hd' : ContinuousOn (deriv d) (Icc a b))
    (hd₀ : ∀ s ∈ Icc a b, deriv d s ≠ 0) :
    gaussianDistance σx σt a b c d = (pseudoMetric H a b).dist c d := by
  dsimp only [gaussianDistance]
  rw [← inner_arcIntegral_gaussian σx σt hk c c a b a b hab hab hc hc' hc₀ hc hc' hc₀,
    ← inner_arcIntegral_gaussian σx σt hk c d a b a b hab hab hc hc' hc₀ hd hd' hd₀,
    ← inner_arcIntegral_gaussian σx σt hk d d a b a b hab hab hd hd' hd₀ hd hd' hd₀,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← norm_sub_sq_real,
    Real.sqrt_sq (norm_nonneg _), dist_eq_norm, varifold, varifold, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- For a Gaussian RKHS with fixed real bandwidths, squared varifold distance to any fixed arc
is stable under perturbations of a regular arc on an ordered compact interval `a ≤ b`. The
perturbed positions
and velocities are continuous, with nonvanishing velocities. Positions converge pointwise and
velocities converge uniformly to the continuous nonvanishing velocity of the limit curve.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (7);
the criterion in terms of parametrized velocities is derived here. -/
theorem tendsto_dist_sq_gaussian (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (c : ℕ → ℝ → V) (d x : ℝ → V) (a b : ℝ) (hab : a ≤ b)
    (hc : ∀ n, ContinuousOn (c n) (Icc a b)) (hv : ∀ n, ContinuousOn (deriv (c n)) (Icc a b))
    (hr : ∀ n s, s ∈ Icc a b → deriv (c n) s ≠ 0)
    (hd : ContinuousOn (deriv d) (Icc a b)) (hd₀ : ∀ s ∈ Icc a b, deriv d s ≠ 0)
    (hp : ∀ s ∈ Icc a b, Filter.Tendsto (fun n => c n s) Filter.atTop (𝓝 (d s)))
    (hu : TendstoUniformlyOn (fun n => deriv (c n)) (deriv d) Filter.atTop (Icc a b)) :
    Filter.Tendsto (fun n => ((pseudoMetric H a b).dist x (c n)) ^ 2) Filter.atTop
      (𝓝 (((pseudoMetric H a b).dist x d) ^ 2)) := by
  classical
  rw [← uIcc_of_le hab] at hc hv hr hd hd₀ hp hu
  have hf : Continuous (featureMap H : V × sphere (0 : V) 1 → H) := by
    apply continuous_featureMap_of_continuous_kernelValue
    simp only [hk, gaussianKernel]
    fun_prop
  have hnorm (p : V × sphere (0 : V) 1) : ‖featureMap H p‖ = 1 := by
    simp [norm_featureMap, hk, gaussianKernel]
  have hI : Filter.Tendsto (fun n => arcIntegral (c n) a b (featureMap H)) Filter.atTop
      (𝓝 (arcIntegral d a b (featureMap H))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖deriv d s‖ + 1)
    · exact Filter.Eventually.of_forall fun n => (intervalIntegrable_density (c n) a b _ hf
        (hc n) (hv n) (hr n)).aestronglyMeasurable_restrict_uIoc
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn
      apply Filter.Eventually.of_forall
      intro s hs
      have hsc := uIoc_subset_uIcc hs
      simpa [density, hr n s hsc, norm_smul, hnorm] using
        (norm_le_norm_add_const_of_dist_le ((dist_comm _ _).trans_le (hn s hsc).le) :
          ‖deriv (c n) s‖ ≤ ‖deriv d s‖ + 1)
    · exact (hd.norm.add continuousOn_const).intervalIntegrable
    · apply Filter.Eventually.of_forall
      intro s hs
      have hsc := uIoc_subset_uIcc hs
      have hvel := hu.tendsto_at hsc
      have ht : Filter.Tendsto (fun n => direction (deriv (c n) s) (hr n s hsc)) Filter.atTop
          (𝓝 (direction (deriv d s) (hd₀ s hsc))) := by
        apply tendsto_subtype_rng.mpr
        exact (hvel.norm.inv₀ (norm_ne_zero_iff.mpr (hd₀ s hsc))).smul hvel
      simpa [density, hr _ s hsc, hd₀ s hsc, Function.comp_def] using
        hvel.norm.smul (hf.continuousAt.tendsto.comp ((hp s hsc).prodMk_nhds ht))
  have hμ : Filter.Tendsto (fun n => varifold H (c n) a b) Filter.atTop
      (𝓝 (varifold H d a b)) :=
    (InnerProductSpace.toDual ℝ H).continuous.continuousAt.tendsto.comp hI
  simpa only [dist_eq_norm] using
    ((tendsto_const_nhds (x := varifold H x a b)).sub hμ).norm.pow 2

/-- On an ordered compact interval, deform a regular `C¹` arc `d` by ambient `C¹` maps `Φ n`.
Assume their derivatives are injective on the arc, their values converge to the identity there,
and their derivatives converge uniformly to the identity operator there. For each fixed arc `x`
and each real Gaussian RKHS of the specified widths, the squared distance from `x` to `Φ n ∘ d`
converges to that from `x` to `d`. In particular no bound away from zero on the deformed speeds
is required in addition to regularity. Distances here use the RKHS dual norm.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equation (7); the chain rule gives the criterion on the image of the arc. -/
theorem tendsto_dist_sq_deformation {σx σt : ℝ}
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (Φ : ℕ → V → V) (d x : ℝ → V) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, DifferentiableAt ℝ d s) (hv : ContinuousOn (deriv d) (Icc a b))
    (hr : ∀ s ∈ Icc a b, deriv d s ≠ 0) (hΦ : ∀ n, ContDiff ℝ 1 (Φ n))
    (hinj : ∀ n z, z ∈ d '' Icc a b → Function.Injective (fderiv ℝ (Φ n) z))
    (hp : ∀ z ∈ d '' Icc a b, Tendsto (fun n => Φ n z) atTop (𝓝 z))
    (hD : TendstoUniformlyOn (fun n => fderiv ℝ (Φ n)) (fun _ => ContinuousLinearMap.id ℝ V)
      atTop (d '' Icc a b)) :
    Tendsto (fun n => ((pseudoMetric H a b).dist x (Φ n ∘ d)) ^ 2) atTop
      (𝓝 (((pseudoMetric H a b).dist x d) ^ 2)) := by
  have hdc : ContinuousOn d (Icc a b) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have chain n s (hs : s ∈ Icc a b) : deriv (Φ n ∘ d) s = fderiv ℝ (Φ n) (d s) (deriv d s) :=
    (((hΦ n).differentiable (by decide) (d s)).hasFDerivAt.comp_hasDerivAt s
      (hd s hs).hasDerivAt).deriv
  apply tendsto_dist_sq_gaussian σx σt hk (fun n => Φ n ∘ d) d x a b hab
  · exact fun n => (hΦ n).continuous.comp_continuousOn hdc
  · intro n
    apply (((hΦ n).continuous_fderiv_apply (by decide)).comp_continuousOn (hdc.prodMk hv)).congr
    exact fun s hs => chain n s hs
  · intro n s hs h0
    apply hr s hs
    apply hinj n (d s) (mem_image_of_mem d hs)
    simpa only [map_zero, ← chain n s hs] using h0
  · exact hv
  · exact hr
  · exact fun s hs => hp (d s) (mem_image_of_mem d hs)
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    let B := max C 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Metric.tendstoUniformlyOn_iff] at hD ⊢
    intro ε hε
    filter_upwards [hD (ε / B) (div_pos hε hB)] with n hn
    intro s hs
    rw [chain n s hs]
    let A := fderiv ℝ (Φ n) (d s)
    let I := ContinuousLinearMap.id ℝ V
    have he : dist I A < ε / B := hn (d s) (mem_image_of_mem d hs)
    calc
      dist (deriv d s) (A (deriv d s)) ≤ dist I A * ‖deriv d s‖ :=
        by simpa only [dist_eq_norm_sub, sub_apply, I,
          ContinuousLinearMap.id_apply] using (I - A).le_opNorm (deriv d s)
      _ ≤ dist I A * B := mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left _ _)) dist_nonneg
      _ < ε := (lt_div_iff₀ hB).mp he

end GaussianPairing

section MeasureSeparation
open ProbabilityTheory
open scoped ComplexConjugate
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

private theorem openPos_stdGaussian : (stdGaussian G).IsOpenPosMeasure := by
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussian]
  apply Continuous.isOpenPosMeasure_map (by fun_prop)
  intro z
  exact ⟨fun i => (stdOrthonormalBasis ℝ G).repr z i, (stdOrthonormalBasis ℝ G).sum_repr z⟩

private def wave (x t : G) : ℂ := Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)

omit [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
private theorem wave_sub (x y t : G) : wave (x - y) t = wave x t * conj (wave y t) := by
  unfold wave
  rw [inner_sub_left, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add]
  simp [← Complex.exp_conj]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [SecondCountableTopology X] in
private theorem charFun_map_wave (μ : Measure X) (e : X → G) (he : Continuous e) (t : G) :
    charFun (μ.map e) t = ∫ x, wave (e x) t ∂μ := by
  rw [charFun_apply, integral_map he.measurable.aemeasurable (by fun_prop)]
  rfl

private theorem spectral_pair (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : X → G) (he : Continuous e) :
    ∫ t, charFun (μ.map e) t * conj (charFun (ν.map e) t) ∂stdGaussian G =
      ∫ z : X × X, (Real.exp (-‖e z.1 - e z.2‖ ^ 2 / 2) : ℂ) ∂μ.prod ν := by
  have hi : Integrable (Function.uncurry fun t (z : X × X) => wave (e z.1 - e z.2) t)
      ((stdGaussian G).prod (μ.prod ν)) := by
    apply Integrable.of_bound (C := 1)
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry wave
      fun_prop
    · exact Eventually.of_forall fun z => by simp [Function.uncurry, wave, Complex.norm_exp]
  calc
    _ = ∫ t, ∫ z : X × X, wave (e z.1 - e z.2) t ∂μ.prod ν ∂stdGaussian G := by
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      change charFun (μ.map e) t * conj (charFun (ν.map e) t) = _
      rw [charFun_map_wave μ e he, charFun_map_wave ν e he]
      simp_rw [wave_sub]
      simpa only [integral_conj] using (integral_prod_mul (μ := μ) (ν := ν)
        (fun x => wave (e x) t) (fun y => conj (wave (e y) t))).symm
    _ = ∫ z : X × X, ∫ t, wave (e z.1 - e z.2) t ∂stdGaussian G ∂μ.prod ν :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simpa [charFun_apply, wave, real_inner_comm (e z.1 - e z.2), Complex.ofReal_exp] using
        charFun_stdGaussian (e z.1 - e z.2)

private theorem spectral_self_zero {P Q : Measure G} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∫ t, charFun P t * conj (charFun P t) ∂stdGaussian G =
      ∫ t, charFun P t * conj (charFun Q t) ∂stdGaussian G)
    (h' : ∫ t, charFun Q t * conj (charFun P t) ∂stdGaussian G =
      ∫ t, charFun Q t * conj (charFun Q t) ∂stdGaussian G) : P = Q := by
  let γ := stdGaussian G
  let : γ.IsOpenPosMeasure := openPos_stdGaussian
  have integ (M N : Measure G) [IsFiniteMeasure M] [IsFiniteMeasure N] :
      Integrable (fun t => charFun M t * conj (charFun N t)) γ :=
    Integrable.of_bound (by fun_prop) (M.real Set.univ * N.real Set.univ)
      (Eventually.of_forall fun (t : G) => by
        calc
          _ = ‖charFun M t‖ * ‖charFun N t‖ := by simp
          _ ≤ _ := mul_le_mul (norm_charFun_le t) (norm_charFun_le t) (norm_nonneg _)
            ENNReal.toReal_nonneg)
  have hzero : ∫ t, (charFun P t - charFun Q t) * conj (charFun P t - charFun Q t) ∂γ = 0 := by
    simp only [map_sub, sub_mul, mul_sub]
    have hsplit := integral_sub ((integ P P).sub (integ Q P)) ((integ P Q).sub (integ Q Q))
    simp only [Pi.sub_apply] at hsplit
    rw [hsplit, integral_sub (integ P P) (integ Q P), integral_sub (integ P Q) (integ Q Q)]
    simp only [γ, h, h', sub_self]
  have hh : ∫ t, ‖charFun P t - charFun Q t‖ ^ 2 ∂γ = 0 := by
    simpa only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal,
      Complex.ofReal_eq_zero] using hzero
  have hb (t : G) : ‖charFun P t - charFun Q t‖ ≤ P.real Set.univ + Q.real Set.univ :=
    (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
  have hi : Integrable (fun t => ‖charFun P t - charFun Q t‖ ^ 2) γ :=
    Integrable.of_bound (by fun_prop) ((P.real Set.univ + Q.real Set.univ) ^ 2)
      (Eventually.of_forall fun t => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)
  apply Measure.ext_of_charFun
  apply Measure.eq_of_ae_eq (μ := γ) _ continuous_charFun continuous_charFun
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hh] with t ht
  exact sub_eq_zero.mp (by simpa using ht)

private theorem gaussian_mean_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (e : X → G) (he : Continuous e) (hm : MeasurableEmbedding e)
    (hk : ∀ x y, kernelValue H x y = Real.exp (-‖e x - e y‖ ^ 2 / 2))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : meanEmbedding H μ = meanEmbedding H ν) : μ = ν := by
  have hf : Continuous (featureMap H : X → H) := by
    apply continuous_featureMap_of_continuous_kernelValue
    simp only [hk]
    fun_prop
  have hi (M : Measure X) [IsFiniteMeasure M] : Integrable (featureMap H) M :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simp [norm_featureMap, hk])
  have pair (M N : Measure X) [IsFiniteMeasure M] [IsFiniteMeasure N] :
      ∫ t, charFun (M.map e) t * conj (charFun (N.map e) t) ∂stdGaussian G =
        (⟪meanEmbedding H M, meanEmbedding H N⟫ : ℝ) := by
    rw [spectral_pair _ _ e he, inner_meanEmbedding_eq_integral_prod (hi M) (hi N)]
    simp only [hk, integral_complex_ofReal]
  apply hm.map_injective
  apply spectral_self_zero
  · rw [pair, pair, h]
  · rw [pair, pair, h]

end MeasureSeparation

section LiftedSeparation
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H (V × sphere (0 : V) 1) ℝ]

/-- In finite-dimensional real inner product space, a Gaussian RKHS with strictly positive spatial
and tangent bandwidths separates all finite Borel measures on positions and unit directions:
the distance between their kernel means vanishes exactly when they are equal. The measures need
not be atomic, probability measures, or compactly supported. Thus equality is of the full lifted
measures, not merely their action on a finite list of test functions.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (5)–(6);
the finite-measure statement is derived here by uniqueness of characteristic functions. -/
theorem gaussian_mean_dist_eq_zero_iff {σx σt : ℝ} (hx : 0 < σx) (ht : 0 < σt)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (μ ν : Measure (V × sphere (0 : V) 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    dist (meanEmbedding H μ) (meanEmbedding H ν) = 0 ↔ μ = ν := by
  classical
  let W := WithLp 2 (V × V)
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let r := Real.sqrt 2 / σx
  let s := Real.sqrt 2 / σt
  let e (p : V × sphere (0 : V) 1) : W := WithLp.toLp 2 (r • p.1, s • (p.2 : V))
  have he : Continuous e := by unfold e; fun_prop
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hi : Function.Injective e := by
    intro p q h
    have h1 := congrArg (fun z : W => (WithLp.ofLp z).1) h
    have h2 := congrArg (fun z : W => (WithLp.ofLp z).2) h
    exact Prod.ext ((smul_right_injective _ hr.ne') h1)
      (Subtype.ext ((smul_right_injective _ hs.ne') h2))
  have hke (p q) : kernelValue H p q = Real.exp (-‖e p - e q‖ ^ 2 / 2) := by
    rw [hk, gaussianKernel, ← Real.exp_add]
    congr 1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change _ = -(‖r • p.1 - r • q.1‖ ^ 2 + ‖s • (p.2 : V) - s • (q.2 : V)‖ ^ 2) / 2
    rw [← smul_sub, ← smul_sub]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs, mul_pow]
    dsimp only [r, s]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [dist_eq_zero]
  exact ⟨gaussian_mean_injective e he (he.measurable.measurableEmbedding hi) hke μ ν, congrArg _⟩

/-- For two finite lifted length measures in finite-dimensional real inner product space with a
positive-bandwidth Gaussian RKHS, zero distance implies that the closed supports in the oriented
position/tangent space agree. No claim about pointwise equality of nonclosed representatives is
made: length-null modifications need not change a measure.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equations (3)–(6); support equality is derived from measure equality. -/
theorem support_liftedLength_eq_of_dist_zero {σx σt : ℝ} (hx : 0 < σx) (ht : 0 < σt)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (S U : Set V) (T R : V → sphere (0 : V) 1) [IsFiniteMeasure (liftedLength S T)]
    [IsFiniteMeasure (liftedLength U R)]
    (h : dist (meanEmbedding H (liftedLength S T)) (meanEmbedding H (liftedLength U R)) = 0) :
    (liftedLength S T).support = (liftedLength U R).support :=
  congrArg Measure.support ((gaussian_mean_dist_eq_zero_iff hx ht hk _ _).mp h)

open scoped MeasureTheory

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem length_pos_near {S : Set V} (hc : IsPreconnected S) (hn : S.Nontrivial)
    {x : V} (hx : x ∈ S) {U : Set V} (hU : U ∈ 𝓝 x) : 0 < μH[1] (U ∩ S) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y, hy, hyx⟩ := hn.exists_ne x
  let r := min ε (dist x y)
  have hr : 0 < r := lt_min hε (dist_pos.mpr hyx.symm)
  have hsub : Ioo 0 r ⊆ dist x '' (U ∩ S) := by
    intro t ht
    have hI : t ∈ Icc (dist x x) (dist x y) :=
      ⟨by simpa using ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
    obtain ⟨z, hz, hzt⟩ :=
      hc.intermediate_value hx hy (continuous_const.dist continuous_id).continuousOn hI
    change dist x z = t at hzt
    have hzx : dist z x < ε :=
      (dist_comm z x).trans_lt (hzt.trans_lt (ht.2.trans_le (min_le_left _ _)))
    exact ⟨z, ⟨hball hzx, hz⟩, hzt⟩
  have hl := (LipschitzWith.dist_right x).hausdorffMeasure_image_le (d := 1) zero_le_one (U ∩ S)
  exact (show 0 < μH[1] (Ioo 0 r) by simp [hausdorffMeasure_real, Real.volume_Ioo, hr]).trans_le
    ((measure_mono hsub).trans (by simpa using hl))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- In a second-countable real normed Borel space, the support of lifted arc length is the entire
positive-length oriented graph of a compact connected nonsingleton image when its measurable
unit field is continuous along the image. In particular
no endpoint of a closed nonconstant regular arc is lost from its support.
Sources: derived from Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3): projecting to distance from a point gives positive length in every neighborhood. -/
theorem support_liftedLength [SecondCountableTopology V] {S : Set V} (hs : IsCompact S)
    (hc : IsPreconnected S) (hn : S.Nontrivial) {T : V → sphere (0 : V) 1}
    (hm : Measurable T) (ht : ContinuousOn T S) :
    (liftedLength S T).support = (fun x => (x, T x)) '' S := by
  let f (x : V) := (x, T x)
  have hf : Measurable f := measurable_id.prodMk hm
  have hfc : ContinuousOn f S := continuousOn_id.prodMk ht
  have hclosed := (hs.image_of_continuousOn hfc).isClosed
  apply Subset.antisymm (Measure.support_subset_of_isClosed hclosed ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro O hxo hO
    have hN := hfc x hx (hO.mem_nhds hxo)
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
    rw [liftedLength, Measure.map_apply hf hO.measurableSet,
      Measure.restrict_apply (hf hO.measurableSet)]
    exact (length_pos_near hc hn hx hU).trans_le (measure_mono fun z hz => ⟨hsub hz, hz.2⟩)
  · exact (mem_ae_map_iff hf.aemeasurable hclosed.measurableSet).2
      ((ae_restrict_mem hs.measurableSet).mono fun x hx => mem_image_of_mem f hx)

/-- In a finite-dimensional real inner product space, take two compact connected images with at
least two positions each, finite lifted length, and measurable unit tangent fields continuous on
their respective images. At positive Gaussian bandwidths, zero RKHS distance implies equality of
the embedded oriented images as sets of position/tangent pairs, including for regular embedded arcs.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (5)–(6). -/
theorem oriented_image_eq_of_dist_zero {σx σt : ℝ} (hx : 0 < σx) (ht : 0 < σt)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q) {S U : Set V}
    (hS : IsCompact S) (hcS : IsPreconnected S) (hnS : S.Nontrivial)
    (hU : IsCompact U) (hcU : IsPreconnected U) (hnU : U.Nontrivial)
    {T R : V → sphere (0 : V) 1} (mT : Measurable T) (cT : ContinuousOn T S)
    (mR : Measurable R) (cR : ContinuousOn R U) [IsFiniteMeasure (liftedLength S T)]
    [IsFiniteMeasure (liftedLength U R)]
    (h : dist (meanEmbedding H (liftedLength S T)) (meanEmbedding H (liftedLength U R)) = 0) :
    (fun x => (x, T x)) '' S = (fun x => (x, R x)) '' U := by
  rw [← support_liftedLength hS hcS hnS mT cT, ← support_liftedLength hU hcU hnU mR cR]
  exact support_liftedLength_eq_of_dist_zero hx ht hk S U T R h

end LiftedSeparation

end OrientedVarifold
