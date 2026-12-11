/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import MathlibExt.Probability.KernelMeanEmbedding

/-!
# Oriented varifold kernel distance between curves

An oriented arc is integrated with **positive arc length**, not signed velocity: its orientation
is recorded by the unit tangent supplied to the test function. The kernel distance is a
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
the interval integral uses the usual Bochner convention for nonintegrable densities.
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

/-- The Gaussian varifold distance for two parametrizations on `[a,b]`, with real spatial and
angular widths, is the square root of `K(c,c) - 2 K(c,d) + K(d,d)`, where `K` integrates the
separable Gaussian against arc length on both lifted curves. This formula requires no choice of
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
`c` over `[a,b]` is the continuous linear functional represented by the arc-length integral of
its kernel sections. This uses the Bochner interval integral, zero for a nonintegrable density
on an increasing interval.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(4). -/
def varifold (c : ℝ → E) (a b : ℝ) : StrongDual ℝ H :=
  InnerProductSpace.toDual ℝ H (arcIntegral c a b (featureMap H))

/-- If the kernel-section density of `c` is interval integrable from `a` to `b`, its oriented
varifold acts on each RKHS function `w` by integrating `w` along the lifted arc with arc length.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (3). -/
theorem varifold_apply (c : ℝ → E) (a b : ℝ) (w : H)
    (hc : IntervalIntegrable (fun s => density (featureMap H) (c s) (deriv c s)) volume a b) :
    varifold H c a b w = arcIntegral c a b (fun p => w p) := by
  rw [varifold, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simpa [Function.comp_def, inner_featureMap] using
    map_arcIntegral (innerSL ℝ w) c a b (featureMap H) hc

/-- For arcs `c,d` with interval-integrable kernel-section densities on `[a,b]` and `[u,v]`,
the inner product of their Riesz representatives equals the double arc-length integral of the
scalar RKHS kernel evaluated on positions and oriented unit tangents.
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
two parametrized arcs is equivalent to equality of their arc-length integrals on every RKHS test.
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
`a` and `b`, and both kernel-section densities are integrable on each of `[a,b]` and `[b,e]`.
Endpoint velocities need not agree at the branching point.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (3)–(6). -/
theorem dist_cancel_initial (a b e : ℝ) (c d : ℝ → E) (heq : EqOn c d (uIoo a b))
    (hc₁ : IntervalIntegrable (fun s => density (featureMap H) (c s) (deriv c s)) volume a b)
    (hc₂ : IntervalIntegrable (fun s => density (featureMap H) (c s) (deriv c s)) volume b e)
    (hd₁ : IntervalIntegrable (fun s => density (featureMap H) (d s) (deriv d s)) volume a b)
    (hd₂ : IntervalIntegrable (fun s => density (featureMap H) (d s) (deriv d s)) volume b e) :
    (pseudoMetric H a e).dist c d = (pseudoMetric H b e).dist c d := by
  rw [dist_eq_norm, dist_eq_norm]
  simp only [varifold, ← arcIntegral_append c a b e _ hc₁ hc₂,
    ← arcIntegral_append d a b e _ hd₁ hd₂, arcIntegral_congr c d heq, map_add,
    add_sub_add_left_eq_sub]

end Hilbert

section GaussianPairing

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (V × sphere (0 : V) 1) ℝ]

/-- For a real RKHS with the separable Gaussian kernel, the pairing of the Riesz representatives
of two oriented arcs is the double arc-length integral of that Gaussian. Each arc and its
velocity are continuous on its compact parameter interval, with velocity nonzero there. The
real bandwidths may be arbitrary under the division-by-zero convention of `gaussianKernel`.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, (4)–(5). -/
theorem inner_arcIntegral_gaussian (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (c d : ℝ → V) (a b u v : ℝ) (hc : ContinuousOn c (uIcc a b))
    (hc' : ContinuousOn (deriv c) (uIcc a b)) (hc₀ : ∀ s ∈ uIcc a b, deriv c s ≠ 0)
    (hd : ContinuousOn d (uIcc u v)) (hd' : ContinuousOn (deriv d) (uIcc u v))
    (hd₀ : ∀ s ∈ uIcc u v, deriv d s ≠ 0) :
    ⟪arcIntegral c a b (featureMap H), arcIntegral d u v (featureMap H)⟫ =
      arcIntegral d u v (fun q => arcIntegral c a b (fun p => gaussianKernel σx σt p q)) := by
  have hf : Continuous (featureMap H : V × sphere (0 : V) 1 → H) := by
    apply continuous_featureMap_of_continuous_kernelValue
    simp only [hk, gaussianKernel]
    fun_prop
  simpa only [hk] using inner_arcIntegral H c d a b u v
    (intervalIntegrable_density c a b _ hf hc hc' hc₀)
    (intervalIntegrable_density d u v _ hf hd hd' hd₀)

/-- For two arcs with continuous positions and continuous nowhere-zero velocities on `[a,b]`,
the double-integral Gaussian distance equals their dual norm distance in any real RKHS with the
specified Gaussian kernel and real bandwidths.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*,
§3, equations (5)–(6). -/
theorem gaussianDistance_eq_dist (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (c d : ℝ → V) (a b : ℝ) (hc : ContinuousOn c (uIcc a b))
    (hc' : ContinuousOn (deriv c) (uIcc a b)) (hc₀ : ∀ s ∈ uIcc a b, deriv c s ≠ 0)
    (hd : ContinuousOn d (uIcc a b)) (hd' : ContinuousOn (deriv d) (uIcc a b))
    (hd₀ : ∀ s ∈ uIcc a b, deriv d s ≠ 0) :
    gaussianDistance σx σt a b c d = (pseudoMetric H a b).dist c d := by
  dsimp only [gaussianDistance]
  rw [← inner_arcIntegral_gaussian σx σt hk c c a b a b hc hc' hc₀ hc hc' hc₀,
    ← inner_arcIntegral_gaussian σx σt hk c d a b a b hc hc' hc₀ hd hd' hd₀,
    ← inner_arcIntegral_gaussian σx σt hk d d a b a b hd hd' hd₀ hd hd' hd₀,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← norm_sub_sq_real,
    Real.sqrt_sq (norm_nonneg _), dist_eq_norm, varifold, varifold, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- For a Gaussian RKHS with fixed real bandwidths, squared varifold distance to any fixed arc
is stable under perturbations of a regular arc on a compact interval. The perturbed positions
and velocities are continuous, with nonvanishing velocities. Positions converge pointwise and
velocities converge uniformly to the continuous nonvanishing velocity of the limit curve.
Sources: Maignant, Conrad and von Tycowicz, *Tree inference with varifold distances*, §3, (7);
the criterion in terms of parametrized velocities is derived here. -/
theorem tendsto_dist_sq_gaussian (σx σt : ℝ)
    (hk : ∀ p q, kernelValue H p q = gaussianKernel σx σt p q)
    (c : ℕ → ℝ → V) (d x : ℝ → V) (a b : ℝ)
    (hc : ∀ n, ContinuousOn (c n) (uIcc a b)) (hv : ∀ n, ContinuousOn (deriv (c n)) (uIcc a b))
    (hr : ∀ n s, s ∈ uIcc a b → deriv (c n) s ≠ 0)
    (hd : ContinuousOn (deriv d) (uIcc a b)) (hd₀ : ∀ s ∈ uIcc a b, deriv d s ≠ 0)
    (hp : ∀ s ∈ uIcc a b, Filter.Tendsto (fun n => c n s) Filter.atTop (𝓝 (d s)))
    (hu : TendstoUniformlyOn (fun n => deriv (c n)) (deriv d) Filter.atTop (uIcc a b)) :
    Filter.Tendsto (fun n => ((pseudoMetric H a b).dist x (c n)) ^ 2) Filter.atTop
      (𝓝 (((pseudoMetric H a b).dist x d) ^ 2)) := by
  classical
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

end GaussianPairing

end OrientedVarifold
