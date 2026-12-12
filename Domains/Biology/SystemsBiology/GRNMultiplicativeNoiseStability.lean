/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Diffusion.RankOneLyapunov
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Quadratic stability certificates for the intrinsic-noise regulatory network

The interaction matrix `N` and fluctuation matrix `M` act on equilibrium-centered concentrations.
One scalar noise drives all components, so the Itô correction is `Mᵀ P M`. The mathematical model
here specifies the diffusion in law by its stopped martingale problem, not by selecting a
particular realization of the driving Brownian motion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal Matrix

namespace RegulatoryNetwork

variable {ι : Type*} [Fintype ι]

private noncomputable def pairing (P : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toBilin'Aux P))

private lemma pairing_apply (P : Matrix ι ι ℝ) (x y : ι → ℝ) :
    pairing P x y = x ⬝ᵥ P *ᵥ y := by
  classical
  exact Matrix.toBilin'_apply' ..

private lemma fderiv_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    fderiv ℝ (fun z => B z z) x = (B + B.flip) x := by
  ext y
  have h := congrArg (fun (L : E →L[ℝ] ℝ) => L y)
    (B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).fderiv
  simpa using h

private lemma generator_energy (P : Matrix ι ι ℝ) (b σ : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    rankOneDiffusionGenerator b σ (fun z => pairing P z z) x =
      pairing P x (b x) + pairing P (b x) x + pairing P (σ x) (σ x) := by
  have hfun : fderiv ℝ (fun z => pairing P z z) = ⇑(pairing P + (pairing P).flip) :=
    funext (fderiv_energy _)
  rw [rankOneDiffusionGenerator, hfun, ContinuousLinearMap.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply]
  ring

private lemma vertex_energy {N M P : Matrix ι ι ℝ}
    (h : (-(P * N + Nᵀ * P + Mᵀ * P * M)).PosSemidef) (x : ι → ℝ) :
    pairing P x (N *ᵥ x) + pairing P (N *ᵥ x) x + pairing P (M *ᵥ x) (M *ᵥ x) ≤ 0 := by
  have he : x ⬝ᵥ (P * N + Nᵀ * P + Mᵀ * P * M) *ᵥ x ≤ 0 := by
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] using
      h.dotProduct_mulVec_nonneg x
  convert he using 1
  simp only [pairing_apply, add_mulVec, dotProduct_add, ← mulVec_mulVec]
  congr 1
  · rw [dotProduct_mulVec x Nᵀ, vecMul_transpose]
  · rw [dotProduct_mulVec x Mᵀ, vecMul_transpose]

private lemma stable_of_quadratic {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b σ : (ι → ℝ) → ι → ℝ} (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (h : ∀ x, pairing P x (b x) + pairing P (b x) x + pairing P (σ x) (σ x) ≤ 0) :
    StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem b σ F μ) := by
  apply stableInProbabilityAtZero_of_generator_nonpos (V := fun z => pairing P z z) F μ
  · exact (pairing P).contDiff.clm_apply contDiff_id
  · simp
  · intro x hx
    simpa [pairing_apply] using hP.dotProduct_mulVec_pos hx
  · intro x
    exact (generator_energy P b σ x).le.trans (h x)

/-- Let `b` and `σ` be the drift and single intrinsic-noise vector field on the finite space
of equilibrium-centered concentrations. If both vanish at zero, and a `C²` real function `V`
vanishes at zero, is positive elsewhere, and satisfies `DV[b] + D²V[σ,σ]/2 ≤ 0` everywhere,
the constant zero path solves the stopped martingale problem under the probability law `μ`
and filtration `F`, and the equilibrium is stable in probability: for every `r, ε > 0`, all
solutions from sufficiently small deterministic initial states have probability at most `ε`
of ever reaching radius `r` in the maximum norm.

Sources: B.-S. Chen and Y.-C. Wang, *BMC Bioinformatics* 7 (2006), 52, Theorem 2,
Eqs. (4), (8) and (A3), <https://doi.org/10.1186/1471-2105-7-52>. -/
theorem nonlinear_equilibrium_stableInProbability {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b σ : (ι → ℝ) → ι → ℝ} (hb : b 0 = 0) (hσ : σ 0 = 0)
    {V : (ι → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (hV0 : V 0 = 0)
    (hp : ∀ x ≠ 0, 0 < V x) (hL : ∀ x, rankOneDiffusionGenerator b σ V x ≤ 0) :
    SolvesRankOneMartingaleProblem b σ F μ 0 (fun _ _ => 0) ∧
      StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem b σ F μ) := by
  refine ⟨?_, stableInProbabilityAtZero_of_generator_nonpos F μ hV hV0 hp hL⟩
  refine ⟨ae_of_all _ fun _ => rfl, ae_of_all _ fun _ => continuous_const,
    fun _ => stronglyMeasurable_const, ?_⟩
  intro r _ f _
  constructor
  · intro T
    exact ae_of_all _ fun ω => by simp [rankOneDiffusionGenerator, hb, hσ]
  · simpa [rankOneDiffusionGenerator, hb, hσ] using (martingale_const F μ (f 0))

/-- Suppose the real interaction matrix `N` and fluctuation matrix `M` act on concentrations
indexed by a finite set, with drift `Nx` and one scalar-noise vector `Mx`. Let `μ` be a
probability measure and `F` a filtration. If a positive definite (hence symmetric) real matrix
`P` has `−(PN + NᵀP + MᵀPM)` positive semidefinite, zero is stable in probability for every
solution in the stopped martingale-problem sense: for all `r, ε > 0`, sufficiently small
deterministic initial states have probability at most `ε` of reaching radius `r` at any time.
The finite-coordinate norm here is the maximum norm.

Sources: B.-S. Chen and Y.-C. Wang, “On the attenuation and amplification of molecular noise in
genetic regulatory networks”, *BMC Bioinformatics* 7 (2006), 52, Theorem 1, Eqs. (2), (7)
and (A1), <https://doi.org/10.1186/1471-2105-7-52>. -/
theorem linear_stableInProbabilityAtZero {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ] (N M P : Matrix ι ι ℝ)
    (hP : P.PosDef) (hL : (-(P * N + Nᵀ * P + Mᵀ * P * M)).PosSemidef) :
    StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem (N *ᵥ ·) (M *ᵥ ·) F μ) :=
  stable_of_quadratic F μ P hP (vertex_energy hL)

/-- For differentiable drift `b` and noise vector `σ` on a finite-dimensional concentration
space, suppose both vanish at zero and every joint Jacobian `(Db,Dσ)` lies in the convex hull
of the same vertex pairs `(Nᵢ,Mᵢ)`. If one symmetric positive definite real `P` has
`−(PNᵢ + NᵢᵀP + MᵢᵀPMᵢ)` positive semidefinite at every vertex, zero is stable in probability
for the single-noise stopped martingale problem with drift `b` and noise vector `σ`, under
any probability measure `μ` and filtration `F`. The event is reaching or crossing the specified
radius in the maximum norm at any nonnegative time. The vertex index may be any type; in
particular it may be a finite list as in the polytopic criterion.

Sources: B.-S. Chen and Y.-C. Wang, *BMC Bioinformatics* 7 (2006), 52, Remark 2(ii),
Eqs. (9)–(10), <https://doi.org/10.1186/1471-2105-7-52>. The supporting-linear-functional
argument for passing from the Jacobians to the vector fields is derived here. -/
theorem polytopic_stableInProbabilityAtZero {κ Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {b σ : (ι → ℝ) → ι → ℝ} (hb : Differentiable ℝ b) (hσ : Differentiable ℝ σ)
    (hb0 : b 0 = 0) (hσ0 : σ 0 = 0) (N M : κ → Matrix ι ι ℝ)
    (hJ : ∀ z, (fderiv ℝ b z, fderiv ℝ σ z) ∈ convexHull ℝ
      (range fun i => ((N i).mulVecLin.toContinuousLinearMap,
        (M i).mulVecLin.toContinuousLinearMap))) (P : Matrix ι ι ℝ) (hP : P.PosDef)
    (hL : ∀ i, (-(P * N i + (N i)ᵀ * P + (M i)ᵀ * P * M i)).PosSemidef) :
    StableInProbabilityAtZero μ (SolvesRankOneMartingaleProblem b σ F μ) := by
  apply stable_of_quadratic F μ P hP
  intro x
  let B := pairing P
  let ℓ := (B + B.flip) x
  let k := (B + B.flip) (σ x)
  let ev := ContinuousLinearMap.apply ℝ (ι → ℝ) x
  let L := (ℓ.comp ev).coprod (k.comp ev)
  have hvertex (i : κ) : ℓ (N i *ᵥ x) + k (M i *ᵥ x) ≤ B (σ x) (σ x) := by
    let w := M i *ᵥ x
    have hp : 0 ≤ B (w - σ x) (w - σ x) := by
      simpa only [B, pairing_apply, star_trivial] using
        hP.posSemidef.dotProduct_mulVec_nonneg (w - σ x)
    have hv := vertex_energy (hL i) x
    change B x (N i *ᵥ x) + B (N i *ᵥ x) x + B w w ≤ 0 at hv
    change (B x (N i *ᵥ x) + B (N i *ᵥ x) x) + (B (σ x) w + B w (σ x)) ≤ _
    simp only [map_sub, _root_.sub_apply] at hp
    linarith
  have hder (z : ι → ℝ) : ℓ (fderiv ℝ b z x) + k (fderiv ℝ σ z x) ≤ B (σ x) (σ x) := by
    let S := range fun i => ((N i).mulVecLin.toContinuousLinearMap,
      (M i).mulVecLin.toContinuousLinearMap)
    let H := L ⁻¹' Iic (B (σ x) (σ x))
    have hc : Convex ℝ H := (convex_Iic _).linear_preimage L.toLinearMap
    have hsub : S ⊆ H := by
      rintro _ ⟨i, rfl⟩
      exact hvertex i
    have hm : (fderiv ℝ b z, fderiv ℝ σ z) ∈ H := (convexHull_min hsub hc) (hJ z)
    exact hm
  let g (t : ℝ) := ℓ (b (t • x)) + k (σ (t • x))
  let g' (t : ℝ) := ℓ (fderiv ℝ b (t • x) x) + k (fderiv ℝ σ (t • x) x)
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have hline : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h₁ : HasDerivAt (fun s : ℝ => b (s • x)) (fderiv ℝ b (t • x) x) t :=
      HasFDerivAt.comp_hasDerivAt t (hb (t • x)).hasFDerivAt hline
    have h₂ : HasDerivAt (fun s : ℝ => σ (s • x)) (fderiv ℝ σ (t • x) x) t :=
      HasFDerivAt.comp_hasDerivAt t (hσ (t • x)).hasFDerivAt hline
    exact (HasFDerivAt.comp_hasDerivAt t ℓ.hasFDerivAt h₁).add
      (HasFDerivAt.comp_hasDerivAt t k.hasFDerivAt h₂)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn (fun t _ => hg t)
  have hc' : g' c = ℓ (b x) + k (σ x) := by simpa [g, hb0, hσ0] using hc
  have he : g' c ≤ B (σ x) (σ x) := hder _
  rw [hc'] at he
  change (B x (b x) + B (b x) x) + (B (σ x) (σ x) + B (σ x) (σ x)) ≤ _ at he
  change B x (b x) + B (b x) x + B (σ x) (σ x) ≤ 0
  linarith

end RegulatoryNetwork
