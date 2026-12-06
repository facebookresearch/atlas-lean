/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp


/-!
# Free-energy decay of the multiphase Cahn–Hilliard–Darcy tumour model

For a smooth solution on an open convex time set and a bounded open spatial domain, the free
energy is antitone when both mobility tensors have nonnegative quadratic forms, the phase and
species sources vanish along the solution, and the integral of the divergence of the energy
flux vanishes. The proof establishes the pointwise source-free energy balance, differentiates
under the spatial integral using smoothness and compact bounds, and applies the derivative
criterion for antitonicity.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyAntitoneOnFreeEnergy

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open MetaMathlibExt
open scoped ContDiff

private lemma smooth_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun q => fderiv ℝ f q v) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
private lemma space_eq {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    partialDeriv (fun y => f (t, y)) k x =
      fderiv ℝ f (t, x) (0, Pi.single k (1 : ℝ)) := by
  have hline : HasDerivAt (fun s : ℝ => (t, x + s • Pi.single k (1 : ℝ)))
      (0, Pi.single k (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_const 0 t).prodMk
      (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (Pi.single k (1 : ℝ))).const_add x)
  have hfd : HasFDerivAt f (fderiv ℝ f (t, x)) (t, x + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
    simpa using (hf.differentiable (by simp) (t, x)).hasFDerivAt
  have h := (hfd.comp_hasDerivAt 0 hline).deriv
  simpa [partialDeriv, Function.comp_def] using h
private lemma time_eq {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  exact ((hf.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
private lemma smooth_space {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (k : Fin d) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => partialDeriv (fun y => f (q.1, y)) k q.2) := by
  simp_rw [space_eq f hf]
  exact smooth_direction f hf _
private lemma smooth_time {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => deriv (fun s => f (s, q.2)) q.1) := by
  simp_rw [time_eq f hf]
  exact smooth_direction f hf _
private lemma time_space_commute {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    deriv (fun s => partialDeriv (fun y => f (s, y)) k x) t =
      partialDeriv (fun y => deriv (fun s => f (s, y)) t) k x := by
  rw [time_eq _ (smooth_space f hf k), space_eq _ (smooth_time f hf)]
  simp_rw [space_eq f hf, time_eq f hf]
  have hfd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t, x)
  rw [fderiv_clm_apply hfd (differentiableAt_const _),
    fderiv_clm_apply hfd (differentiableAt_const _)]
  simpa using hf.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, Pi.single k (1 : ℝ))

private lemma clm_pi {n : ℕ} (l : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    l v = ∑ i, v i * l (Pi.single i (1 : ℝ)) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp
private lemma clm_prod {L M : ℕ}
    (l : ((Fin L → ℝ) × (Fin M → ℝ)) →L[ℝ] ℝ) (v : Fin L → ℝ) (w : Fin M → ℝ) :
    l (v, w) = (∑ i, v i * l (Pi.single i (1 : ℝ), 0)) +
      ∑ m, w m * l (0, Pi.single m (1 : ℝ)) := by
  have h : (v, w) = (v, 0) + (0, w) := by simp
  rw [h, map_add]
  change (l.comp (ContinuousLinearMap.inl ℝ _ _)) v +
    (l.comp (ContinuousLinearMap.inr ℝ _ _)) w = _
  rw [clm_pi, clm_pi]
  rfl
private lemma phase_axis {L M : ℕ} (f : (Fin L → ℝ) × (Fin M → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (u : Fin L → ℝ) (s : Fin M → ℝ) (i : Fin L) :
    partialDeriv (fun z => f (z, s)) i u = fderiv ℝ f (u, s) (Pi.single i (1 : ℝ), 0) := by
  simpa [lineDeriv, partialDeriv] using
    (hf.differentiable (by simp) (u, s)).lineDeriv_eq_fderiv (v := (Pi.single i (1 : ℝ), 0))
private lemma species_axis {L M : ℕ} (f : (Fin L → ℝ) × (Fin M → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (u : Fin L → ℝ) (s : Fin M → ℝ) (m : Fin M) :
    partialDeriv (fun z => f (u, z)) m s = fderiv ℝ f (u, s) (0, Pi.single m (1 : ℝ)) := by
  simpa [lineDeriv, partialDeriv] using
    (hf.differentiable (by simp) (u, s)).lineDeriv_eq_fderiv (v := (0, Pi.single m (1 : ℝ)))
private lemma grad_axis {L d : ℕ}
    (a : (Fin L → ℝ) → (Fin L → Fin d → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin L → Fin d → ℝ) => a z.1 z.2)
    (u : Fin L → ℝ) (G : Fin L → Fin d → ℝ) (i : Fin L) (k : Fin d) :
    gradEnergyGrad a u G i k =
      fderiv ℝ (fun z : (Fin L → ℝ) × (Fin L → Fin d → ℝ) => a z.1 z.2)
        (u, G) (0, Pi.single i (Pi.single k (1 : ℝ))) := by
  simpa [lineDeriv, gradEnergyGrad] using
    (ha.differentiable (by simp) (u, G)).lineDeriv_eq_fderiv
      (v := (0, Pi.single i (Pi.single k (1 : ℝ))))
private lemma clm_matrix {L d : ℕ} (l : (Fin L → Fin d → ℝ) →L[ℝ] ℝ)
    (G : Fin L → Fin d → ℝ) :
    l G = ∑ i, ∑ k, G i k * l (Pi.single i (Pi.single k (1 : ℝ))) := by
  have h : G = ∑ i, ∑ k, G i k • Pi.single i (Pi.single k (1 : ℝ)) := by
    ext i k
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, ite_apply]
  conv_lhs => rw [h]
  simp
private lemma clm_prod_matrix {L d : ℕ}
    (l : ((Fin L → ℝ) × (Fin L → Fin d → ℝ)) →L[ℝ] ℝ)
    (v : Fin L → ℝ) (G : Fin L → Fin d → ℝ) :
    l (v, G) = (∑ i, v i * l (Pi.single i (1 : ℝ), 0)) +
      ∑ i, ∑ k, G i k * l (0, Pi.single i (Pi.single k (1 : ℝ))) := by
  have h : (v, G) = (v, 0) + (0, G) := by simp
  rw [h, map_add]
  change (l.comp (ContinuousLinearMap.inl ℝ _ _)) v +
    (l.comp (ContinuousLinearMap.inr ℝ _ _)) G = _
  rw [clm_pi, clm_matrix]
  rfl
private lemma phase_grad_axis {L d : ℕ}
    (a : (Fin L → ℝ) → (Fin L → Fin d → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin L → Fin d → ℝ) => a z.1 z.2)
    (u : Fin L → ℝ) (G : Fin L → Fin d → ℝ) (i : Fin L) :
    gradEnergyPhase a u G i =
      fderiv ℝ (fun z : (Fin L → ℝ) × (Fin L → Fin d → ℝ) => a z.1 z.2)
        (u, G) (Pi.single i (1 : ℝ), 0) := by
  simpa [lineDeriv, gradEnergyPhase, partialDeriv] using
    (ha.differentiable (by simp) (u, G)).lineDeriv_eq_fderiv
      (v := (Pi.single i (1 : ℝ), 0))
private lemma chem_chain {L M : ℕ} (N : (Fin L → ℝ) → (Fin M → ℝ) → ℝ)
    (hN : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin M → ℝ) => N z.1 z.2)
    (u : ℝ → Fin L → ℝ) (s : ℝ → Fin M → ℝ)
    (u' : Fin L → ℝ) (s' : Fin M → ℝ) (t : ℝ)
    (hu : HasDerivAt u u' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun r => N (u r) (s r))
      ((∑ i, chemPhase N (u t) (s t) i * u' i) +
        ∑ m, chemSpecies N (u t) (s t) m * s' m) t := by
  have h := (hN.differentiable (by simp) (u t, s t)).hasFDerivAt.comp_hasDerivAt t
    (hu.prodMk hs)
  rw [clm_prod] at h
  simp_rw [← phase_axis _ hN, ← species_axis _ hN] at h
  simpa [Function.comp_def, chemPhase, chemSpecies, mul_comm] using h
private lemma grad_chain {L d : ℕ}
    (a : (Fin L → ℝ) → (Fin L → Fin d → ℝ) → ℝ)
    (ha : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin L → Fin d → ℝ) => a z.1 z.2)
    (u : ℝ → Fin L → ℝ) (G : ℝ → Fin L → Fin d → ℝ)
    (u' : Fin L → ℝ) (G' : Fin L → Fin d → ℝ) (t : ℝ)
    (hu : HasDerivAt u u' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun r => a (u r) (G r))
      ((∑ i, gradEnergyPhase a (u t) (G t) i * u' i) +
        ∑ i, ∑ k, gradEnergyGrad a (u t) (G t) i k * G' i k) t := by
  have h := (ha.differentiable (by simp) (u t, G t)).hasFDerivAt.comp_hasDerivAt t
    (hu.prodMk hG)
  rw [clm_prod_matrix] at h
  simp_rw [← phase_grad_axis _ ha, ← grad_axis _ ha] at h
  simpa [Function.comp_def, mul_comm] using h
private lemma phase_grad_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => spatialGrad (X.φ q.1) q.2) := by
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun k =>
    smooth_space _ (hX.contDiff_φ i) k
private lemma aGrad_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω)
    (i : Fin L) (k : Fin d) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) =>
      gradEnergyGrad P.a (X.φ q.1 q.2) (spatialGrad (X.φ q.1) q.2) i k) := by
  simp_rw [grad_axis _ P.contDiff_a]
  exact (smooth_direction _ P.contDiff_a _).comp
    ((contDiff_pi.mpr hX.contDiff_φ).prodMk (phase_grad_smooth P X hX))
private lemma speciesPot_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) (m : Fin M) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => speciesPot P X q.1 q.2 m) := by
  simp_rw [speciesPot, chemSpecies, species_axis _ P.contDiff_N]
  exact (smooth_direction _ P.contDiff_N _).comp
    ((contDiff_pi.mpr hX.contDiff_φ).prodMk (contDiff_pi.mpr hX.contDiff_σ))
private lemma projPot_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) (i : Fin L) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => projChemPot X q.1 q.2 i) := by
  simp only [projChemPot, tangentProj]
  exact (hX.contDiff_μ i).sub ((ContDiff.sum fun j _ => hX.contDiff_μ j).div_const _)
private lemma phaseFlux_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω)
    (i : Fin L) (k : Fin d) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => phaseFlux P X q.1 q.2 i k) := by
  exact ContDiff.sum fun j _ =>
    ((P.contDiff_C i j).comp ((contDiff_pi.mpr hX.contDiff_φ).prodMk
      (contDiff_pi.mpr hX.contDiff_σ))).mul (smooth_space _ (projPot_smooth P X hX j) k)
private lemma speciesFlux_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω)
    (m : Fin M) (k : Fin d) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => speciesFlux P X q.1 q.2 m k) := by
  exact ContDiff.sum fun l _ =>
    ((P.contDiff_D m l).comp ((contDiff_pi.mpr hX.contDiff_φ).prodMk
      (contDiff_pi.mpr hX.contDiff_σ))).mul (smooth_space _ (speciesPot_smooth P X hX l) k)
private lemma energy_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => energyDensity P X q.1 q.2) := by
  exact (contDiff_const.mul (P.contDiff_Ψ.comp (contDiff_pi.mpr hX.contDiff_φ))).add
    (contDiff_const.mul (P.contDiff_a.comp ((contDiff_pi.mpr hX.contDiff_φ).prodMk
      (phase_grad_smooth P X hX)))) |>.add
    (P.contDiff_N.comp ((contDiff_pi.mpr hX.contDiff_φ).prodMk
      (contDiff_pi.mpr hX.contDiff_σ)))
private lemma partial_sum {n d : ℕ} (f : Fin n → ℝ × (Fin d → ℝ) → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    partialDeriv (fun y => ∑ i, f i (t, y)) k x =
      ∑ i, partialDeriv (fun y => f i (t, y)) k x := by
  rw [space_eq _ (ContDiff.sum fun i _ => hf i)]
  rw [fderiv_fun_sum fun i _ => (hf i).differentiable (by simp) (t, x)]
  simp [space_eq _ (hf _)]
private lemma partial_mul {d : ℕ} (f g : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    partialDeriv (fun y => f (t, y) * g (t, y)) k x =
      partialDeriv (fun y => f (t, y)) k x * g (t, x) +
        f (t, x) * partialDeriv (fun y => g (t, y)) k x := by
  rw [space_eq _ (hf.mul hg), fderiv_fun_mul (hf.differentiable (by simp) (t, x))
    (hg.differentiable (by simp) (t, x))]
  simp [space_eq _ hf, space_eq _ hg, smul_eq_mul, mul_comm, add_comm]
private lemma div_product {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (v : ℝ → (Fin d → ℝ) → Fin d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hv : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => v q.1 q.2 k)
    (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun y k => f (t, y) * v t y k) x =
      (∑ k, partialDeriv (fun y => f (t, y)) k x * v t x k) +
        f (t, x) * spatialDiv (v t) x := by
  simp only [spatialDiv, partial_mul _ _ hf (hv _), Finset.sum_add_distrib, Finset.mul_sum]
private lemma div_pairing {n d : ℕ} (f : ℝ → (Fin d → ℝ) → Fin n → ℝ)
    (J : ℝ → (Fin d → ℝ) → Fin n → Fin d → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => f q.1 q.2 i)
    (hJ : ∀ i k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => J q.1 q.2 i k)
    (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun y k => ∑ i, J t y i k * f t y i) x =
      (∑ i, spatialDiv (fun y k => J t y i k) x * f t x i) +
        ∑ i, ∑ k, J t x i k * spatialGrad (f t) x i k := by
  simp only [spatialDiv, spatialGrad]
  simp_rw [partial_sum _ (fun i => (hJ i _).mul (hf i))]
  simp_rw [partial_mul _ _ (hJ _ _) (hf _)]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_comm
private lemma time_simplex {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hX : IsSmoothSolution P X I Ω)
    (t : ℝ) (ht : t ∈ I) (x : Fin d → ℝ) (hx : x ∈ Ω) :
    ∑ i, timeDeriv X.φ t x i = 0 := by
  have hn : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
  have he : (fun s => ∑ i, X.φ s x i) =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    hn.mono fun s hs => hX.sum_φ s hs x hx
  have hh := he.deriv_eq
  have hd : ∀ i, DifferentiableAt ℝ (fun s => X.φ s x i) t := by
    intro i
    simpa [Function.comp_def] using
      ((hX.contDiff_φ i).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
        (by simp) t
  rw [deriv_fun_sum (u := Finset.univ) (A := fun i s => X.φ s x i) (fun i _ => hd i)] at hh
  simpa [timeDeriv] using hh
private lemma space_simplex {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hX : IsSmoothSolution P X I Ω)
    (t : ℝ) (ht : t ∈ I) (x : Fin d → ℝ) (hx : x ∈ Ω) (k : Fin d) :
    ∑ i, spatialGrad (X.φ t) x i k = 0 := by
  have hn : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
  have he : (fun y => ∑ i, X.φ t y i) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    hn.mono fun y hy => hX.sum_φ t ht y hy
  have hh := congrArg (fun l : (Fin d → ℝ) →L[ℝ] ℝ => l (Pi.single k (1 : ℝ))) he.fderiv_eq
  have hs : ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => ∑ i, X.φ q.1 q.2 i) :=
    ContDiff.sum fun i _ => hX.contDiff_φ i
  have hd : DifferentiableAt ℝ (fun y => ∑ i, X.φ t y i) x := by
    simpa [Function.comp_def] using
      (hs.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp) x
  rw [← partialDeriv_eq_fderiv_apply _ k x hd] at hh
  simpa [partial_sum _ hX.contDiff_φ, spatialGrad] using hh
private lemma time_hasDeriv {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s => f (s, x)) (deriv (fun s => f (s, x)) t) t := by
  have hd : DifferentiableAt ℝ (fun s => f (s, x)) t := by
    simpa [Function.comp_def] using
      (hf.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) t
  exact hd.hasDerivAt
private lemma density_derivative {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω)
    (t : ℝ) (ht : t ∈ I) (x : Fin d → ℝ) (hx : x ∈ Ω) :
    deriv (fun s => energyDensity P X s x) t =
      (∑ i, X.μ t x i * timeDeriv X.φ t x i) +
      (∑ m, speciesPot P X t x m * timeDeriv X.σ t x m) +
      P.B * spatialDiv (fun y k => ∑ i,
        gradEnergyGrad P.a (X.φ t y) (spatialGrad (X.φ t) y) i k * timeDeriv X.φ t y i) x := by
  have hu : HasDerivAt (fun s => X.φ s x) (timeDeriv X.φ t x) t :=
    hasDerivAt_pi.mpr fun i => time_hasDeriv _ (hX.contDiff_φ i) t x
  have hs : HasDerivAt (fun s => X.σ s x) (timeDeriv X.σ t x) t :=
    hasDerivAt_pi.mpr fun m => time_hasDeriv _ (hX.contDiff_σ m) t x
  have hG : HasDerivAt (fun s => spatialGrad (X.φ s) x)
      (spatialGrad (timeDeriv X.φ t) x) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro k
    have hh := time_hasDeriv _ (smooth_space _ (hX.contDiff_φ i) k) t x
    rw [time_space_commute _ (hX.contDiff_φ i)] at hh
    exact hh
  have hΨ := (P.contDiff_Ψ.differentiable (by simp) (X.φ t x)).hasFDerivAt.comp_hasDerivAt t hu
  rw [clm_pi] at hΨ
  simp_rw [← partialDeriv_eq_fderiv_apply _ _ _ (P.contDiff_Ψ.differentiable (by simp) _)] at hΨ
  have ha := grad_chain P.a P.contDiff_a _ _ _ _ t hu hG
  have hN := chem_chain P.N P.contDiff_N _ _ _ _ t hu hs
  have he := ((hΨ.const_mul P.A).add (ha.const_mul P.B)).add hN
  have hd := he.deriv
  change deriv (fun s => energyDensity P X s x) t = _ at hd
  rw [hd]
  rw [div_pairing (timeDeriv X.φ)
    (fun s y => gradEnergyGrad P.a (X.φ s y) (spatialGrad (X.φ s) y))
    (fun i => smooth_time _ (hX.contDiff_φ i)) (aGrad_smooth P X hX) t x]
  simp_rw [hX.chemPot_eq t ht x hx]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_add, mul_sub, speciesPot, mul_comm, mul_left_comm]
  ring
private lemma chem_spatial {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω)
    (t : ℝ) (x : Fin d → ℝ) (k : Fin d) :
    partialDeriv (fun y => P.N (X.φ t y) (X.σ t y)) k x =
      (∑ i, chemPhase P.N (X.φ t x) (X.σ t x) i * spatialGrad (X.φ t) x i k) +
        ∑ m, speciesPot P X t x m * spatialGrad (X.σ t) x m k := by
  have hline : ContDiff ℝ ∞ (fun r : ℝ => (t, x + r • Pi.single k (1 : ℝ))) :=
    contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hu : HasDerivAt (fun r : ℝ => X.φ t (x + r • Pi.single k (1 : ℝ)))
      (fun i => spatialGrad (X.φ t) x i k) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hd : DifferentiableAt ℝ (fun r : ℝ => X.φ t (x + r • Pi.single k (1 : ℝ)) i) 0 := by
      simpa [Function.comp_def] using ((hX.contDiff_φ i).comp hline).differentiable (by simp) 0
    exact hd.hasDerivAt
  have hs : HasDerivAt (fun r : ℝ => X.σ t (x + r • Pi.single k (1 : ℝ)))
      (fun m => spatialGrad (X.σ t) x m k) 0 := by
    apply hasDerivAt_pi.mpr
    intro m
    have hd : DifferentiableAt ℝ (fun r : ℝ => X.σ t (x + r • Pi.single k (1 : ℝ)) m) 0 := by
      simpa [Function.comp_def] using ((hX.contDiff_σ m).comp hline).differentiable (by simp) 0
    exact hd.hasDerivAt
  simpa [partialDeriv, speciesPot] using
    (chem_chain P.N P.contDiff_N _ _ _ _ 0 hu hs).deriv
private lemma div_congr {d : ℕ} (f g : (Fin d → ℝ) → Fin d → ℝ)
    (x : Fin d → ℝ) (h : f =ᶠ[𝓝 x] g) : spatialDiv f x = spatialDiv g x := by
  apply Finset.sum_congr rfl
  intro k _
  have hc : Tendsto (fun r : ℝ => x + r • Pi.single k (1 : ℝ)) (𝓝 0) (𝓝 x) := by
    have hh : Continuous (fun r : ℝ => x + r • Pi.single k (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hh.tendsto 0
  have he : (fun r : ℝ => f (x + r • Pi.single k (1 : ℝ)) k) =ᶠ[𝓝 0]
      fun r => g (x + r • Pi.single k (1 : ℝ)) k := by
    filter_upwards [h.comp_tendsto hc] with r hr
    exact congrFun hr k
  exact he.deriv_eq
private lemma div_add {d : ℕ} (f g : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => f q.1 q.2 k)
    (hg : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => g q.1 q.2 k)
    (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun y k => f t y k + g t y k) x = spatialDiv (f t) x + spatialDiv (g t) x := by
  unfold spatialDiv
  simp_rw [space_eq _ ((hf _).add (hg _))]
  simp_rw [fderiv_fun_add ((hf _).differentiable (by simp) (t, x))
    ((hg _).differentiable (by simp) (t, x))]
  simp [space_eq _ (hf _), space_eq _ (hg _), Finset.sum_add_distrib]
private lemma div_sub {d : ℕ} (f g : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => f q.1 q.2 k)
    (hg : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => g q.1 q.2 k)
    (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun y k => f t y k - g t y k) x = spatialDiv (f t) x - spatialDiv (g t) x := by
  unfold spatialDiv
  simp_rw [space_eq _ ((hf _).sub (hg _))]
  simp_rw [fderiv_fun_sub ((hf _).differentiable (by simp) (t, x))
    ((hg _).differentiable (by simp) (t, x))]
  simp [space_eq _ (hf _), space_eq _ (hg _), Finset.sum_sub_distrib]
private lemma div_const_mul {d : ℕ} (f : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => f q.1 q.2 k)
    (a t : ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun y k => a * f t y k) x = a * spatialDiv (f t) x := by
  unfold spatialDiv
  simp_rw [space_eq _ (contDiff_const.mul (hf _))]
  simp_rw [fderiv_const_mul ((hf _).differentiable (by simp) (t, x))]
  simp [space_eq _ (hf _), Finset.mul_sum]
private lemma convection_identity {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) (hX : IsSmoothSolution P X I Ω)
    (t : ℝ) (ht : t ∈ I) (x : Fin d → ℝ) (hx : x ∈ Ω)
    (hv0 : spatialDiv (X.v t) x = 0) :
    (∑ i, projChemPot X t x i * ∑ k, spatialGrad (X.φ t) x i k * X.v t x k) +
      (∑ m, speciesPot P X t x m * ∑ k, spatialGrad (X.σ t) x m k * X.v t x k) =
      (∑ k, X.v t x k ^ 2) / P.K +
        spatialDiv (fun y k => (P.N (X.φ t y) (X.σ t y) + X.p t y) * X.v t y k) x := by
  have hN : ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => P.N (X.φ q.1 q.2) (X.σ q.1 q.2)) :=
    P.contDiff_N.comp ((contDiff_pi.mpr hX.contDiff_φ).prodMk (contDiff_pi.mpr hX.contDiff_σ))
  have hgrad k : partialDeriv (fun y => P.N (X.φ t y) (X.σ t y) + X.p t y) k x =
      partialDeriv (fun y => P.N (X.φ t y) (X.σ t y)) k x + partialDeriv (X.p t) k x := by
    rw [space_eq _ (hN.add hX.contDiff_p), fderiv_fun_add
      (hN.differentiable (by simp) (t, x)) (hX.contDiff_p.differentiable (by simp) (t, x))]
    simp [space_eq _ hN, space_eq _ hX.contDiff_p]
  have hcoord k : ((∑ i, projChemPot X t x i * spatialGrad (X.φ t) x i k) +
      ∑ m, speciesPot P X t x m * spatialGrad (X.σ t) x m k) * X.v t x k =
      X.v t x k ^ 2 / P.K +
        partialDeriv (fun y => P.N (X.φ t y) (X.σ t y) + X.p t y) k x * X.v t x k := by
    have hp := tangentProj_dot_of_sum_eq_zero (X.μ t x)
      (fun i => spatialGrad (X.φ t) x i k) (space_simplex P X hΩ hX t ht x hx k)
    change (∑ i, projChemPot X t x i * spatialGrad (X.φ t) x i k) = _ at hp
    rw [hp, hgrad, chem_spatial P X hX]
    have hd : X.v t x k / P.K = -partialDeriv (X.p t) k x +
        (∑ i, X.μ t x i * spatialGrad (X.φ t) x i k) -
        ∑ i, chemPhase P.N (X.φ t x) (X.σ t x) i * spatialGrad (X.φ t) x i k := by
      rw [hX.darcy t ht x hx k]
      field_simp [ne_of_gt P.K_pos]
      simp [Finset.sum_sub_distrib, mul_sub, mul_comm]
      ring
    have hm := congrArg (fun r => r * X.v t x k) hd
    have hq : X.v t x k ^ 2 / P.K = (X.v t x k / P.K) * X.v t x k := by ring
    rw [hq]
    nlinarith [hm]
  rw [div_product _ X.v (hN.add hX.contDiff_p) hX.contDiff_v t x, hv0, mul_zero, add_zero]
  have hp : (∑ i, projChemPot X t x i * ∑ k, spatialGrad (X.φ t) x i k * X.v t x k) =
      ∑ k, (∑ i, projChemPot X t x i * spatialGrad (X.φ t) x i k) * X.v t x k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hs : (∑ m, speciesPot P X t x m * ∑ k, spatialGrad (X.σ t) x m k * X.v t x k) =
      ∑ k, (∑ m, speciesPot P X t x m * spatialGrad (X.σ t) x m k) * X.v t x k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hp, hs, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simpa [add_mul] using hcoord k
private lemma local_balance {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hX : IsSmoothSolution P X I Ω)
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
    (t : ℝ) (ht : t ∈ I) (x : Fin d → ℝ) (hx : x ∈ Ω) :
    spatialDiv (energyFlux P X t) x = deriv (fun s => energyDensity P X s x) t +
      dissipation P X t x := by
  let J : ℝ → (Fin d → ℝ) → Fin d → ℝ :=
    fun s y k => ∑ i, phaseFlux P X s y i k * projChemPot X s y i
  let G : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun s y k => ∑ i,
    gradEnergyGrad P.a (X.φ s y) (spatialGrad (X.φ s) y) i k * timeDeriv X.φ s y i
  let Q : ℝ → (Fin d → ℝ) → Fin d → ℝ :=
    fun s y k => ∑ m, speciesFlux P X s y m k * speciesPot P X s y m
  let V : ℝ → (Fin d → ℝ) → Fin d → ℝ :=
    fun s y k => (P.N (X.φ s y) (X.σ s y) + X.p s y) * X.v s y k
  have hJ k : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => J q.1 q.2 k :=
    ContDiff.sum fun i _ => (phaseFlux_smooth P X hX i k).mul (projPot_smooth P X hX i)
  have hG k : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => G q.1 q.2 k :=
    ContDiff.sum fun i _ => (aGrad_smooth P X hX i k).mul (smooth_time _ (hX.contDiff_φ i))
  have hQ k : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => Q q.1 q.2 k :=
    ContDiff.sum fun m _ => (speciesFlux_smooth P X hX m k).mul (speciesPot_smooth P X hX m)
  have hV k : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => V q.1 q.2 k :=
    ((P.contDiff_N.comp ((contDiff_pi.mpr hX.contDiff_φ).prodMk
      (contDiff_pi.mpr hX.contDiff_σ))).add hX.contDiff_p).mul (hX.contDiff_v k)
  have hraw : spatialDiv (energyFlux P X t) x =
      spatialDiv (fun y k => J t y k + P.B * G t y k + Q t y k - V t y k) x := by
    apply div_congr
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
    filter_upwards [hn] with y hy
    funext k
    dsimp [energyFlux, J, G, Q, V]
    rw [tangentProj_dot_of_sum_eq_zero _ _ (time_simplex P X hI hX t ht y hy)]
  rw [hraw, div_sub (fun s y k => J s y k + P.B * G s y k + Q s y k) V
    (fun k => ((hJ k).add (contDiff_const.mul (hG k))).add (hQ k)) hV t x]
  rw [div_add (fun s y k => J s y k + P.B * G s y k) Q
    (fun k => (hJ k).add (contDiff_const.mul (hG k))) hQ t x]
  rw [div_add J (fun s y k => P.B * G s y k) hJ
    (fun k => contDiff_const.mul (hG k)) t x, div_const_mul G hG]
  change spatialDiv (fun y k => ∑ i, phaseFlux P X t y i k * projChemPot X t y i) x +
    P.B * spatialDiv (G t) x +
    spatialDiv (fun y k => ∑ m, speciesFlux P X t y m k * speciesPot P X t y m) x -
    spatialDiv (V t) x = _
  rw [div_pairing (projChemPot X) (phaseFlux P X) (projPot_smooth P X hX)
    (phaseFlux_smooth P X hX),
    div_pairing (speciesPot P X) (speciesFlux P X) (speciesPot_smooth P X hX)
    (speciesFlux_smooth P X hX), density_derivative P X hX t ht x hx]
  have hv0 : spatialDiv (X.v t) x = 0 := by
    simpa [hU t ht x hx] using hX.div_v t ht x hx
  have hphase i : timeDeriv X.φ t x i = spatialDiv (fun y k => phaseFlux P X t y i k) x -
      ∑ k, spatialGrad (X.φ t) x i k * X.v t x k := by
    have hh := hX.phase_eq t ht x hx i
    rw [div_product _ X.v (hX.contDiff_φ i) hX.contDiff_v t x, hv0] at hh
    simpa [hU t ht x hx, spatialGrad] using eq_sub_of_add_eq hh
  have hspecies m : timeDeriv X.σ t x m = spatialDiv (fun y k => speciesFlux P X t y m k) x -
      ∑ k, spatialGrad (X.σ t) x m k * X.v t x k := by
    have hh := hX.species_eq t ht x hx m
    rw [div_product _ X.v (hX.contDiff_σ m) hX.contDiff_v t x, hv0] at hh
    simpa [hS t ht x hx, spatialGrad] using eq_sub_of_add_eq hh
  have hp := tangentProj_dot_of_sum_eq_zero (X.μ t x) (timeDeriv X.φ t x)
    (time_simplex P X hI hX t ht x hx)
  change (∑ i, projChemPot X t x i * timeDeriv X.φ t x i) = _ at hp
  rw [← hp]
  simp_rw [hphase, hspecies]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hc := convection_identity P X hΩ hX t ht x hx hv0
  change _ = (∑ k, X.v t x k ^ 2) / P.K + spatialDiv (V t) x at hc
  unfold dissipation
  dsimp only [G]
  simp only [mul_comm] at hc ⊢
  linarith only [hc]
private lemma bounded_integrable {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : Continuous f)
    (Ω : Set (Fin d → ℝ)) (hΩb : Bornology.IsBounded Ω) : IntegrableOn f Ω := by
  exact (ContinuousOn.integrableOn_compact hΩb.isCompact_closure hf.continuousOn).mono_set
    subset_closure
private lemma integral_derivative {d : ℕ} (f : ℝ × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (Ω : Set (Fin d → ℝ)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in Ω, f (s, x)) (∫ x in Ω, deriv (fun s => f (s, x)) t) t := by
  have hdt := smooth_time f hf
  have hfc (s : ℝ) : Continuous (fun x => f (s, x)) := by
    exact hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hdc (s : ℝ) : Continuous (fun x => deriv (fun r => f (r, x)) s) := by
    exact hdt.continuous.comp (continuous_const.prodMk continuous_id)
  have hK := (isCompact_closedBall t (1 : ℝ)).prod hΩb.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdt.continuous.continuousOn
  have hbound : ∀ᵐ x ∂volume.restrict Ω, ∀ s ∈ Metric.ball t 1,
      ‖deriv (fun r => f (r, x)) s‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    intro s hs
    exact hC (s, x) ⟨Metric.ball_subset_closedBall hs, subset_closure hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (hfc s).aestronglyMeasurable)
    (bounded_integrable _ (hfc t) Ω hΩb) (hdc t).aestronglyMeasurable hbound
    (integrableOn_const hΩb.measure_lt_top.ne)
    (Eventually.of_forall fun x s _ => time_hasDeriv f hf s x)).2
private lemma dissipation_smooth {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin d → ℝ) => dissipation P X q.1 q.2) := by
  exact ((ContDiff.sum fun i _ => ContDiff.sum fun k _ =>
    (phaseFlux_smooth P X hX i k).mul (smooth_space _ (projPot_smooth P X hX i) k)).add
    (ContDiff.sum fun m _ => ContDiff.sum fun k _ =>
      (speciesFlux_smooth P X hX m k).mul (smooth_space _ (speciesPot_smooth P X hX m) k))).add
    ((ContDiff.sum fun k _ => (hX.contDiff_v k).pow 2).div_const P.K)
/-- **The free energy is non-increasing without sources.** Let $I \subseteq \mathbb R$ be open
and convex, let $\Omega \subseteq \mathbb R^d$ be open and bounded, let $P$ be model data
(`Model`) whose mobility tensors are positive semidefinite,
$\sum_{i,j} C_{ij}(u, s)\,\xi_j \xi_i \ge 0$ and $\sum_{m,l} D_{ml}(u, s)\,\eta_l \eta_m \ge 0$
for all $u$, $s$, $\xi$ and $\eta$, and let $X$ be a smooth solution on $I \times \Omega$
(`IsSmoothSolution`) with no source terms, $U(\varphi, \sigma) = 0$ and
$S(\varphi, \sigma) = 0$ at every $(t, x) \in I \times \Omega$, and with vanishing boundary
terms, $\int_\Omega \operatorname{div} F(t, x)\,dx = 0$ at every $t \in I$ for the energy flux
$F$ = `energyFlux`. Then the free energy $\mathcal E$ is antitone on $I$.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Remark 2.1. -/
public theorem antitoneOn_freeEnergy {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hIc : Convex ℝ I) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hX : IsSmoothSolution P X I Ω)
    (hC : ∀ u s (ξ : Fin L → ℝ), 0 ≤ ∑ i, ∑ j, P.C u s i j * ξ j * ξ i)
    (hD : ∀ u s (η : Fin M → ℝ), 0 ≤ ∑ m, ∑ l, P.D u s m l * η l * η m)
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
    (hflux : ∀ t ∈ I, ∫ x in Ω, spatialDiv (energyFlux P X t) x = 0) :
    AntitoneOn (freeEnergy P X Ω) I := by
  have he := energy_smooth P X hX
  have hdt := smooth_time _ he
  have hd (t : ℝ) : HasDerivAt (freeEnergy P X Ω)
      (∫ x in Ω, deriv (fun s => energyDensity P X s x) t) t :=
    integral_derivative _ he Ω hΩ hΩb t
  apply antitoneOn_of_deriv_nonpos hIc
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
  · intro t ht
    have htI : t ∈ I := interior_subset ht
    rw [(hd t).deriv]
    have hi : IntegrableOn (fun x => deriv (fun s => energyDensity P X s x) t) Ω :=
      bounded_integrable _ (hdt.continuous.comp (continuous_const.prodMk continuous_id)) Ω hΩb
    have hj : IntegrableOn (dissipation P X t) Ω :=
      bounded_integrable _ ((dissipation_smooth P X hX).continuous.comp
        (continuous_const.prodMk continuous_id)) Ω hΩb
    have hsum : (∫ x in Ω, deriv (fun s => energyDensity P X s x) t) +
        (∫ x in Ω, dissipation P X t x) = 0 := by
      rw [← integral_add hi hj]
      calc
        (∫ x in Ω, deriv (fun s => energyDensity P X s x) t + dissipation P X t x) =
            ∫ x in Ω, spatialDiv (energyFlux P X t) x :=
          setIntegral_congr_fun hΩ.measurableSet fun x hx =>
            (local_balance P X hI hΩ hX hU hS t htI x hx).symm
        _ = 0 := hflux t htI
    have hnonneg : 0 ≤ ∫ x in Ω, dissipation P X t x :=
      integral_nonneg fun x => dissipation_nonneg P X hC hD t x
    linarith only [hsum, hnonneg]
end Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyAntitoneOnFreeEnergy
