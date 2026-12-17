/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LiouvilleArnold
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

/-! # Liouville's theorem for time-dependent Hamiltonian flows

Symmetry of the spatial Hessian makes the Hamiltonian field divergence-free.
Differentiating the integral equation in the initial point gives the variational
equation; Jacobi's formula then makes the flow Jacobian constant along each trajectory.

## References

* [D. Tong, *Classical Dynamics* (§4.2, Eqs. (4.42)–(4.50); §4.2.1, Eqs. (4.53)–(4.54);
  §4.3, Eq. (4.60))][tongClassicalDynamics].
* [V. I. Arnold, *Mathematical Methods of Classical Mechanics* (Ch. 3, §16)][arnold1989mechanics].
* [L. Susskind and G. Hrabovsky, *The Theoretical Minimum*
  (Lectures 9–10)][susskind2013minimum].
-/

open Set MeasureTheory
open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold

namespace WantedExt.Physics
namespace LiouvilleHamiltonianFlow

@[expose] public section

/-- For a real function $f$ on $\mathbb R^{2n}$, the derivative in coordinate $j$ at $x$ is
$Df(x)[e_j]$, where $e_j$ is the coordinate unit vector. Its value is zero if $f$ is not Fréchet
differentiable at $x$. -/
noncomputable def coordinateDerivative {n : ℕ} (f : E n → ℝ)
    (j : Fin (2 * n)) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))

/-- In coordinates $(p,q)$ the Hamiltonian vector at $(x,t)$ has components
$\dot p_i=-D_xH(x,t)[e_{q_i}]$ and $\dot q_i=D_xH(x,t)[e_{p_i}]$. Here $D_x$ is the full spatial
derivative at fixed time; the vector is zero when that derivative does not exist. -/
noncomputable def hamiltonianVectorField {n : ℕ} (H : E n × ℝ → ℝ)
    (t : ℝ) (x : E n) : E n :=
  ∑ i : Fin n,
    (coordinateDerivative (fun y => H (y, t)) (idxP i) x •
        EuclideanSpace.single (idxQ i) (1 : ℝ) -
      coordinateDerivative (fun y => H (y, t)) (idxQ i) x •
        EuclideanSpace.single (idxP i) (1 : ℝ))

/-- For a family of open partial homeomorphisms $\Phi_t$ and a set of times $I$, the space-time
domain consists of the pairs $(x,t)$ such that $t\in I$ and $x$ belongs to the source of
$\Phi_t$. -/
def flowDomain {n : ℕ} (Φ : ℝ → OpenPartialHomeomorph (E n) (E n))
    (I : Set ℝ) : Set (E n × ℝ) :=
  {z | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).source}

end

end LiouvilleHamiltonianFlow

open LiouvilleHamiltonianFlow

open scoped Topology ContDiff

-- Taking one spatial derivative costs one degree of joint regularity.
private lemma spatialFDeriv_contDiffAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : V × ℝ → W} {z : V × ℝ} {k : ℕ∞ω}
    (h : ContDiffAt ℝ (k + 1) F z) :
    ContDiffAt ℝ k (fun p : V × ℝ => fderiv ℝ (fun y => F (y, p.2)) p.1) z := by
  apply ContDiffAt.fderiv_succ (g := Prod.fst) _ contDiffAt_fst
  exact h.comp (z, z.1) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))

private lemma field_contDiffAt {n : ℕ} {H : E n × ℝ → ℝ} {z : E n × ℝ}
    (h : ContDiffAt ℝ 2 H z) :
    ContDiffAt ℝ 1 (fun p : E n × ℝ => hamiltonianVectorField H p.2 p.1) z := by
  have hD := spatialFDeriv_contDiffAt (k := 1) h
  unfold hamiltonianVectorField coordinateDerivative
  exact ContDiffAt.sum fun i _ => (((hD.clm_apply contDiffAt_const).smul contDiffAt_const).sub
    ((hD.clm_apply contDiffAt_const).smul contDiffAt_const))

-- The derivative of each summand has rank at most two. Its trace is the
-- difference of the two mixed partials, which agree by Hessian symmetry.
private lemma field_trace {n : ℕ} (H : E n × ℝ → ℝ) (t : ℝ) (x : E n)
    (h : ContDiffAt ℝ 2 (fun y => H (y, t)) x) :
    LinearMap.trace ℝ (E n) (fderiv ℝ (hamiltonianVectorField H t) x).toLinearMap =
      ∑ i : Fin n, (coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxP i))
        (idxQ i) x - coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxQ i))
        (idxP i) x) ∧
    (∑ i : Fin n, (coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxP i))
        (idxQ i) x - coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxQ i))
        (idxP i) x)) = 0 := by
  let f := fun y => H (y, t)
  let e := fun j : Fin (2 * n) => EuclideanSpace.single j (1 : ℝ)
  let D := fderiv ℝ (fderiv ℝ f) x
  let L := fun j => (ContinuousLinearMap.apply ℝ ℝ (e j)).comp D
  have hD := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL (j) : HasFDerivAt (coordinateDerivative f j) (L j) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hD.hasFDerivAt
  have hfield := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n) _ =>
    ((hL (idxP i)).smul_const (e (idxQ i))).sub ((hL (idxQ i)).smul_const (e (idxP i)))
  constructor
  · rw [show fderiv ℝ (hamiltonianVectorField H t) x = _ from hfield.fderiv]
    rw [ContinuousLinearMap.toLinearMap_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousLinearMap.toLinearMap_sub, map_sub]
    change LinearMap.trace ℝ _ ((L _).toLinearMap.smulRight _) -
      LinearMap.trace ℝ _ ((L _).toLinearMap.smulRight _) =
      fderiv ℝ (coordinateDerivative f _) x _ - fderiv ℝ (coordinateDerivative f _) x _
    simp only [LinearMap.trace_smulRight, (hL _).fderiv]
    rfl
  · apply Finset.sum_eq_zero
    intro i _
    change fderiv ℝ (coordinateDerivative f _) x _ - fderiv ℝ (coordinateDerivative f _) x _ = 0
    rw [(hL _).fderiv, (hL _).fderiv, sub_eq_zero]
    exact h.isSymmSndFDerivAt (by norm_num) _ _

-- Integrate the time derivative on a small rectangle inside the open domain.
-- Differentiation under the integral sign then gives the time derivative of the spatial Jacobian.
private lemma spatialFDeriv_hasDerivAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {S : Set (V × ℝ)}
    {F G : V × ℝ → W} (hS : IsOpen S)
    (hF : ∀ p ∈ S, ContDiffAt ℝ 1 F p) (hG : ∀ p ∈ S, ContDiffAt ℝ 1 G p)
    (htime : ∀ p ∈ S, HasDerivAt (fun r => F (p.1, r)) (G p) p.2)
    {x : V} {t : ℝ} (hp : (x, t) ∈ S) :
    HasDerivAt (fun r => fderiv ℝ (fun y => F (y, r)) x)
      (fderiv ℝ (fun y => G (y, t)) x) t := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hS.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hv
  let J := Metric.ball t ε
  have ht : t ∈ J := Metric.mem_ball_self hε
  have hrect {y r} (hy : y ∈ u) (hr : r ∈ J) : (y, r) ∈ S := huv ⟨hy, hball hr⟩
  have hx : x ∈ u := mem_of_mem_nhds hu
  let A := fun r => fderiv ℝ (fun y => F (y, r)) x
  let B := fun r => fderiv ℝ (fun y => G (y, r)) x
  have hdA {r : ℝ} (hr : r ∈ J) : HasFDerivAt (fun y => F (y, r)) (A r) x :=
    (((hF _ (hrect hx hr)).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hB {r : ℝ} (hr : r ∈ J) : ContinuousAt B r :=
    (spatialFDeriv_contDiffAt (k := 0) (hG _ (hrect hx hr))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hinc : A =ᶠ[𝓝 t] fun r => A t + ∫ q in t..r, B q := by
    filter_upwards [Metric.ball_mem_nhds t hε] with r hr
    have hseg : uIcc t r ⊆ J := (convex_ball t ε).ordConnected.uIcc_subset ht hr
    have hEq : (fun y => ∫ q in t..r, G (y, q)) =ᶠ[𝓝 x] fun y => F (y, r) - F (y, t) := by
      filter_upwards [hu] with y hy
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · exact fun q hq => htime _ (hrect hy (hseg hq))
      · apply ContinuousOn.intervalIntegrable
        exact fun q hq => ((hG _ (hrect hy (hseg hq))).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hI := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun y q => G (y, q)) hu (a := t) (b := r)
      (fun p hp => (hG p (hrect hp.1 (hseg hp.2))).contDiffWithinAt)
    have he := ((hdA hr).sub (hdA ht)).unique (hI.congr_of_eventuallyEq hEq.symm)
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  apply HasDerivAt.congr_of_eventuallyEq _ hinc
  apply HasDerivAt.const_add (A t)
  apply intervalIntegral.integral_hasDerivAt_right (by simp)
  · exact ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball (fun _ hr => hB hr) _ ht
  · exact hB ht

open scoped Matrix.Norms.Elementwise in
private lemma det_hasDerivAt_zero {n : ℕ} {A : ℝ → E n →L[ℝ] E n} {B : E n →L[ℝ] E n}
    {t : ℝ} (hA : HasDerivAt A (B.comp (A t)) t)
    (hB : LinearMap.trace ℝ (E n) B.toLinearMap = 0) :
    HasDerivAt (fun r => (A r).det) 0 t := by
  let b := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis
  let M := fun r => LinearMap.toMatrix b b (A r).toLinearMap
  let N := LinearMap.toMatrix b b B.toLinearMap
  have hM : HasDerivAt M (N * M t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    have hd := ((b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℝ (E n) (b j))).hasFDerivAt.comp_hasDerivAt t hA
    simpa only [M, N, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply, Function.comp_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Module.Basis.coord_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe, LinearMap.comp_apply]
      using hd
  have hN : N.trace = 0 := (LinearMap.trace_eq_matrix_trace ℝ b _).symm.trans hB
  simpa only [M, LinearMap.det_toMatrix, hN, zero_mul, ContinuousLinearMap.det] using
    hM.det_of_mul

-- Given a prescribed time increment, invert the spatial block to obtain any
-- desired change in position. The submersion theorem now gives a target neighborhood.
private lemma flowTarget_mem_nhds {n : ℕ} {Φ : ℝ → OpenPartialHomeomorph (E n) (E n)}
    {I : Set ℝ} {x : E n} {t : ℝ} (hD : flowDomain Φ I ∈ 𝓝 (x, t))
    (hΦ : ContDiffAt ℝ 1 (fun z : E n × ℝ => Φ z.2 z.1) (x, t))
    (hdet : (fderiv ℝ (Φ t) x).det = 1) :
    {z : E n × ℝ | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).target} ∈ 𝓝 (Φ t x, t) := by
  let L := fderiv ℝ (fun z : E n × ℝ => Φ z.2 z.1) (x, t)
  have hL := (hΦ.differentiableAt one_ne_zero).hasFDerivAt
  have hsp (v : E n) : fderiv ℝ (Φ t) x v = L (v, 0) :=
    congrArg (fun f => f v) (hL.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) t x))).fderiv
  have hu : IsUnit (LinearMap.det (fderiv ℝ (Φ t) x).toLinearMap) := by
    change IsUnit (fderiv ℝ (Φ t) x).det
    simp [hdet]
  have hsurj : (L.prod (ContinuousLinearMap.snd ℝ (E n) ℝ)).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨w, r⟩
    obtain ⟨v, hv⟩ := (LinearMap.equivOfIsUnitDet hu).surjective (w - L (0, r))
    rw [LinearMap.equivOfIsUnitDet_apply] at hv
    refine ⟨(v, r), Prod.ext ?_ rfl⟩
    change L (v, r) = w
    rw [show (v, r) = (v, 0) + (0, r) by simp, map_add, ← hsp]
    exact sub_add_cancel w _ ▸ congrArg (· + L (0, r)) hv
  have hm := ((hΦ.hasStrictFDerivAt hL one_ne_zero).prodMk hasStrictFDerivAt_snd)
    |>.map_nhds_eq_of_surj hsurj
  rw [← hm, Filter.mem_map]
  exact Filter.mem_of_superset hD fun p hp => ⟨hp.1, (Φ p.2).map_source hp.2⟩

-- Differentiate the transported density along one trajectory, then express its
-- spatial differential on the Hamiltonian vector using the fixed bracket convention.
private lemma transport_equation_at {n : ℕ} {H ρ : E n × ℝ → ℝ} {γ : ℝ → E n} {t c : ℝ}
    (hρ : DifferentiableAt ℝ ρ (γ t, t)) (hγ : HasDerivAt γ (hamiltonianVectorField H t (γ t)) t)
    (hc : (fun r => ρ (γ r, r)) =ᶠ[𝓝 t] fun _ => c) :
    deriv (fun r => ρ (γ t, r)) t =
      poissonBracket (fun x => ρ (x, t)) (fun x => H (x, t)) (γ t) := by
  let D := fderiv ℝ ρ (γ t, t)
  let v := hamiltonianVectorField H t (γ t)
  let L := fderiv ℝ (fun x => ρ (x, t)) (γ t)
  have htraj : D (v, 1) = 0 :=
    (hρ.hasFDerivAt.comp_hasDerivAt (f := fun r => (γ r, r)) t
      (hγ.prodMk (hasDerivAt_id t))).unique
      ((hasDerivAt_const t c).congr_of_eventuallyEq hc)
  have ht : deriv (fun r => ρ (γ t, r)) t = D (0, 1) :=
    (hρ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (γ t)).prodMk (hasDerivAt_id t))).deriv
  have hx : L v = D (v, 0) := by
    have h := hρ.hasFDerivAt.comp (γ t) ((hasFDerivAt_id (𝕜 := ℝ) (γ t)).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) t (γ t)))
    exact congrArg (fun f => f v) h.fderiv
  have hsum : D (v, 0) + D (0, 1) = 0 := by rw [← map_add]; simpa using htraj
  have hneg : D (0, 1) = -(L v) := by linarith only [hx, hsum]
  rw [ht, hneg]
  simp only [v, hamiltonianVectorField, map_sum, map_sub, map_smul, smul_eq_mul,
    ← Finset.sum_neg_distrib, poissonBracket, coordinateDerivative, L]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Liouville's theorem for Hamiltonian flows.** Let `U ⊆ ℝ²ⁿ` be open, `I` a nonempty
open interval, and `H : U × I → ℝ` jointly `C²`. Hamilton's vector field has divergence
`∑ᵢ (∂qᵢ ∂pᵢ H - ∂pᵢ ∂qᵢ H) = 0`. Divergence is the trace of its spatial derivative.

For any initial time `s ∈ I`, write `Φ t = Φₜ,ₛ`. A local flow is represented by open partial
homeomorphisms with source and target in `U`, identity at `s`, an open space-time domain,
`C¹` dependence on initial position and time, and trajectories satisfying Hamilton's equations.
Each trajectory's time domain is an interval containing `s`. These are the usual local-flow
conditions for a `C¹` vector field; they impose neither autonomy nor completeness. The interval
condition connects each defined endpoint to the identity at the initial time.

Every such map has `det D(Φ t) = 1` on its source and preserves Lebesgue measure of every Borel
subset `D` of that source. If `ρₛ` is nonnegative and integrable on `U`, and `ρₜ = ρₛ ∘ (Φ t)⁻¹`
on the target, its integral over `Φ t '' D` equals that of `ρₛ` over `D`. If a density `ρ(x,t)`
is jointly `C¹` on the space-time image `{z | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).target}` and satisfies
this transport relation for every time, it obeys `∂ₜρ + ∑ᵢ (∂qᵢρ ∂pᵢH - ∂pᵢρ ∂qᵢH) = 0` there.
The reused Poisson bracket has the opposite sign to Tong's convention, so this equation is
written `∂ₜρ = poissonBracket ρ H`. Functions are extended arbitrarily outside their stated open
domains; all derivative and transport assertions are restricted to those domains.

Sources: D. Tong, *Classical Dynamics*, University of Cambridge lecture notes, §4.2,
Eqs. (4.42)–(4.50), §4.2.1, Eqs. (4.53)–(4.54), and §4.3, Eq. (4.60)
(https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf);
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989,
Chapter 3, §16 (https://doi.org/10.1007/978-1-4757-2063-1);
L. Susskind and G. Hrabovsky, *The Theoretical Minimum*, Basic Books, 2013, Lectures 9–10. -/
public theorem liouville_hamiltonian_flow
    {n : ℕ} (U : Set (E n)) (I : Set ℝ) (_hU : IsOpen U)
    (_hI : IsOpen I ∧ I.OrdConnected ∧ I.Nonempty)
    (H : E n × ℝ → ℝ) (_hH : ContDiffOn ℝ 2 H (U ×ˢ I)) :
    (∀ t ∈ I, ∀ x ∈ U,
      LinearMap.trace ℝ (E n) (fderiv ℝ (hamiltonianVectorField H t) x).toLinearMap =
        ∑ i : Fin n,
          (coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxP i))
              (idxQ i) x -
            coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxQ i))
              (idxP i) x) ∧
      (∑ i : Fin n,
        (coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxP i))
            (idxQ i) x -
          coordinateDerivative (coordinateDerivative (fun y => H (y, t)) (idxQ i))
            (idxP i) x)) = 0) ∧
    ∀ (s : ℝ) (_hs : s ∈ I) (Φ : ℝ → OpenPartialHomeomorph (E n) (E n))
      (_hDomain : IsOpen (flowDomain Φ I))
      (_hWithin : ∀ t ∈ I, (Φ t).source ⊆ (Φ s).source ∧ (Φ t).target ⊆ U)
      (_hInitial : (Φ s).source ⊆ U ∧ ∀ x ∈ (Φ s).source, Φ s x = x)
      (_hIntervals : ∀ x ∈ (Φ s).source, ({t | t ∈ I ∧ x ∈ (Φ t).source} : Set ℝ).OrdConnected)
      (_hSmooth : ContDiffOn ℝ 1 (fun z : E n × ℝ => Φ z.2 z.1) (flowDomain Φ I))
      (_hODE : ∀ x ∈ (Φ s).source, IsIntegralCurveOn (fun t => Φ t x) (hamiltonianVectorField H)
        {t | t ∈ I ∧ x ∈ (Φ t).source}),
      (∀ t ∈ I, ∀ x ∈ (Φ t).source, (fderiv ℝ (Φ t) x).det = 1) ∧
      (∀ t ∈ I, ∀ D : Set (E n), MeasurableSet D → D ⊆ (Φ t).source →
        volume (Φ t '' D) = volume D) ∧
      ∀ (ρs : E n → ℝ) (_hNonneg : ∀ x ∈ U, 0 ≤ ρs x)
        (_hIntegrable : IntegrableOn ρs U volume),
        (∀ t ∈ I, ∀ (D : Set (E n)) (_hD : MeasurableSet D) (_hDsub : D ⊆ (Φ t).source)
          (ρt : E n → ℝ) (_hTransport : ∀ y ∈ (Φ t).target, ρt y = ρs ((Φ t).symm y)),
          (∫ y in Φ t '' D, ρt y ∂volume) = ∫ x in D, ρs x ∂volume) ∧
        ∀ (ρ : E n × ℝ → ℝ)
          (_hρ : ContDiffOn ℝ 1 ρ {z | z.2 ∈ I ∧ z.1 ∈ (Φ z.2).target})
          (_hTransport : ∀ t ∈ I, ∀ y ∈ (Φ t).target, ρ (y, t) = ρs ((Φ t).symm y)),
          ∀ t ∈ I, ∀ y ∈ (Φ t).target,
            deriv (fun τ => ρ (y, τ)) t =
              poissonBracket (fun x => ρ (x, t)) (fun x => H (x, t)) y := by
  have hH (p : E n × ℝ) (hp : p ∈ U ×ˢ I) : ContDiffAt ℝ 2 H p :=
    _hH.contDiffAt ((_hU.prod _hI.1).mem_nhds hp)
  have hdiv (t) (ht : t ∈ I) (x) (hx : x ∈ U) := field_trace H t x
    ((hH (x, t) ⟨hx, ht⟩).comp x (contDiffAt_id.prodMk contDiffAt_const))
  refine ⟨hdiv, ?_⟩
  intro s hs Φ hDomain hWithin hInitial hIntervals hSmooth hODE
  let F := fun z : E n × ℝ => Φ z.2 z.1
  let V := fun z : E n × ℝ => hamiltonianVectorField H z.2 z.1
  let G := fun z : E n × ℝ => V (F z, z.2)
  let T := fun x : E n => {t : ℝ | t ∈ I ∧ x ∈ (Φ t).source}
  have hT (x) : IsOpen (T x) := hDomain.preimage (continuous_const.prodMk continuous_id)
  have hF (p) (hp : p ∈ flowDomain Φ I) : ContDiffAt ℝ 1 F p :=
    hSmooth.contDiffAt (hDomain.mem_nhds hp)
  have hV (p) (hp : p ∈ flowDomain Φ I) : ContDiffAt ℝ 1 V (F p, p.2) :=
    field_contDiffAt (hH _ ⟨(hWithin _ hp.1).2 ((Φ _).map_source hp.2), hp.1⟩)
  have hG (p) (hp : p ∈ flowDomain Φ I) : ContDiffAt ℝ 1 G p :=
    (hV p hp).comp (f := fun q : E n × ℝ => (F q, q.2)) p ((hF p hp).prodMk contDiffAt_snd)
  have htime (p) (hp : p ∈ flowDomain Φ I) : HasDerivAt (fun r => Φ r p.1) (G p) p.2 :=
    (hODE _ ((hWithin _ hp.1).1 hp.2) _ hp).hasDerivAt ((hT p.1).mem_nhds hp)
  have hslice (t) (ht : t ∈ I) (x) (hx : x ∈ (Φ t).source) : DifferentiableAt ℝ (Φ t) x :=
    ((hF (x, t) ⟨ht, hx⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      one_ne_zero
  have hdet (t) (ht : t ∈ I) (x) (hx : x ∈ (Φ t).source) : (fderiv ℝ (Φ t) x).det = 1 := by
    let A := fun r => fderiv ℝ (Φ r) x
    have hA (r) (hr : r ∈ T x) : HasDerivAt (fun q => (A q).det) 0 r := by
      let B := fderiv ℝ (hamiltonianVectorField H r) (Φ r x)
      have hB : HasFDerivAt (hamiltonianVectorField H r) B (Φ r x) :=
        (((hV (x, r) hr).comp (f := fun y : E n => (y, r)) (Φ r x)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero).hasFDerivAt
      have he : fderiv ℝ (fun y => G (y, r)) x = B.comp (A r) :=
        (hB.comp x (hslice r hr.1 x hr.2).hasFDerivAt).fderiv
      have hvar := spatialFDeriv_hasDerivAt hDomain hF hG htime (x := x) (t := r) hr
      rw [he] at hvar
      have htr := hdiv r hr.1 (Φ r x) ((hWithin r hr.1).2 ((Φ r).map_source hr.2))
      exact det_hasDerivAt_zero hvar (htr.1.trans htr.2)
    have hxs := (hWithin t ht).1 hx
    have hconst := (hT x).is_const_of_deriv_eq_zero (hIntervals x hxs).isPreconnected
      (fun r hr => (hA r hr).differentiableAt.differentiableWithinAt) (fun _ hr => (hA _ hr).deriv)
      (show t ∈ T x from ⟨ht, hx⟩) (show s ∈ T x from ⟨hs, hxs⟩)
    have hid : (Φ s : E n → E n) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((Φ s).open_source.mem_nhds hxs) (hInitial.2 · ·)
    simpa [A, hid.fderiv_eq, ContinuousLinearMap.det] using hconst
  refine ⟨hdet, ?_, ?_⟩
  · intro t ht D hD hsub
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hD
      (fun x hx => (hslice t ht x (hsub hx)).hasFDerivAt.hasFDerivWithinAt) ((Φ t).injOn.mono hsub)]
    calc
      _ = ∫⁻ _ in D, (1 : ENNReal) ∂volume := setLIntegral_congr_fun hD fun x hx => by
        simp [hdet t ht x (hsub hx)]
      _ = _ := by simp
  · intro ρs _ _
    constructor
    · intro t ht D hD hsub ρt hTransport
      rw [integral_image_eq_integral_abs_det_fderiv_smul volume hD
        (fun x hx => (hslice t ht x (hsub hx)).hasFDerivAt.hasFDerivWithinAt)
        ((Φ t).injOn.mono hsub) ρt]
      apply setIntegral_congr_fun hD
      intro x hx
      simp [hdet t ht x (hsub hx), hTransport _ ((Φ t).map_source (hsub hx)),
        (Φ t).left_inv (hsub hx)]
    · intro ρ hρ hTransport t ht y hy
      obtain ⟨x, hx, rfl⟩ := (Φ t).surjOn hy
      have hp : (x, t) ∈ flowDomain Φ I := ⟨ht, hx⟩
      have hρ' := (hρ.contDiffAt (flowTarget_mem_nhds (hDomain.mem_nhds hp) (hF _ hp)
        (hdet t ht x hx))).differentiableAt one_ne_zero
      apply transport_equation_at (γ := fun r => Φ r x) (c := ρs x) hρ' (htime (x, t) ⟨ht, hx⟩)
      filter_upwards [(hT x).mem_nhds (show t ∈ T x from ⟨ht, hx⟩)] with r hr
      rw [hTransport r hr.1 _ ((Φ r).map_source hr.2), (Φ r).left_inv hr.2]

end WantedExt.Physics
