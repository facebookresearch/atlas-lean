/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.OrdConnected


public section

/-! # Maxwell's equations in a homogeneous linear medium

This module defines source-free Maxwell equations for homogeneous isotropic linear
media and proves their constitutive equivalence and propagation of divergence
constraints on open spatial domains and open order-connected time intervals.

## Main results

- `WantedExt.Physics.MaxwellHomogeneousLinearMedium.solvesMaxwell` defines the equations.
- `WantedExt.Physics.MaxwellHomogeneousLinearMedium.maxwellHomogeneousLinearMedium`
  proves constitutive equivalence for continuously differentiable fields and, for twice
  continuously differentiable fields satisfying the two curl equations on `Ω × J`,
  divergence evolution and propagation of the divergence constraints from one time to all
  of `J`, with positive permittivity and permeability and nonnegative conductivity.

## References

D. H. Staelin, *Electromagnetics and Applications*, MIT OCW 6.013, Spring 2009,
ch. 2, §2.5.1, equations (2.5.1)–(2.5.7) (field equations and constitutive relations):
https://ocw.mit.edu/courses/6-013-electromagnetics-and-applications-spring-2009/MIT6_013S09_chap02.pdf
J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999, ch. 6 (background).
D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012, ch. 1 (background).
-/

open Set Filter

open scoped Topology

namespace WantedExt.Physics.MaxwellHomogeneousLinearMedium


private lemma local_extension (n : ℕ) (U : Set (Space 3 × ℝ))
    (hU : IsOpen U) (F : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiffOn ℝ n F U) (p : Space 3 × ℝ) (hp : p ∈ U) :
    ∃ G : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ n G ∧ G =ᶠ[𝓝 p] F := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun q => b q • F q, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ Metric.closedBall p (r / 2)
    · have hqU : q ∈ U := hball (lt_of_le_of_lt hq (half_lt_self hr))
      exact b.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hqU))
    · have hb : ∀ᶠ z in 𝓝 q, b z = 0 := by
        have hne := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hq
        filter_upwards [hne] with z hz
        apply b.zero_of_le_dist
        exact le_of_lt (lt_of_not_ge hz)
      apply (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq
      filter_upwards [hb] with z hz
      simp [hz]
  · filter_upwards [b.eventuallyEq_one] with q hq
    simp [hq]

private lemma div_congr (f g : Space 3 → EuclideanSpace ℝ (Fin 3))
    (x : Space 3) (h : f =ᶠ[𝓝 x] g) : Space.div f x = Space.div g x := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y => f y i) =ᶠ[𝓝 x] (fun y => g y i) :=
    h.mono fun y hy => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hy
  exact congrArg (fun A : Space 3 →L[ℝ] ℝ => A (Space.basis i)) hi.fderiv_eq

private lemma curl_congr (f g : Space 3 → EuclideanSpace ℝ (Fin 3))
    (x : Space 3) (h : f =ᶠ[𝓝 x] g) : Space.curl f x = Space.curl g x := by
  have hi (j : Fin 3) : fderiv ℝ (fun y => f y j) x =
      fderiv ℝ (fun y => g y j) x := by
    have hj : (fun y => f y j) =ᶠ[𝓝 x] (fun y => g y j) :=
      h.mono fun y hy => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) hy
    exact hj.fderiv_eq
  ext i
  change fderiv ℝ (fun y => f y (i + 2)) x (Space.basis (i + 1)) -
      fderiv ℝ (fun y => f y (i + 1)) x (Space.basis (i + 2)) = _
  rw [hi (i + 2), hi (i + 1)]
  rfl

private lemma div_local (F G : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Space 3 × ℝ) (h : F =ᶠ[𝓝 p] G) :
    (fun q => Space.div (fun y => F (y, q.2)) q.1) =ᶠ[𝓝 p]
      (fun q => Space.div (fun y => G (y, q.2)) q.1) := by
  filter_upwards [h.eventually_nhds] with q hq
  change F =ᶠ[𝓝 q] G at hq
  exact div_congr _ _ _ (hq.comp_tendsto (continuousAt_id.prodMk continuousAt_const))

private lemma curl_local (F G : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Space 3 × ℝ) (h : F =ᶠ[𝓝 p] G) :
    (fun q => Space.curl (fun y => F (y, q.2)) q.1) =ᶠ[𝓝 p]
      (fun q => Space.curl (fun y => G (y, q.2)) q.1) := by
  filter_upwards [h.eventually_nhds] with q hq
  change F =ᶠ[𝓝 q] G at hq
  exact curl_congr _ _ _ (hq.comp_tendsto (continuousAt_id.prodMk continuousAt_const))

private lemma time_local (F G : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : Space 3 × ℝ) (h : F =ᶠ[𝓝 p] G) :
    (fun q => deriv (fun τ => F (q.1, τ)) q.2) =ᶠ[𝓝 p]
      (fun q => deriv (fun τ => G (q.1, τ)) q.2) := by
  filter_upwards [h.eventually_nhds] with q hq
  change F =ᶠ[𝓝 q] G at hq
  have ht : (fun τ => F (q.1, τ)) =ᶠ[𝓝 q.2] (fun τ => G (q.1, τ)) :=
    hq.comp_tendsto
      ((continuousAt_const : ContinuousAt (fun _ : ℝ => q.1) q.2).prodMk continuousAt_id)
  exact ht.deriv_eq

private lemma div_smul_on (Ω : Set (Space 3)) (J : Set ℝ)
    (hΩ : IsOpen Ω) (hJ : IsOpen J)
    (F : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiffOn ℝ 1 F (Ω ×ˢ J))
    (x : Space 3) (hx : x ∈ Ω) (t : ℝ) (ht : t ∈ J) (c : ℝ) :
    Space.div (fun y => c • F (y, t)) x = c * Space.div (fun y => F (y, t)) x := by
  obtain ⟨G, hG, hGF⟩ := local_extension 1 (Ω ×ˢ J) (hΩ.prod hJ) F hF (x, t) ⟨hx, ht⟩
  have hs : (fun y => G (y, t)) =ᶠ[𝓝 x] (fun y => F (y, t)) :=
    hGF.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  calc
    Space.div (fun y => c • F (y, t)) x = Space.div (fun y => c • G (y, t)) x :=
      div_congr _ _ _ (hs.symm.mono fun y hy => congrArg (c • ·) hy)
    _ = c * Space.div (fun y => G (y, t)) x := by
      exact congrFun (Space.div_smul (fun y => G (y, t)) c
        ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero)) x
    _ = c * Space.div (fun y => F (y, t)) x := congrArg (c * ·) (div_congr _ _ _ hs)

private lemma time_differentiable (Ω : Set (Space 3)) (J : Set ℝ)
    (hΩ : IsOpen Ω) (hJ : IsOpen J)
    (F : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiffOn ℝ 1 F (Ω ×ˢ J))
    (x : Space 3) (hx : x ∈ Ω) (t : ℝ) (ht : t ∈ J) :
    DifferentiableAt ℝ (fun τ => F (x, τ)) t :=
  ((hF.contDiffAt ((hΩ.prod hJ).mem_nhds ⟨hx, ht⟩)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero

private lemma scalar_space_fderiv (f : Space 3 × ℝ → ℝ) (x : Space 3) (t : ℝ)
    (hf : DifferentiableAt ℝ f (x, t)) (u : Space 3) :
    fderiv ℝ (fun y => f (y, t)) x u = fderiv ℝ f (x, t) (u, 0) := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using
    congrArg (fun A : Space 3 →L[ℝ] ℝ => A u)
      (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).fderiv

private lemma scalar_time_deriv (f : Space 3 × ℝ → ℝ) (x : Space 3) (t : ℝ)
    (hf : DifferentiableAt ℝ f (x, t)) :
    deriv (fun τ => f (x, τ)) t = fderiv ℝ f (x, t) (0, 1) := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using
    (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt.deriv

private lemma scalar_mixed (f : Space 3 × ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Space 3) (t : ℝ) (u : Space 3) :
    HasDerivAt (fun τ => fderiv ℝ (fun y => f (y, τ)) x u)
      (fderiv ℝ (fun y => deriv (fun τ => f (y, τ)) t) x u) t := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd (v : Space 3 × ℝ) :
      HasFDerivAt (fun p => fderiv ℝ f p v)
        ((fderiv ℝ (fderiv ℝ f) (x, t)).flip v) (x, t) := by
    simpa using (hdf.differentiable one_ne_zero (x, t)).hasFDerivAt.clm_apply
      (hasFDerivAt_const v (x, t))
  have htime : HasDerivAt (fun τ => fderiv ℝ f (x, τ) (u, 0))
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (u, 0)) t := by
    simpa [Function.comp_def] using
      ((hd (u, 0)).comp t (hasFDerivAt_prodMk_right x t)).hasDerivAt
  have hspace : fderiv ℝ (fun y => fderiv ℝ f (y, t) (0, 1)) x u =
      fderiv ℝ (fderiv ℝ f) (x, t) (u, 0) (0, 1) := by
    simpa [Function.comp_def] using congrArg (fun A : Space 3 →L[ℝ] ℝ => A u)
      ((hd (0, 1)).comp x (hasFDerivAt_prodMk_left x t)).fderiv
  have hfun : (fun y => deriv (fun τ => f (y, τ)) t) =
      (fun y => fderiv ℝ f (y, t) (0, 1)) := by
    funext y
    exact scalar_time_deriv f y t (hf.differentiable two_ne_zero (y, t))
  rw [hfun, hspace, ← (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (u, 0)]
  convert htime using 1
  funext τ
  exact scalar_space_fderiv f x τ (hf.differentiable two_ne_zero (x, τ)) u

private lemma global_time_contDiff (F : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : Space 3 × ℝ => deriv (fun τ => F (p.1, τ)) p.2) := by
  have hfun : (fun p : Space 3 × ℝ => deriv (fun τ => F (p.1, τ)) p.2) =
      (fun p => fderiv ℝ F p (0, 1)) := by
    funext p
    simpa [Function.comp_def] using
      ((hF.differentiable two_ne_zero p).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt.deriv
  rw [hfun]
  exact (hF.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma global_div_time (F : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiff ℝ 2 F) (x : Space 3) (t : ℝ) :
    HasDerivAt (fun τ => Space.div (fun y => F (y, τ)) x)
      (Space.div (fun y => deriv (fun τ => F (y, τ)) t) x) t := by
  have hcoord (i : Fin 3) (y : Space 3) :
      deriv (fun τ => F (y, τ) i) t = deriv (fun τ => F (y, τ)) t i := by
    have hft : DifferentiableAt ℝ (fun τ => F (y, τ)) t :=
      ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero t)
    simpa [Function.comp_def] using
      ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hft.hasDerivAt).deriv
  have hi (i : Fin 3) :
      HasDerivAt (fun τ => fderiv ℝ (fun y => F (y, τ) i) x (Space.basis i))
        (fderiv ℝ (fun y => deriv (fun τ => F (y, τ)) t i) x (Space.basis i)) t := by
    simpa only [hcoord] using scalar_mixed (fun p => F p i)
      (contDiff_euclidean.mp hF i) x t (Space.basis i)
  exact HasDerivAt.fun_sum (fun i _ => hi i)

private lemma div_time_on (Ω : Set (Space 3)) (J : Set ℝ)
    (hΩ : IsOpen Ω) (hJ : IsOpen J)
    (F : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hF : ContDiffOn ℝ 2 F (Ω ×ˢ J))
    (x : Space 3) (hx : x ∈ Ω) (t : ℝ) (ht : t ∈ J) :
    HasDerivAt (fun τ => Space.div (fun y => F (y, τ)) x)
      (Space.div (fun y => deriv (fun τ => F (y, τ)) t) x) t := by
  obtain ⟨G, hG, hGF⟩ := local_extension 2 (Ω ×ˢ J) (hΩ.prod hJ) F hF (x, t) ⟨hx, ht⟩
  have hdiv : (fun τ => Space.div (fun y => F (y, τ)) x) =ᶠ[𝓝 t]
      (fun τ => Space.div (fun y => G (y, τ)) x) :=
    (div_local G F (x, t) hGF).symm.comp_tendsto
      (continuousAt_const.prodMk continuousAt_id)
  have htime : (fun y => deriv (fun τ => G (y, τ)) t) =ᶠ[𝓝 x]
      (fun y => deriv (fun τ => F (y, τ)) t) :=
    (time_local G F (x, t) hGF).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  exact ((global_div_time G hG x t).congr_deriv (div_congr _ _ _ htime)).congr_of_eventuallyEq hdiv

private lemma linear_ode_zero (J : Set ℝ) (hJ : IsOpen J)
    (hJI : J.OrdConnected) (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ t ∈ J, HasDerivAt f (a * f t) t)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J) (hzero : f t₀ = 0) :
    ∀ t ∈ J, f t = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp (-a * t) * f t
  have hg (t : ℝ) (ht : t ∈ J) : HasDerivAt g 0 t := by
    have hd : HasDerivAt (fun s => Real.exp (-a * s) * f s)
        (Real.exp (-a * t) * (-a) * f t + Real.exp (-a * t) * (a * f t)) t := by
      simpa only [Pi.mul_def, id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul (-a)).exp.mul (hf t ht))
    exact hd.congr_deriv (by ring)
  intro t ht
  have hconst : g t = g t₀ := hJ.is_const_of_deriv_eq_zero hJI.isPreconnected
    (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hg s hs).deriv) ht ht₀
  have hz : Real.exp (-a * t) * f t = 0 := by simpa [g, hzero] using hconst
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)

private lemma divergence_evolution (Ω : Set (Space 3)) (J : Set ℝ) (ε μ σ : ℝ)
    (hμ : 0 < μ) (hΩ : IsOpen Ω) (hJ : IsOpen J)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hE : ContDiffOn ℝ 2 E (Ω ×ˢ J)) (hH : ContDiffOn ℝ 2 H (Ω ×ˢ J))
    (hcE : ∀ x ∈ Ω, ∀ t ∈ J, Space.curl (fun y => E (y, t)) x =
      (-μ) • deriv (fun τ => H (x, τ)) t)
    (hcH : ∀ x ∈ Ω, ∀ t ∈ J, Space.curl (fun y => H (y, t)) x =
      σ • E (x, t) + ε • deriv (fun τ => E (x, τ)) t)
    (x : Space 3) (hx : x ∈ Ω) (t : ℝ) (ht : t ∈ J) :
    deriv (fun τ => Space.div (fun y => H (y, τ)) x) t = 0 ∧
      ε * deriv (fun τ => Space.div (fun y => E (y, τ)) x) t =
        -σ * Space.div (fun y => E (y, t)) x := by
  obtain ⟨G, hG, hGE⟩ := local_extension 2 (Ω ×ˢ J) (hΩ.prod hJ) E hE (x, t) ⟨hx, ht⟩
  obtain ⟨K, hK, hKH⟩ := local_extension 2 (Ω ×ˢ J) (hΩ.prod hJ) H hH (x, t) ⟨hx, ht⟩
  let g : Space 3 → EuclideanSpace ℝ (Fin 3) := fun y => G (y, t)
  let k : Space 3 → EuclideanSpace ℝ (Fin 3) := fun y => K (y, t)
  let dg : Space 3 → EuclideanSpace ℝ (Fin 3) := fun y => deriv (fun τ => G (y, τ)) t
  let dk : Space 3 → EuclideanSpace ℝ (Fin 3) := fun y => deriv (fun τ => K (y, τ)) t
  have hg : ContDiff ℝ 2 g := hG.comp (contDiff_id.prodMk contDiff_const)
  have hk : ContDiff ℝ 2 k := hK.comp (contDiff_id.prodMk contDiff_const)
  have hdg : Differentiable ℝ dg :=
    ((global_time_contDiff G hG).comp
      (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
  have hdk : Differentiable ℝ dk :=
    ((global_time_contDiff K hK).comp
      (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
  have hcg : Space.curl g =ᶠ[𝓝 x] (fun y => Space.curl (fun z => E (z, t)) y) :=
    (curl_local G E (x, t) hGE).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have hck : Space.curl k =ᶠ[𝓝 x] (fun y => Space.curl (fun z => H (z, t)) y) :=
    (curl_local K H (x, t) hKH).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have hdtg : dg =ᶠ[𝓝 x] (fun y => deriv (fun τ => E (y, τ)) t) :=
    (time_local G E (x, t) hGE).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have hdtk : dk =ᶠ[𝓝 x] (fun y => deriv (fun τ => H (y, τ)) t) :=
    (time_local K H (x, t) hKH).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have hgv : g =ᶠ[𝓝 x] (fun y => E (y, t)) :=
    hGE.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have hc1 : Space.curl g =ᶠ[𝓝 x] (-μ) • dk := by
    filter_upwards [hΩ.mem_nhds hx, hcg, hdtk] with y hy hcy hdy
    change Space.curl g y = (-μ) • dk y
    rw [hcy, hcE y hy t ht, ← hdy]
  have hc2 : Space.curl k =ᶠ[𝓝 x] σ • g + ε • dg := by
    filter_upwards [hΩ.mem_nhds hx, hck, hgv, hdtg] with y hy hcy hgy hdy
    change Space.curl k y = σ • g y + ε • dg y
    rw [hcy, hcH y hy t ht, ← hgy, ← hdy]
  have hm : (-μ) * Space.div dk x = 0 := by
    calc
      (-μ) * Space.div dk x = Space.div ((-μ) • dk) x := by
        simpa using (congrFun (Space.div_smul dk (-μ) hdk) x).symm
      _ = Space.div (Space.curl g) x := div_congr _ _ _ hc1.symm
      _ = 0 := by simpa using congrFun (Space.div_of_curl_eq_zero g hg) x
  have he : σ * Space.div g x + ε * Space.div dg x = 0 := by
    calc
      σ * Space.div g x + ε * Space.div dg x = Space.div (σ • g + ε • dg) x := by
        rw [Space.div_add _ _ ((hg.differentiable two_ne_zero).const_smul σ) (hdg.const_smul ε),
          Space.div_smul g σ (hg.differentiable two_ne_zero), Space.div_smul dg ε hdg]
        rfl
      _ = Space.div (Space.curl k) x := div_congr _ _ _ hc2.symm
      _ = 0 := by simpa using congrFun (Space.div_of_curl_eq_zero k hk) x
  have hEH : (fun τ => Space.div (fun y => E (y, τ)) x) =ᶠ[𝓝 t]
      (fun τ => Space.div (fun y => G (y, τ)) x) :=
    (div_local G E (x, t) hGE).symm.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  have hHH : (fun τ => Space.div (fun y => H (y, τ)) x) =ᶠ[𝓝 t]
      (fun τ => Space.div (fun y => K (y, τ)) x) :=
    (div_local K H (x, t) hKH).symm.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  have hEd : deriv (fun τ => Space.div (fun y => E (y, τ)) x) t = Space.div dg x :=
    ((global_div_time G hG x t).congr_of_eventuallyEq hEH).deriv
  have hHd : deriv (fun τ => Space.div (fun y => H (y, τ)) x) t = Space.div dk x :=
    ((global_div_time K hK x t).congr_of_eventuallyEq hHH).deriv
  refine ⟨hHd.trans ((mul_eq_zero.mp hm).resolve_left (neg_ne_zero.mpr hμ.ne')), ?_⟩
  rw [hEd, ← div_congr _ _ _ hgv]
  linarith

/-- A pair of continuously differentiable fields `E, H : Ω × J → ℝ³` solves the
source-free Maxwell equations in a homogeneous isotropic linear medium of
permittivity `ε > 0`, permeability `μ > 0` and conductivity `σ ≥ 0` when
`∇ ⬝ E = 0`, `∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH` and `∇ ⨯ H = σ E + ε ∂ₜE` on
`Ω × J`, with `D = ε E`, `B = μ H` and conduction current `σ E` as constitutive
assumptions (no free charge or impressed current). Here `Ω` is open and `J` is an
open interval (`IsOpen J` and `J.OrdConnected`). -/
public def solvesMaxwell
    (Ω : Set (Space 3)) (J : Set ℝ) (ε μ σ : ℝ)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < ε ∧ 0 < μ ∧ 0 ≤ σ ∧ IsOpen Ω ∧ IsOpen J ∧ J.OrdConnected ∧
  ContDiffOn ℝ 1 E (Ω ×ˢ J) ∧ ContDiffOn ℝ 1 H (Ω ×ˢ J) ∧
  ∀ x ∈ Ω, ∀ t ∈ J,
    Space.div (fun y => E (y, t)) x = 0 ∧
    Space.div (fun y => H (y, t)) x = 0 ∧
    Space.curl (fun y => E (y, t)) x = (-μ) • deriv (fun τ : ℝ => H (x, τ)) t ∧
    Space.curl (fun y => H (y, t)) x =
      σ • E (x, t) + ε • deriv (fun τ : ℝ => E (x, τ)) t

/-- **Maxwell's equations and propagation of divergence constraints in a homogeneous medium**

Let `Ω ⊆ ℝ³` be open, `J ⊆ ℝ` an open interval, and `ε > 0`, `μ > 0`, `σ ≥ 0`
the permittivity, permeability and conductivity. For continuously differentiable
`E, H : Ω × J → ℝ³`, `solvesMaxwell` (the four equations `∇ ⬝ E = 0`,
`∇ ⬝ H = 0`, `∇ ⨯ E = -μ ∂ₜH`, `∇ ⨯ H = σ E + ε ∂ₜE`) holds if and only if the
macroscopic Maxwell equations with zero free charge and no impressed current hold
for the constitutive fields `D = ε E`, `B = μ H` and conduction current
`J = σ E`: `∇ ⬝ D = 0`, `∇ ⬝ B = 0`, `∇ ⨯ E = -∂ₜB`, `∇ ⨯ H = J + ∂ₜD`.

Moreover, for twice continuously differentiable fields satisfying the two curl
equations on `Ω × J`, taking the divergence gives `∂ₜ(∇ ⬝ H) = 0` and
`ε ∂ₜ(∇ ⬝ E) = -σ ∇ ⬝ E`, so the divergence equations hold for all times in the
interval `J` once they hold at one time.

Source: D. H. Staelin, *Electromagnetics and Applications*, MIT OCW 6.013, Spring 2009,
ch. 2, §2.5.1, equations (2.5.1)–(2.5.7) (field equations and constitutive relations):
https://ocw.mit.edu/courses/6-013-electromagnetics-and-applications-spring-2009/MIT6_013S09_chap02.pdf

Source: J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999, ch. 6 (background).

Source: D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012, ch. 1 (background). -/
public theorem maxwellHomogeneousLinearMedium
    (Ω : Set (Space 3)) (J : Set ℝ) (ε μ σ : ℝ)
    (E H : Space 3 × ℝ → EuclideanSpace ℝ (Fin 3))
    (hε : 0 < ε) (hμ : 0 < μ) (hσ : 0 ≤ σ)
    (hΩ : IsOpen Ω) (hJ : IsOpen J) (hJInterval : J.OrdConnected)
    (hE : ContDiffOn ℝ 1 E (Ω ×ˢ J)) (hH : ContDiffOn ℝ 1 H (Ω ×ˢ J))
    : (solvesMaxwell Ω J ε μ σ E H ↔
        ∀ x ∈ Ω, ∀ t ∈ J,
          Space.div (fun y => ε • E (y, t)) x = 0 ∧
          Space.div (fun y => μ • H (y, t)) x = 0 ∧
          Space.curl (fun y => E (y, t)) x =
            -deriv (fun τ : ℝ => μ • H (x, τ)) t ∧
          Space.curl (fun y => H (y, t)) x =
            σ • E (x, t) + deriv (fun τ : ℝ => ε • E (x, τ)) t)
      ∧ (ContDiffOn ℝ 2 E (Ω ×ˢ J) → ContDiffOn ℝ 2 H (Ω ×ˢ J) →
        (∀ x ∈ Ω, ∀ t ∈ J,
          Space.curl (fun y => E (y, t)) x =
            (-μ) • deriv (fun τ : ℝ => H (x, τ)) t) →
        (∀ x ∈ Ω, ∀ t ∈ J,
          Space.curl (fun y => H (y, t)) x =
            σ • E (x, t) + ε • deriv (fun τ : ℝ => E (x, τ)) t) →
        (∀ x ∈ Ω, ∀ t ∈ J,
          deriv (fun τ : ℝ => Space.div (fun y => H (y, τ)) x) t = 0)
        ∧ (∀ x ∈ Ω, ∀ t ∈ J,
          ε * deriv (fun τ : ℝ => Space.div (fun y => E (y, τ)) x) t
            = -σ * Space.div (fun y => E (y, t)) x)
        ∧ (∀ x ∈ Ω, ∀ t₀ ∈ J,
          Space.div (fun y => E (y, t₀)) x = 0 →
          Space.div (fun y => H (y, t₀)) x = 0 →
          ∀ t ∈ J,
            Space.div (fun y => E (y, t)) x = 0 ∧
            Space.div (fun y => H (y, t)) x = 0))
    := by
  constructor
  · constructor
    · intro hs x hx t ht
      rcases hs with ⟨_, _, _, _, _, _, _, _, heq⟩
      have hEt := time_differentiable Ω J hΩ hJ E hE x hx t ht
      have hHt := time_differentiable Ω J hΩ hJ H hH x hx t ht
      have hμd : deriv (fun τ : ℝ => μ • H (x, τ)) t =
          μ • deriv (fun τ : ℝ => H (x, τ)) t := by
        simpa only [Pi.smul_def] using deriv_const_smul μ hHt
      have hεd : deriv (fun τ : ℝ => ε • E (x, τ)) t =
          ε • deriv (fun τ : ℝ => E (x, τ)) t := by
        simpa only [Pi.smul_def] using deriv_const_smul ε hEt
      simpa only [div_smul_on Ω J hΩ hJ E hE x hx t ht,
        div_smul_on Ω J hΩ hJ H hH x hx t ht, mul_eq_zero,
        hε.ne', hμ.ne', false_or, hμd, hεd, neg_smul] using heq x hx t ht
    · intro hs
      refine ⟨hε, hμ, hσ, hΩ, hJ, hJInterval, hE, hH, ?_⟩
      intro x hx t ht
      have hEt := time_differentiable Ω J hΩ hJ E hE x hx t ht
      have hHt := time_differentiable Ω J hΩ hJ H hH x hx t ht
      have hμd : deriv (fun τ : ℝ => μ • H (x, τ)) t =
          μ • deriv (fun τ : ℝ => H (x, τ)) t := by
        simpa only [Pi.smul_def] using deriv_const_smul μ hHt
      have hεd : deriv (fun τ : ℝ => ε • E (x, τ)) t =
          ε • deriv (fun τ : ℝ => E (x, τ)) t := by
        simpa only [Pi.smul_def] using deriv_const_smul ε hEt
      simpa only [div_smul_on Ω J hΩ hJ E hE x hx t ht,
        div_smul_on Ω J hΩ hJ H hH x hx t ht, mul_eq_zero,
        hε.ne', hμ.ne', false_or, hμd, hεd, neg_smul] using hs x hx t ht
  · intro hE2 hH2 hcE hcH
    have hevol := divergence_evolution Ω J ε μ σ hμ hΩ hJ E H hE2 hH2 hcE hcH
    refine ⟨fun x hx t ht => (hevol x hx t ht).1,
      fun x hx t ht => (hevol x hx t ht).2, ?_⟩
    intro x hx t₀ ht₀ hE₀ hH₀ t ht
    constructor
    · apply linear_ode_zero J hJ hJInterval
        (fun τ => Space.div (fun y => E (y, τ)) x) (-σ / ε) ?_ t₀ ht₀ hE₀ t ht
      intro s hs
      have hd := div_time_on Ω J hΩ hJ E hE2 x hx s hs
      apply hd.congr_deriv
      rw [← hd.deriv]
      field_simp [hε.ne']
      nlinarith [(hevol x hx s hs).2]
    · apply linear_ode_zero J hJ hJInterval
        (fun τ => Space.div (fun y => H (y, τ)) x) 0 ?_ t₀ ht₀ hH₀ t ht
      intro s hs
      have hd := div_time_on Ω J hΩ hJ H hH2 x hx s hs
      apply hd.congr_deriv
      rw [← hd.deriv, (hevol x hx s hs).1, zero_mul]
end WantedExt.Physics.MaxwellHomogeneousLinearMedium
