/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Dynamics.LaSalle


public section

/-!
# PD setpoint control with gravity compensation

The statement `WantedExt.Physics.pd_gravityCompensation_setpoint` combines the energy identity,
compact energy sublevels, global forward continuation, convergence to the setpoint, and interval
uniqueness for locally Lipschitz robot dynamics with positive-definite gains, uniformly bounded
positive inertia, and the passivity identity.

## Main results

* `WantedExt.Physics.pd_gravityCompensation_setpoint`.

## References

K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), Proposition 8.1, p. 279, and Section 11.4.1, Eqs. (11.38)–(11.43),
pp. 432–433.
-/

namespace WantedExt.Physics

open Filter Matrix Metric Set
open scoped NNReal Topology Matrix.Norms.Elementwise

private lemma skew_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (toEuclideanLin A v) = 0 := by
  change inner ℝ v (toEuclideanCLM (𝕜 := ℝ) A v) = 0
  rw [inner_toEuclideanCLM]
  have h : v.ofLp ⬝ᵥ Aᵀ *ᵥ v.ofLp = v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [hA, neg_mulVec, dotProduct_neg] at h
  linarith
private lemma inertia_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (m : ℝ) (hm : 0 < m)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n),
      m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin A v)) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) ?_
  intro v hv
  have hne : WithLp.toLp 2 v ≠ (0 : EuclideanSpace ℝ (Fin n)) := by
    intro h
    apply hv
    exact congrArg WithLp.ofLp h
  have hpos : 0 < m * ‖WithLp.toLp 2 v‖ ^ 2 := mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hp := hpos.trans_le (hbound (WithLp.toLp 2 v))
  change 0 < inner ℝ (WithLp.toLp 2 v) (toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 v)) at hp
  simpa only [inner_toEuclideanCLM, WithLp.ofLp_toLp, star_trivial] using hp
private lemma closed_loop_acceleration {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hMsymm : ∀ θ, (M θ).IsSymm) (m : ℝ) (hm : 0 < m)
    (hMbound : ∀ θ v, m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin (M θ) v))
    (θd : EuclideanSpace ℝ (Fin n)) (Kp Kd : Matrix (Fin n) (Fin n) ℝ) :
    let E := EuclideanSpace ℝ (Fin n)
    let τ : E × E → E := fun z =>
      toEuclideanLin Kp (θd - z.1) - toEuclideanLin Kd z.2 + g z.1
    let F : E × E → E × E := fun z =>
      (z.2, toEuclideanLin ((M z.1)⁻¹)
        (τ z - toEuclideanLin (C z.1 z.2) z.2 - g z.1))
    ∀ z, toEuclideanLin (M z.1) (F z).2 =
      toEuclideanLin Kp (θd - z.1) - toEuclideanLin Kd z.2 -
        toEuclideanLin (C z.1 z.2) z.2 := by
  intro E τ F z
  have hMpos := inertia_posDef (M z.1) (hMsymm z.1) m hm (hMbound z.1)
  have hMinv : M z.1 * (M z.1)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hMpos.isUnit)
  change toEuclideanCLM (𝕜 := ℝ) (M z.1)
    (toEuclideanCLM (𝕜 := ℝ) ((M z.1)⁻¹)
      (τ z - toEuclideanLin (C z.1 z.2) z.2 - g z.1)) = _
  rw [← mul_apply_eq_comp, ← map_mul, hMinv, map_one, one_apply_eq_self]
  dsimp [τ]
  abel
private lemma energy_derivative {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ContDiff ℝ 1 M) (hMsymm : ∀ θ, (M θ).IsSymm)
    (θd : EuclideanSpace ℝ (Fin n)) (Kp Kd : Matrix (Fin n) (Fin n) ℝ)
    (hKp : Kp.PosDef) (hKd : Kd.PosDef)
    (I : Set ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (t : ℝ) (a : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (hx : HasDerivWithinAt x ((x t).2, a) I t)
    (hdyn : toEuclideanLin (M (x t).1) a =
      toEuclideanLin Kp (θd - (x t).1) - toEuclideanLin Kd (x t).2 -
        toEuclideanLin B (x t).2)
    (hskew : (fderiv ℝ M (x t).1 (x t).2 - (2 : ℝ) • B)ᵀ =
      -(fderiv ℝ M (x t).1 (x t).2 - (2 : ℝ) • B)) :
    HasDerivWithinAt (fun s =>
      1 / 2 * inner ℝ (θd - (x s).1) (toEuclideanLin Kp (θd - (x s).1)) +
        1 / 2 * inner ℝ (x s).2 (toEuclideanLin (M (x s).1) (x s).2))
      (-inner ℝ (x t).2 (toEuclideanLin Kd (x t).2)) I t ∧
      -inner ℝ (x t).2 (toEuclideanLin Kd (x t).2) ≤ 0 := by
  let T : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hT (A : Matrix (Fin n) (Fin n) ℝ) : T A = toEuclideanCLM (𝕜 := ℝ) A := rfl
  have hθ : HasDerivWithinAt (fun s => (x s).1) (x t).2 I t :=
    hx.fst
  have hv : HasDerivWithinAt (fun s => (x s).2) a I t :=
    hx.snd
  have he : HasDerivWithinAt (fun s => θd - (x s).1) (-(x t).2) I t := by
    exact hθ.const_sub θd
  have hP : HasDerivWithinAt (fun s => toEuclideanCLM (𝕜 := ℝ) Kp (θd - (x s).1))
      (toEuclideanCLM (𝕜 := ℝ) Kp (-(x t).2)) I t :=
    (toEuclideanCLM (𝕜 := ℝ) Kp).hasFDerivAt.comp_hasDerivWithinAt t he
  have hMt : HasDerivWithinAt (fun s => M (x s).1)
      (fderiv ℝ M (x t).1 (x t).2) I t :=
    (hM.differentiable (by norm_num) (x t).1).hasFDerivAt.comp_hasDerivWithinAt t hθ
  have hTM : HasDerivWithinAt (fun s => T (M (x s).1))
      (T (fderiv ℝ M (x t).1 (x t).2)) I t :=
    T.hasFDerivAt.comp_hasDerivWithinAt t hMt
  have hMv := hTM.clm_apply hv
  have hder := ((he.inner ℝ hP).const_mul (1 / 2)).add ((hv.inner ℝ hMv).const_mul (1 / 2))
  simp only [hT] at hder
  have hsP := (isSymmetric_toEuclideanLin_iff.mpr hKp.isHermitian)
    (θd - (x t).1) (x t).2
  have hsM := (isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_iff_isSymm.mpr (hMsymm (x t).1))) a (x t).2
  have hs := skew_quadratic _ hskew (x t).2
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, inner_smul_right] at hs
  change HasDerivWithinAt (fun s =>
    1 / 2 * inner ℝ (θd - (x s).1) (toEuclideanLin Kp (θd - (x s).1)) +
      1 / 2 * inner ℝ (x s).2 (toEuclideanLin (M (x s).1) (x s).2))
    (1 / 2 * (inner ℝ (θd - (x t).1) (toEuclideanLin Kp (-(x t).2)) +
      inner ℝ (-(x t).2) (toEuclideanLin Kp (θd - (x t).1))) +
      1 / 2 * (inner ℝ (x t).2
        (toEuclideanLin (fderiv ℝ M (x t).1 (x t).2) (x t).2 +
          toEuclideanLin (M (x t).1) a) +
        inner ℝ a (toEuclideanLin (M (x t).1) (x t).2))) I t at hder
  constructor
  · convert hder using 1
    have hp : inner ℝ (x t).2 (toEuclideanLin Kp (θd - (x t).1)) =
        inner ℝ (θd - (x t).1) (toEuclideanLin Kp (x t).2) :=
      (real_inner_comm _ _).trans hsP
    have hm : inner ℝ (x t).2 (toEuclideanLin (M (x t).1) a) =
        inner ℝ a (toEuclideanLin (M (x t).1) (x t).2) :=
      (real_inner_comm _ _).trans hsM
    rw [hdyn, inner_sub_right, inner_sub_right] at hm
    simp only [map_neg, inner_neg_left, inner_neg_right, inner_add_right, hdyn, inner_sub_right]
    linarith only [hp, hm, hs]
  · apply neg_nonpos.mpr
    change 0 ≤ inner ℝ (x t).2 (toEuclideanCLM (𝕜 := ℝ) Kd (x t).2)
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hKd.posSemidef.dotProduct_mulVec_nonneg ((x t).2.ofLp)

private lemma coercive_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin A v) := by
  let E := EuclideanSpace ℝ (Fin n)
  let q : E → ℝ := fun v => inner ℝ v (toEuclideanLin A v)
  have hq : Continuous q := continuous_id.inner ((toEuclideanCLM (𝕜 := ℝ) A).continuous)
  have hpos (v : E) (hv : v ≠ 0) : 0 < q v := by
    have hv' : v.ofLp ≠ 0 := by
      intro h
      exact hv (congrArg (WithLp.toLp 2) h)
    change 0 < inner ℝ v (toEuclideanCLM (𝕜 := ℝ) A v)
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv'
  have hscale (r : ℝ) (v : E) : q (r • v) = r ^ 2 * q v := by
    simp only [q, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hunit (v : E) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases hne : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hq.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at hu
    refine ⟨q u, hpos u hu0, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv, q]
    · have hh := hmin (hunit v hv)
      change q u ≤ q (‖v‖⁻¹ • v) at hh
      rw [hscale] at hh
      have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖v‖)
      field_simp [hnorm] at hh'
      simpa [q, mul_comm] using hh'
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      exact hne ⟨_, hunit v hv⟩
    simp [hv]
private lemma quadratic_norm_bound (c s r : ℝ) (hc : 0 < c) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (h : c * s ^ 2 ≤ 2 * r) : s ≤ 1 + 2 * r / c := by
  by_cases hs1 : s ≤ 1
  · exact hs1.trans (le_add_of_nonneg_right (div_nonneg (by positivity) hc.le))
  · have hprod := mul_nonneg hc.le (mul_nonneg hs (sub_nonneg.mpr (le_of_not_ge hs1)))
    have hcs : c * s ≤ 2 * r := by nlinarith only [h, hprod]
    have hdiv : s ≤ 2 * r / c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hcs)
    linarith only [hdiv]
private lemma energy_sublevel_bounded {E : Type*} [NormedAddCommGroup E]
    (θd : E) (V : E × E → ℝ) (k m : ℝ) (hk : 0 < k) (hm : 0 < m)
    (hVbounds : ∀ z, k * ‖θd - z.1‖ ^ 2 + m * ‖z.2‖ ^ 2 ≤ 2 * V z)
    (x₀ : E × E) : Bornology.IsBounded {z | V z ≤ V x₀} := by
  have hr : 0 ≤ V x₀ := by
    have h₁ := mul_nonneg hk.le (sq_nonneg ‖θd - x₀.1‖)
    have h₂ := mul_nonneg hm.le (sq_nonneg ‖x₀.2‖)
    linarith only [hVbounds x₀, h₁, h₂]
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖θd‖ + (1 + 2 * V x₀ / k) + (1 + 2 * V x₀ / m), ?_⟩
  intro z hz
  change V z ≤ V x₀ at hz
  have h₁ := mul_nonneg hk.le (sq_nonneg ‖θd - z.1‖)
  have h₂ := mul_nonneg hm.le (sq_nonneg ‖z.2‖)
  have he := quadratic_norm_bound k ‖θd - z.1‖ (V x₀) hk (norm_nonneg _) hr
    (by linarith only [hVbounds z, hz, h₂])
  have hv := quadratic_norm_bound m ‖z.2‖ (V x₀) hm (norm_nonneg _) hr
    (by linarith only [hVbounds z, hz, h₁])
  have hθ : ‖z.1‖ ≤ ‖θd‖ + (1 + 2 * V x₀ / k) := by
    calc
      ‖z.1‖ = ‖θd - (θd - z.1)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖θd‖ + ‖θd - z.1‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl he
  rw [Prod.norm_def]
  exact max_le (hθ.trans (le_add_of_nonneg_right (by positivity)))
    (hv.trans (le_add_of_nonneg_left (by positivity)))
private lemma energy_sublevel_compact {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hM : Continuous M) (m : ℝ) (hm : 0 < m)
    (hbound : ∀ θ v, m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin (M θ) v))
    (θd : EuclideanSpace ℝ (Fin n)) (Kp : Matrix (Fin n) (Fin n) ℝ)
    (hKp : Kp.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    IsCompact {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      1 / 2 * inner ℝ (θd - z.1) (toEuclideanLin Kp (θd - z.1)) +
        1 / 2 * inner ℝ z.2 (toEuclideanLin (M z.1) z.2) ≤
      1 / 2 * inner ℝ (θd - x₀.1) (toEuclideanLin Kp (θd - x₀.1)) +
        1 / 2 * inner ℝ x₀.2 (toEuclideanLin (M x₀.1) x₀.2)} := by
  let E := EuclideanSpace ℝ (Fin n)
  let V : E × E → ℝ := fun z =>
    1 / 2 * inner ℝ (θd - z.1) (toEuclideanLin Kp (θd - z.1)) +
      1 / 2 * inner ℝ z.2 (toEuclideanLin (M z.1) z.2)
  obtain ⟨k, hk, hkp⟩ := coercive_quadratic Kp hKp
  have hV : Continuous V := by
    have he : Continuous (fun z : E × E => θd - z.1) := continuous_const.sub continuous_fst
    have hP := he.inner (𝕜 := ℝ) ((toEuclideanCLM (𝕜 := ℝ) Kp).continuous.comp he)
    have hMv := (continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).comp
      ((hM.comp continuous_fst).prodMk continuous_snd)
    exact (hP.const_mul (1 / 2)).add ((continuous_snd.inner (𝕜 := ℝ) hMv).const_mul (1 / 2))
  have hVbounds (z : E × E) :
      k * ‖θd - z.1‖ ^ 2 + m * ‖z.2‖ ^ 2 ≤ 2 * V z := by
    have h₁ := hkp (θd - z.1)
    have h₂ := hbound z.1 z.2
    dsimp [V]
    linarith only [h₁, h₂]
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_le hV continuous_const)
    (energy_sublevel_bounded θd V k m hk hm hVbounds x₀)

private lemma autonomous_local_estimate {E : Type*} [NormedAddCommGroup E]
    (F : E → E) (hF : LocallyLipschitz F) :
    ∀ p ∈ (univ : Set (ℝ × E)), ∃ C : NNReal, ∃ s ∈ 𝓝 p,
      ∀ t : ℝ, ∀ x y : E, (t, x) ∈ s ∩ univ → (t, y) ∈ s ∩ univ →
        dist (F x) (F y) ≤ C * dist x y := by
  intro p _
  obtain ⟨C, s, hs, hC⟩ := hF p.2
  refine ⟨C, Prod.snd ⁻¹' s, continuous_snd.continuousAt.preimage_mem_nhds hs, ?_⟩
  intro t x y hx hy
  exact hC.dist_le_mul x hx.1 y hy.1
private lemma energy_antitone (f : ℝ → ℝ) (I : Set ℝ) (hI : I.OrdConnected)
    (hdecrease : ∀ t ∈ I, ∃ d ≤ 0, HasDerivWithinAt f d I t) : AntitoneOn f I := by
  classical
  choose d hd hder using hdecrease
  have hc : ContinuousOn f I := fun t ht => (hder t ht).continuousWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos hI.convex hc
    (f' := fun t => if ht : t ∈ I then d t ht else 0)
  · intro t ht
    have htI := interior_subset ht
    simpa only [dite_eq_left htI] using (hder t htI).mono interior_subset
  · intro t ht
    simp only [dite_eq_left (interior_subset ht)]
    exact hd t (interior_subset ht)
private lemma compact_forward_solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : E → E) (hF : LocallyLipschitz F)
    (V : E → ℝ) (_hV : Continuous V)
    (hcompact : ∀ x₀, IsCompact {z | V z ≤ V x₀})
    (hdecrease : ∀ (I : Set ℝ) (x : ℝ → E),
      (∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t) →
      ∀ t ∈ I, ∃ d ≤ 0, HasDerivWithinAt (fun s => V (x s)) d I t)
    (x₀ : E) : ∃ x : ℝ → E, x 0 = x₀ ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t) ∧
      ∀ t : ℝ, 0 ≤ t → V (x t) ≤ V x₀ := by
  classical
  obtain ⟨I, x, hx0, hI, h0, hord, hx, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      univ (fun p : ℝ × E => F p.2) 0 x₀ isOpen_univ (mem_univ _)
      (hF.continuous.comp continuous_snd).continuousOn (autonomous_local_estimate F hF)
  have hsol : ∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t :=
    fun t ht => (hx t ht).2.hasDerivWithinAt
  have hanti : AntitoneOn (fun t => V (x t)) I :=
    energy_antitone (fun t => V (x t)) I
      (ordConnected_iff.mpr (fun a ha b hb _ => hord a ha b hb)) (hdecrease I x hsol)
  have hbound : ∀ t ∈ I, 0 ≤ t → V (x t) ≤ V x₀ := by
    intro t ht ht0
    simpa only [hx0] using hanti h0 ht ht0
  have hunbounded : ¬ BddAbove I := by
    rintro ⟨B, hB⟩
    have hB0 : 0 ≤ B := hB h0
    let K : Set (ℝ × E) := Icc 0 B ×ˢ {z | V z ≤ V x₀}
    have hK : IsCompact K := isCompact_Icc.prod (hcompact x₀)
    obtain ⟨c, hc, hescape⟩ := (hexit K hK (subset_univ K)).1
    by_cases hc0 : 0 ≤ c
    · exact hescape c hc le_rfl ⟨⟨hc0, hB hc⟩, hbound c hc hc0⟩
    · exact hescape 0 h0 (le_of_not_ge hc0) ⟨⟨le_rfl, hB0⟩, by simp [hx0]⟩
  have hforward : Ici (0 : ℝ) ⊆ I := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp hunbounded t
    exact hord 0 h0 u hu ⟨ht, htu.le⟩
  refine ⟨x, hx0, fun t ht => (hx t (hforward ht)).2.hasDerivWithinAt, ?_⟩
  exact fun t ht => hbound t (hforward ht) ht

private lemma derivative_on_interval_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {F : E → E} {b t : ℝ}
    (hx : HasDerivWithinAt x (F (x t)) (Icc 0 b) t) (ht : t ∈ Ico 0 b) :
    HasDerivWithinAt x (F (x t)) (Ici t) t := by
  apply hx.mono_of_mem_nhdsWithin
  have hright : Iic b ∈ 𝓝[Ici t] t := nhdsWithin_le_nhds (Iic_mem_nhds ht.2)
  filter_upwards [self_mem_nhdsWithin, hright] with s hs hsb
  exact ⟨ht.1.trans hs, hsb⟩
private lemma interval_solution_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → E) (hF : LocallyLipschitz F)
    (x y : ℝ → E) (I : Set ℝ) (hI : I.OrdConnected) (h0 : 0 ∈ I)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t)
    (hy : ∀ t ∈ I, HasDerivWithinAt y (F (y t)) I t)
    (hxy : x 0 = y 0) : EqOn x y (I ∩ Ici 0) := by
  intro b hb
  have hsub : Icc 0 b ⊆ I := hI.out h0 hb.1
  have hxc : ContinuousOn x (Icc 0 b) :=
    fun t ht => (hx t ht.1).continuousWithinAt.mono (fun _ hu => hu.1)
  have hyc : ContinuousOn y (Icc 0 b) :=
    fun t ht => (hy t (hsub ht)).continuousWithinAt.mono hsub
  let K : Set E := x '' Icc 0 b ∪ y '' Icc 0 b
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hxc).union (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hF.locallyLipschitzOn
  have huniq : EqOn x y (Icc 0 b) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => K)
      (fun _ _ => hL) hxc
      (fun t ht => derivative_on_interval_right ((hx t ht.1).mono (fun _ hu => hu.1)) ht)
      (fun t ht => Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) hyc
      (fun t ht => derivative_on_interval_right ((hy t (hsub ⟨ht.1, ht.2.le⟩)).mono hsub) ht)
      (fun t ht => Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) hxy
  exact huniq ⟨hb.2, le_rfl⟩
private lemma compact_solution_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : LocallyLipschitz F) (K : Set E) (hK : IsCompact K)
    (hglob : ∀ z : K, ∃ x : ℝ → E, x 0 = z ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t) ∧
      ∀ t : ℝ, 0 ≤ t → x t ∈ K) :
    ∃ ϕ : Flow ℝ≥0 K, ∀ z : K, ∃ x : ℝ → E, x 0 = z ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t) ∧
      ∀ t : ℝ≥0, (ϕ t z : E) = x t := by
  classical
  choose x hx0 hxsol hxK using hglob
  let p : ℝ≥0 → K → K := fun t z => ⟨x z t, hxK z t t.2⟩
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hF.locallyLipschitzOn
  have hxc (z : K) : ContinuousOn (x z) (Ici 0) :=
    fun t ht => (hxsol z t ht).continuousWithinAt
  have htime (z : K) : Continuous (fun t : ℝ≥0 => x z t) :=
    (hxc z).comp_continuous NNReal.continuous_coe (fun t => t.2)
  have hdist (t : ℝ≥0) (z w : K) :
      dist (x z t) (x w t) ≤ dist (z : E) w * Real.exp (L * t) := by
    have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun _ hu => hu.1
    have h := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F) (s := fun _ => K)
      (a := 0) (b := t) (K := L) (δ := dist (z : E) w)
      (fun _ _ => hL) ((hxc z).mono hsub)
      (fun u hu => derivative_on_interval_right ((hxsol z u hu.1).mono hsub) hu)
      (fun u hu => hxK z u hu.1) ((hxc w).mono hsub)
      (fun u hu => derivative_on_interval_right ((hxsol w u hu.1).mono hsub) hu)
      (fun u hu => hxK w u hu.1) (by simp [hx0]) t ⟨t.2, le_rfl⟩
    simpa only [sub_zero] using h
  have hjoint : Continuous (fun q : ℝ≥0 × K => x q.2 q.1) := by
    rw [continuous_iff_continuousAt]
    intro q
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hbound (r : ℝ≥0 × K) :
        dist (x r.2 r.1) (x q.2 q.1) ≤
          dist (r.2 : E) q.2 * Real.exp (L * r.1) + dist (x q.2 r.1) (x q.2 q.1) :=
      (dist_triangle _ _ _).trans (add_le_add (hdist r.1 r.2 q.2) le_rfl)
    have hc : Continuous (fun r : ℝ≥0 × K =>
        dist (r.2 : E) q.2 * Real.exp (L * r.1) + dist (x q.2 r.1) (x q.2 q.1)) := by
      apply Continuous.add
      · exact (continuous_snd.subtype_val.dist continuous_const).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst)))
      · exact ((htime q.2).comp continuous_fst).dist continuous_const
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall hbound)
    simpa using hc.tendsto q
  have hadd (t s : ℝ≥0) (z : K) : p (t + s) z = p t (p s z) := by
    apply Subtype.ext
    let y : ℝ → E := fun u => x z (u + s)
    have hysol : ∀ u ∈ Ici 0, HasDerivWithinAt y (F (y u)) (Ici 0) u := by
      intro u hu
      have h := (hxsol z (u + s) (add_nonneg hu s.2)).scomp u
        (((hasDerivAt_id u).add_const (s : ℝ)).hasDerivWithinAt (s := Ici 0))
        (fun r (hr : r ∈ Ici (0 : ℝ)) => add_nonneg hr s.2)
      simpa only [y, Function.comp_def, id_eq, one_smul] using h
    have heq := interval_solution_unique F hF (x (p s z)) y (Ici 0) ordConnected_Ici
      (mem_Ici.mpr le_rfl) (hxsol (p s z)) hysol (by simp [y, hx0, p])
    have ht := heq ⟨t.2, t.2⟩
    change x z ((t : ℝ) + (s : ℝ)) = x (p s z) t
    exact ht.symm
  let ϕ : Flow ℝ≥0 K := {
    toFun := p
    cont' := hjoint.subtype_mk _
    map_add' := hadd
    map_zero' := fun z => Subtype.ext (hx0 z) }
  exact ⟨ϕ, fun z => ⟨x z, hx0 z, hxsol z, fun _ => rfl⟩⟩

private lemma constant_energy_equilibrium {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × E → E × E) (V : E × E → ℝ) (D : E → ℝ)
    (hD : ∀ v, v ≠ 0 → 0 < D v) (p : E)
    (heq : ∀ z, z.2 = 0 → (F z).2 = 0 → z.1 = p)
    (x : ℝ → E × E) (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t)
    (henergy : ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun s => V (x s)) (-D (x t).2) (Ici 0) t)
    (hconstant : ∀ t ∈ Ici 0, V (x t) = V (x 0)) : x 0 = (p, 0) := by
  have hv (t : ℝ) (ht : t ∈ Ici 0) : (x t).2 = 0 := by
    have hc : HasDerivWithinAt (fun s => V (x s)) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (V (x 0))).congr hconstant (hconstant t ht)
    have hz := ((uniqueDiffOn_Ici 0) t ht).eq_deriv (Ici 0) (henergy t ht) hc
    by_contra hn
    exact (ne_of_lt (neg_neg_of_pos (hD _ hn))) hz
  have hacc : (F (x 0)).2 = 0 := by
    have hvel : HasDerivWithinAt (fun t => (x t).2) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Ici 0) (0 : E)).congr hv (hv 0 (mem_Ici.mpr le_rfl))
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) (hx 0 (mem_Ici.mpr le_rfl)).snd hvel
  exact Prod.ext (heq (x 0) (hv 0 (mem_Ici.mpr le_rfl)) hacc) (hv 0 (mem_Ici.mpr le_rfl))
private lemma lasalle_singleton_convergence {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (ϕ : Flow ℝ≥0 X) (V : X → ℝ) (hV : Continuous V)
    (p x : X) (hanti : Antitone (fun t => V (ϕ t x)))
    (hconstant : ∀ y : X, (∀ t, V (ϕ t y) = V y) → y = p) :
    Tendsto (fun t => ϕ t x) atTop (𝓝 p) := by
  have h := Flow.lasalle ϕ hV (K := univ) (E := {p}) isCompact_univ (fun _ => mem_univ _)
    hanti (fun y _ hy => hconstant y hy)
  rw [_root_.tendsto_nhds]
  intro U hU hp
  apply h.2.2 U hU
  intro y hy
  have hyp : y = p := by
    calc
      y = ϕ 0 y := (ϕ.map_zero' y).symm
      _ = p := hy 0
  simpa only [hyp] using hp
private lemma compact_solution_converges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E × E → E × E) (hF : LocallyLipschitz F) (V : E × E → ℝ) (hV : Continuous V)
    (D : E → ℝ) (hD : ∀ v, v ≠ 0 → 0 < D v) (p : E)
    (heq : ∀ z, z.2 = 0 → (F z).2 = 0 → z.1 = p)
    (hcompact : ∀ z, IsCompact {w | V w ≤ V z})
    (hglob : ∀ z, ∃ x : ℝ → E × E, x 0 = z ∧
      (∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t) ∧
      ∀ t : ℝ, 0 ≤ t → V (x t) ≤ V z)
    (henergy : ∀ (I : Set ℝ) (x : ℝ → E × E),
      (∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t) → ∀ t ∈ I,
      HasDerivWithinAt (fun s => V (x s)) (-D (x t).2) I t ∧ -D (x t).2 ≤ 0)
    (x : ℝ → E × E) (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (F (x t)) (Ici 0) t)
    (hp : V (p, 0) ≤ V (x 0)) : Tendsto x atTop (𝓝 (p, 0)) := by
  classical
  let K := {w | V w ≤ V (x 0)}
  have hK : IsCompact K := hcompact (x 0)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let pK : K := ⟨(p, 0), hp⟩
  let z₀ : K := ⟨x 0, by dsimp [K]; exact le_rfl⟩
  obtain ⟨ϕ, hϕ⟩ := compact_solution_flow F hF K hK (fun z => by
    obtain ⟨y, hy0, hysol, hybound⟩ := hglob z
    exact ⟨y, hy0, hysol, fun t ht => (hybound t ht).trans z.2⟩)
  have hanti (z : K) : Antitone (fun t : ℝ≥0 => V (ϕ t z)) := by
    obtain ⟨y, hy0, hysol, hyϕ⟩ := hϕ z
    have ha := energy_antitone (fun t => V (y t)) (Ici 0) ordConnected_Ici
      (fun t ht => ⟨_, (henergy (Ici 0) y hysol t ht).2, (henergy (Ici 0) y hysol t ht).1⟩)
    intro t s hts
    change V (ϕ s z) ≤ V (ϕ t z)
    rw [hyϕ, hyϕ]
    exact ha t.2 s.2 (NNReal.coe_le_coe.mpr hts)
  have hconst (z : K) (hc : ∀ t, V (ϕ t z) = V z) : z = pK := by
    obtain ⟨y, hy0, hysol, hyϕ⟩ := hϕ z
    have hyc : ∀ t ∈ Ici 0, V (y t) = V (y 0) := by
      intro t ht
      rw [hy0]
      exact (congrArg V (hyϕ ⟨t, ht⟩)).symm.trans (hc ⟨t, ht⟩)
    have hz := constant_energy_equilibrium F V D hD p heq y hysol
      (fun t ht => (henergy (Ici 0) y hysol t ht).1) hyc
    apply Subtype.ext
    exact hy0.symm.trans hz
  have hl := lasalle_singleton_convergence ϕ (fun z : K => V z)
    (hV.comp continuous_subtype_val) pK z₀ (hanti z₀) hconst
  have hlE : Tendsto (fun t => (ϕ t z₀ : E × E)) atTop (𝓝 (p, 0)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hl
  obtain ⟨y, hy0, hysol, hyϕ⟩ := hϕ z₀
  have hxy := interval_solution_unique F hF x y (Ici 0) ordConnected_Ici
    (mem_Ici.mpr le_rfl) hx hysol hy0.symm
  apply (hlE.comp Real.tendsto_toNNReal_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change (ϕ t.toNNReal z₀ : E × E) = x t
  rw [hyϕ, Real.coe_toNNReal t ht]
  exact (hxy ⟨ht, ht⟩).symm

/-- For a robot in finite-dimensional real configuration space, suppose the inertia matrix `M`
is continuously differentiable and symmetric, with uniform quadratic-form bounds
`m I ≼ M θ ≼ mMax I`, where `0 < m ≤ mMax`. Suppose `C` is continuous and linear in velocity,
`g` is continuous, and the directional derivative `fderiv ℝ M θ v` satisfies the passivity
identity: its difference with `2 C θ v` is skew-symmetric. Fix a setpoint `θd` and positive
definite gains `Kp`, `Kd`. Apply exactly the torque `Kp (θd - θ) - Kd v + g θ` to the dynamics
`M θ a + (C θ v) v + g θ = τ`, and assume the resulting state vector field is locally Lipschitz.
Then:

1. Along every solution, the error energy has derivative `-⟪v, Kd v⟫ ≤ 0`.
2. Every initial state has a solution for all nonnegative times, confined to its compact
   initial-energy sublevel set. Every interval solution with that initial state agrees with
   this global solution on its nonnegative domain, giving global forward continuation.
3. Along these solutions the configuration tends to `θd` and the velocity tends to zero.

Solutions on a time set are expressed using `HasDerivWithinAt`, including the right derivative
at time zero. Matrices act through `toEuclideanLin`, and inertia bounds use the Euclidean norm.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), Proposition 8.1, p. 279, and Section 11.4.1, Eqs. (11.38)–(11.43),
pp. 432–433. The planned result explicitly includes the uniform inertia bounds needed for
compact sublevel sets and global existence. -/
public theorem pd_gravityCompensation_setpoint {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hM : ContDiff ℝ 1 M) (hMsymm : ∀ θ, (M θ).IsSymm)
    (m mMax : ℝ) (hm : 0 < m) (hmMax : m ≤ mMax)
    (hMbounds : ∀ θ v, m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin (M θ) v) ∧
      inner ℝ v (toEuclideanLin (M θ) v) ≤ mMax * ‖v‖ ^ 2)
    (hC : Continuous (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      C x.1 x.2))
    (hClinear : ∀ θ, ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      ∀ v, C θ v = L v)
    (hg : Continuous g)
    (hpassivity : ∀ θ v,
      (fderiv ℝ M θ v - (2 : ℝ) • C θ v)ᵀ = -(fderiv ℝ M θ v - (2 : ℝ) • C θ v))
    (θd : EuclideanSpace ℝ (Fin n)) (Kp Kd : Matrix (Fin n) (Fin n) ℝ)
    (hKp : Kp.PosDef) (hKd : Kd.PosDef) :
    let E := EuclideanSpace ℝ (Fin n)
    let τ : E × E → E := fun x =>
      toEuclideanLin Kp (θd - x.1) - toEuclideanLin Kd x.2 + g x.1
    let F : E × E → E × E := fun x =>
      (x.2, toEuclideanLin ((M x.1)⁻¹)
        (τ x - toEuclideanLin (C x.1 x.2) x.2 - g x.1))
    let V : E × E → ℝ := fun x =>
      1 / 2 * inner ℝ (θd - x.1) (toEuclideanLin Kp (θd - x.1)) +
        1 / 2 * inner ℝ x.2 (toEuclideanLin (M x.1) x.2)
    let Sol : Set ℝ → (ℝ → E × E) → Prop := fun I x =>
      ∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t
    ∀ (hLip : LocallyLipschitz F),
      (∀ (I : Set ℝ) (x : ℝ → E × E), Sol I x → ∀ t ∈ I,
        HasDerivWithinAt (fun s => V (x s))
          (-inner ℝ (x t).2 (toEuclideanLin Kd (x t).2)) I t ∧
        -inner ℝ (x t).2 (toEuclideanLin Kd (x t).2) ≤ 0) ∧
      ∀ x₀ : E × E,
        IsCompact {z : E × E | V z ≤ V x₀} ∧
        ∃ x : ℝ → E × E, x 0 = x₀ ∧ Sol (Ici 0) x ∧
          (∀ t : ℝ, 0 ≤ t → x t ∈ {z : E × E | V z ≤ V x₀}) ∧
          Tendsto (fun t => (x t).1) atTop (𝓝 θd) ∧
          Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E)) ∧
          ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I →
            y 0 = x₀ → Sol I y → EqOn x y (I ∩ Ici 0)
    := by
  classical
  have _ := hmMax
  have _ := hC
  have _ := hClinear
  have _ := hg
  intro E τ F V Sol hLip
  have henergy : ∀ (I : Set ℝ) (x : ℝ → E × E), Sol I x → ∀ t ∈ I,
      HasDerivWithinAt (fun s => V (x s))
        (-inner ℝ (x t).2 (toEuclideanLin Kd (x t).2)) I t ∧
      -inner ℝ (x t).2 (toEuclideanLin Kd (x t).2) ≤ 0 := by
    intro I x hx t ht
    exact energy_derivative M hM hMsymm θd Kp Kd hKp hKd I x t (F (x t)).2
      (C (x t).1 (x t).2) (hx t ht)
      (closed_loop_acceleration M C g hMsymm m hm (fun θ v => (hMbounds θ v).1)
        θd Kp Kd (x t)) (hpassivity (x t).1 (x t).2)
  have hcompact : ∀ x₀ : E × E, IsCompact {z | V z ≤ V x₀} := fun x₀ =>
    energy_sublevel_compact M hM.continuous m hm (fun θ v => (hMbounds θ v).1)
      θd Kp hKp x₀
  refine ⟨henergy, fun x₀ => ⟨hcompact x₀, ?_⟩⟩
  have hV : Continuous V := by
    have he : Continuous (fun z : E × E => θd - z.1) := continuous_const.sub continuous_fst
    have hP := he.inner (𝕜 := ℝ) ((toEuclideanCLM (𝕜 := ℝ) Kp).continuous.comp he)
    have hMv := (continuous_uncurry_toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).comp
      ((hM.continuous.comp continuous_fst).prodMk continuous_snd)
    exact (hP.const_mul (1 / 2)).add ((continuous_snd.inner (𝕜 := ℝ) hMv).const_mul (1 / 2))
  have hglobal : ∀ z : E × E, ∃ x : ℝ → E × E, x 0 = z ∧ Sol (Ici 0) x ∧
      ∀ t : ℝ, 0 ≤ t → V (x t) ≤ V z := fun z =>
    compact_forward_solution F hLip V hV hcompact
      (fun I y hy t ht => ⟨_, (henergy I y hy t ht).2, (henergy I y hy t ht).1⟩) z
  have hD (v : E) (hv : v ≠ 0) : 0 < inner ℝ v (toEuclideanLin Kd v) := by
    change 0 < inner ℝ v (toEuclideanCLM (𝕜 := ℝ) Kd v)
    rw [inner_toEuclideanCLM]
    have hv' : v.ofLp ≠ 0 := fun h => hv (congrArg (WithLp.toLp 2) h)
    simpa only [star_trivial] using hKd.dotProduct_mulVec_pos hv'
  have heq (z : E × E) (hv : z.2 = 0) (ha : (F z).2 = 0) : z.1 = θd := by
    have hacc : toEuclideanLin (M z.1) (F z).2 =
        toEuclideanLin Kp (θd - z.1) - toEuclideanLin Kd z.2 -
          toEuclideanLin (C z.1 z.2) z.2 :=
      closed_loop_acceleration M C g hMsymm m hm
        (fun θ v => (hMbounds θ v).1) θd Kp Kd z
    simp only [ha, hv, map_zero, sub_zero] at hacc
    have hraw := congrArg WithLp.ofLp hacc.symm
    change Kp *ᵥ (θd - z.1).ofLp = 0 at hraw
    have he : θd - z.1 = 0 :=
      congrArg (WithLp.toLp 2) (hKp.mulVec_injective (hraw.trans (mulVec_zero Kp).symm))
    exact (sub_eq_zero.mp he).symm
  have hnonneg : 0 ≤ V x₀ := by
    have h₁ : 0 ≤ inner ℝ (θd - x₀.1) (toEuclideanLin Kp (θd - x₀.1)) := by
      change 0 ≤ inner ℝ (θd - x₀.1) (toEuclideanCLM (𝕜 := ℝ) Kp (θd - x₀.1))
      rw [inner_toEuclideanCLM]
      simpa only [star_trivial] using hKp.posSemidef.dotProduct_mulVec_nonneg
        ((θd - x₀.1).ofLp)
    have h₂ := (hMbounds x₀.1 x₀.2).1
    have h₃ := mul_nonneg hm.le (sq_nonneg ‖x₀.2‖)
    dsimp only [V]
    linarith only [h₁, h₂, h₃]
  obtain ⟨x, hx0, hxsol, hxbound⟩ := hglobal x₀
  have hp : V (θd, 0) ≤ V (x 0) := by simpa [V, hx0] using hnonneg
  have hlim := compact_solution_converges F hLip V hV
    (fun v => inner ℝ v (toEuclideanLin Kd v)) hD θd heq hcompact hglobal henergy x hxsol hp
  refine ⟨x, hx0, hxsol, hxbound, continuous_fst.continuousAt.tendsto.comp hlim,
    continuous_snd.continuousAt.tendsto.comp hlim, ?_⟩
  intro I y hI h0 hy0 hysol
  exact interval_solution_unique F hLip x y I hI h0 hxsol hysol (hx0.trans hy0.symm)

end WantedExt.Physics
