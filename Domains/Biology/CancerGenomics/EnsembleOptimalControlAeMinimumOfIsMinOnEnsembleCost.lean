/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Bang-bang structure of optimal doses

This module proves
`WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted.ae_minimum_of_isMinOn_ensembleCost`:
for the averaged ensemble cost `𝒥(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` of the multi-clone model of
`Domains.Biology.CancerGenomics.EnsembleOptimalControl`, an optimal dose `D⋆` minimises `ψ(t) v`
over `v ∈ [0, D_max]` for almost every `t ∈ [0, T]`, where
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_{D⋆}^θ(t)) dμ(θ)` is the ensemble switching function; hence `D⋆ = 0`
where `ψ > 0` and `D⋆ = D_max` where `ψ < 0`.

The proof shows the first-order condition `∫₀ᵀ ψ (D' - D⋆) ≥ 0` for every admissible dose `D'`
and concludes with `ae_minimum_of_integral_nonneg` and `bangBang_of_minimum`. The steps are:

* the derivative `∂ₓF(X, d)` of the controlled field in closed form, with its quadratic
  remainder, and bounds on the field, its derivative and `F₁` that are uniform over a continuous
  family of admissible parameters on a compact space;
* Gronwall estimates forward and backward in time, from
  `MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral`;
* existence of a Carathéodory trajectory for every admissible dose: Banach's fixed point theorem
  for the rescaled Picard map `Z ↦ e^{-λt} (x₀ + ∫₀ᵗ F(e^{λs} Z(s), D(s)) ds)` on `C([0, T])` with
  a coordinatewise truncation of the field, and the invariance of the state set
  (`IsSolution.mapsTo_stateSet`) to remove the truncation;
* the adjoint identity, by integration by parts for absolutely continuous functions, which gives
  for every parameter `θ` and `ε ∈ [0, 1]` the expansion
  `J_θ(D⋆ + ε (D' - D⋆)) = J_θ(D⋆) + ε ∫₀ᵀ (g^θ · F₁^θ(X_{D⋆}^θ)) (D' - D⋆) + O(ε²)` with a
  constant independent of `θ`;
* continuity in `θ` of the trajectories, of the adjoints and of the integrand of `ψ`, so that the
  integrand is jointly measurable and Fubini's theorem turns the averaged first-order term into
  `∫₀ᵀ ψ (D' - D⋆)`.

The continuity on `[0, T]` of a solution given by its integral equation is reproved here because
`Domains.Biology.CancerGenomics.EnsembleOptimalControl` keeps its version private.

## Main results

* `WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted.ae_minimum_of_isMinOn_ensembleCost`
  — the bang-bang structure of optimal doses (Remark 4).

## References

* A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
  managing drug resistance in cancer therapies", arXiv:2503.08927v3 (2026), Section 2:
  Theorem 2.2, Remark 4, Proposition 2.5 and Corollary 2.6,
  <https://doi.org/10.48550/arXiv.2503.08927>. Published as Bull. Math. Biol. 88 (2026), 92,
  <https://doi.org/10.1007/s11538-026-01661-z>.
-/

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.EnsembleOptimalControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

section Helpers

variable {n : ℕ}

/-! ### Algebra of the vector field -/

/-- The coefficient `rᵢ (1 - 2 dᴵᵢ d / D_max)` of the logistic term. -/
private noncomputable def alpha (Dmax : ℝ) (p : Params n) (d : ℝ) (i : Fin n) : ℝ :=
  p.r i * (1 - 2 * p.dI i / Dmax * d)

/-- The switching coefficient `Aᵢⱼ + Aᴵᵢⱼ d / D_max`. -/
private noncomputable def coef (Dmax : ℝ) (p : Params n) (d : ℝ) (i j : Fin n) : ℝ :=
  p.A i j + p.AI i j / Dmax * d

private theorem field_eq (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    field Dmax p x d i = alpha Dmax p d i * (1 - total x / p.K) * x i - p.dT i * x i +
      ∑ j, coef Dmax p d i j * x j := by
  rw [field_apply]
  simp only [alpha, coef]
  ring

private theorem total_add (x y : Fin n → ℝ) : total (x + y) = total x + total y := by
  simp only [total, Pi.add_apply, Finset.sum_add_distrib]

private theorem total_sub (x y : Fin n → ℝ) : total (x - y) = total x - total y := by
  simp only [total, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem total_smul (c : ℝ) (x : Fin n → ℝ) : total (c • x) = c * total x := by
  simp only [total, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem abs_total_le (x : Fin n → ℝ) : |total x| ≤ n * ‖x‖ := by
  calc |total x| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
    _ = n * ‖x‖ := by simp

private theorem abs_sum_mul_le (u v : Fin n → ℝ) : |∑ i, u i * v i| ≤ n * (‖u‖ * ‖v‖) := by
  calc |∑ i, u i * v i| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _)
          (norm_nonneg _)
    _ = n * (‖u‖ * ‖v‖) := by simp

/-- The explicit derivative `∂ₓF(x, d) v` of the controlled field. -/
private noncomputable def linF (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ)
    (v : Fin n → ℝ) : Fin n → ℝ := fun i =>
  alpha Dmax p d i * ((1 - total x / p.K) * v i - total v * x i / p.K) - p.dT i * v i +
    ∑ j, coef Dmax p d i j * v j

/-- The explicit derivative as a continuous linear map. -/
private noncomputable def dF (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := linF Dmax p x d
      map_add' := fun u v => by
        funext i
        simp only [linF, total_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v => by
        funext i
        have h : ∑ j, coef Dmax p d i j * (c * v j) = c * ∑ j, coef Dmax p d i j * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp only [linF, total_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [h]
        ring }

private theorem dF_apply (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) (v : Fin n → ℝ) :
    dF Dmax p x d v = linF Dmax p x d v := rfl

private theorem field_add_sub (Dmax : ℝ) (p : Params n) (x h : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    field Dmax p (x + h) d i - field Dmax p x d i - linF Dmax p x d h i =
      -(alpha Dmax p d i * total h * h i / p.K) := by
  have hs : ∑ j, coef Dmax p d i j * (x + h) j =
      ∑ j, coef Dmax p d i j * x j + ∑ j, coef Dmax p d i j * h j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  rw [field_eq, field_eq, hs, total_add]
  simp only [linF, Pi.add_apply]
  ring

private theorem norm_field_add_sub_le (Dmax : ℝ) (p : Params n) (x h : Fin n → ℝ) (d : ℝ) :
    ‖field Dmax p (x + h) d - field Dmax p x d - dF Dmax p x d h‖ ≤
      (∑ k, |alpha Dmax p d k|) * n / |p.K| * ‖h‖ * ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hi : (field Dmax p (x + h) d - field Dmax p x d - dF Dmax p x d h) i =
      -(alpha Dmax p d i * total h * h i / p.K) := by
    rw [← field_add_sub]
    rfl
  have h1 : |alpha Dmax p d i| ≤ ∑ k, |alpha Dmax p d k| :=
    Finset.single_le_sum (f := fun k => |alpha Dmax p d k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h3 : |h i| ≤ ‖h‖ := norm_le_pi_norm h i
  rw [hi, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_mul]
  calc |alpha Dmax p d i| * |total h| * |h i| / |p.K| ≤
        (∑ k, |alpha Dmax p d k|) * (n * ‖h‖) * ‖h‖ / |p.K| := by
        gcongr
        exact abs_total_le h
    _ = (∑ k, |alpha Dmax p d k|) * n / |p.K| * ‖h‖ * ‖h‖ := by ring

private theorem hasFDerivAt_field (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) :
    HasFDerivAt (fun y => field Dmax p y d) (dF Dmax p x d) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set C := (∑ k, |alpha Dmax p d k|) * n / |p.K| with hC
  have hC0 : 0 ≤ C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (show 0 < c / (C + 1) by positivity)]
    with h hh
  rw [mem_ball_zero_iff] at hh
  have hb := norm_field_add_sub_le Dmax p x h d
  rw [← hC] at hb
  have h2 : C * ‖h‖ ≤ c := by
    have : (C + 1) * ‖h‖ ≤ c := by
      have := mul_lt_mul_of_pos_left hh (show 0 < C + 1 by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      exact this.le
    nlinarith [norm_nonneg h]
  calc _ ≤ C * ‖h‖ * ‖h‖ := hb
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

private theorem fderiv_field (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) :
    fderiv ℝ (fun y => field Dmax p y d) x = dF Dmax p x d :=
  (hasFDerivAt_field Dmax p x d).fderiv

/-- Pairing the adjoint right-hand side with a vector. -/
private theorem sum_adjointRHS_mul (Dmax : ℝ) (p : Params n) (ℓ : ℝ → ℝ) (x : Fin n → ℝ)
    (d : ℝ) (g v : Fin n → ℝ) :
    ∑ j, adjointRHS Dmax p ℓ x d g j * v j =
      deriv ℓ (total x) * total v + ∑ i, g i * linF Dmax p x d v i := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ i, linF Dmax p x d v i = ∑ j, v j * linF Dmax p x d (Pi.single j 1) i := by
    intro i
    have := congrArg (fun w => w i) (congrArg (dF Dmax p x d) hv)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa only [dF_apply] using this
  simp only [adjointRHS, fderiv_field, dF_apply, add_mul, Finset.sum_add_distrib, total,
    Finset.mul_sum, Finset.sum_mul, hlin]
  rw [Finset.sum_comm (f := fun j i => g i * linF Dmax p x d (Pi.single j 1) i * v j)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem field_sub_dose (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d d' : ℝ) :
    field Dmax p x d' - field Dmax p x d = (d' - d) • controlField Dmax p x := by
  simp only [field, sub_smul]
  abel

private theorem field_zero (Dmax : ℝ) (p : Params n) (d : ℝ) : field Dmax p 0 d = 0 := by
  funext i
  rw [field_eq]
  simp [total]

/-! ### Uniform bounds on the vector field -/

/-- A uniform bound `ρ` on the rates and switching entries, with `K ≥ K_min`. -/
private def PB (ρ Kmin : ℝ) (p : Params n) : Prop :=
  0 ≤ ρ ∧ (∀ i, |p.r i| ≤ ρ ∧ |p.dI i| ≤ ρ ∧ |p.dT i| ≤ ρ) ∧
    (∀ i j, |p.A i j| ≤ ρ ∧ |p.AI i j| ≤ ρ) ∧ Kmin ≤ p.K

/-- The size of the rates and switching entries of a parameter vector. -/
private noncomputable def pnorm (p : Params n) : ℝ :=
  ∑ i, (|p.r i| + |p.dI i| + |p.dT i|) + ∑ i, ∑ j, (|p.A i j| + |p.AI i j|)

private theorem pB_of_pnorm_le {ρ Kmin : ℝ} {p : Params n} (hρ : pnorm p ≤ ρ)
    (hK : Kmin ≤ p.K) : PB ρ Kmin p := by
  have h1 : ∀ i, |p.r i| + |p.dI i| + |p.dT i| ≤ ρ := fun i => by
    refine le_trans ?_ hρ
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by positivity))
    exact Finset.single_le_sum (f := fun i => |p.r i| + |p.dI i| + |p.dT i|)
      (fun i _ => by positivity) (Finset.mem_univ i)
  have h2 : ∀ i j, |p.A i j| + |p.AI i j| ≤ ρ := fun i j => by
    refine le_trans ?_ hρ
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (|p.A i j| + |p.AI i j|))
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => |p.A i j| + |p.AI i j|)
      (fun j _ => by positivity) (Finset.mem_univ j)
  have h0 : 0 ≤ pnorm p := add_nonneg (Finset.sum_nonneg fun i _ => by positivity)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)
  refine ⟨h0.trans hρ, fun i => ⟨?_, ?_, ?_⟩, fun i j => ⟨?_, ?_⟩, hK⟩
  · linarith [h1 i, abs_nonneg (p.dI i), abs_nonneg (p.dT i)]
  · linarith [h1 i, abs_nonneg (p.r i), abs_nonneg (p.dT i)]
  · linarith [h1 i, abs_nonneg (p.dI i), abs_nonneg (p.r i)]
  · linarith [h2 i j, abs_nonneg (p.AI i j)]
  · linarith [h2 i j, abs_nonneg (p.A i j)]

section Bounds

variable {ρ Kmin Dmax R : ℝ} {p : Params n}

private theorem abs_alpha_le (hρ : PB ρ Kmin p) (hDmax : 0 < Dmax) {d : ℝ}
    (hd : d ∈ Icc 0 Dmax) (i : Fin n) : |alpha Dmax p d i| ≤ ρ * (1 + 2 * ρ) := by
  have hq0 : 0 ≤ d / Dmax := div_nonneg hd.1 hDmax.le
  have hq1 : d / Dmax ≤ 1 := div_le_one_of_le₀ hd.2 hDmax.le
  have h : |1 - 2 * p.dI i / Dmax * d| ≤ 1 + 2 * ρ := by
    rw [show 2 * p.dI i / Dmax * d = 2 * p.dI i * (d / Dmax) by ring]
    calc |1 - 2 * p.dI i * (d / Dmax)| ≤ |1| + |2 * p.dI i * (d / Dmax)| := abs_sub _ _
      _ = 1 + 2 * |p.dI i| * (d / Dmax) := by
        rw [abs_one, abs_mul, abs_mul, abs_two, abs_of_nonneg hq0]
      _ ≤ 1 + 2 * ρ * 1 := by nlinarith [(hρ.2.1 i).2.1, hρ.1, abs_nonneg (p.dI i)]
      _ = 1 + 2 * ρ := by ring
  rw [alpha, abs_mul]
  exact mul_le_mul (hρ.2.1 i).1 h (abs_nonneg _) hρ.1

private theorem abs_coef_le (hρ : PB ρ Kmin p) (hDmax : 0 < Dmax) {d : ℝ}
    (hd : d ∈ Icc 0 Dmax) (i j : Fin n) : |coef Dmax p d i j| ≤ 2 * ρ := by
  have hq0 : 0 ≤ d / Dmax := div_nonneg hd.1 hDmax.le
  have hq1 : d / Dmax ≤ 1 := div_le_one_of_le₀ hd.2 hDmax.le
  rw [coef, show p.AI i j / Dmax * d = p.AI i j * (d / Dmax) by ring]
  calc |p.A i j + p.AI i j * (d / Dmax)| ≤ |p.A i j| + |p.AI i j * (d / Dmax)| := abs_add_le _ _
    _ = |p.A i j| + |p.AI i j| * (d / Dmax) := by rw [abs_mul, abs_of_nonneg hq0]
    _ ≤ ρ + ρ * 1 := by
      nlinarith [(hρ.2.2.1 i j).1, (hρ.2.2.1 i j).2, hρ.1, abs_nonneg (p.AI i j)]
    _ = 2 * ρ := by ring

/-- The operator bound of the derivative on the ball of radius `R`. -/
private noncomputable def cLin (ρ Kmin R : ℝ) (n : ℕ) : ℝ :=
  ρ * (1 + 2 * ρ) * (1 + 2 * n * R / Kmin) + ρ + n * (2 * ρ)

/-- The constant of the quadratic remainder. -/
private noncomputable def cQuad (ρ Kmin : ℝ) (n : ℕ) : ℝ := n * (ρ * (1 + 2 * ρ)) * n / Kmin

private theorem norm_linF_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) {d : ℝ}
    (hd : d ∈ Icc 0 Dmax) {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) (v : Fin n → ℝ) :
    ‖linF Dmax p x d v‖ ≤ cLin ρ Kmin R n * ‖v‖ := by
  have hK : 0 < p.K := hKmin.trans_le hρ.2.2.2
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have hc0 : 0 ≤ cLin ρ Kmin R n := by have := hρ.1; unfold cLin; positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hv := norm_le_pi_norm v i
  have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs] at hv ⊢
  have h1 : |1 - total x / p.K| ≤ 1 + n * R / Kmin := by
    calc |1 - total x / p.K| ≤ |1| + |total x / p.K| := abs_sub _ _
      _ = 1 + |total x| / p.K := by rw [abs_one, abs_div, abs_of_pos hK]
      _ ≤ 1 + n * R / Kmin := by
        gcongr
        · exact (abs_total_le x).trans (by gcongr)
        · exact hρ.2.2.2
  have h2 : |total v * x i / p.K| ≤ n * ‖v‖ * R / Kmin := by
    rw [abs_div, abs_mul, abs_of_pos hK]
    gcongr
    · exact abs_total_le v
    · exact hρ.2.2.2
  have e1 : |(1 - total x / p.K) * v i - total v * x i / p.K| ≤ (1 + 2 * n * R / Kmin) * ‖v‖ := by
    calc _ ≤ |(1 - total x / p.K) * v i| + |total v * x i / p.K| := abs_sub _ _
      _ ≤ (1 + n * R / Kmin) * ‖v‖ + n * ‖v‖ * R / Kmin := by
        rw [abs_mul]
        gcongr
      _ = (1 + 2 * n * R / Kmin) * ‖v‖ := by ring
  have e2 : |∑ j, coef Dmax p d i j * v j| ≤ n * (2 * ρ) * ‖v‖ := by
    calc _ ≤ ∑ j, |coef Dmax p d i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, 2 * ρ * ‖v‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_coef_le hρ hDmax hd i j) (norm_le_pi_norm v j) (abs_nonneg _)
            (by linarith [hρ.1])
      _ = n * (2 * ρ) * ‖v‖ := by simp; ring
  have e3 : |alpha Dmax p d i * ((1 - total x / p.K) * v i - total v * x i / p.K)| ≤
      ρ * (1 + 2 * ρ) * ((1 + 2 * n * R / Kmin) * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul (abs_alpha_le hρ hDmax hd i) e1 (abs_nonneg _) (by have := hρ.1; positivity)
  have e4 : |p.dT i * v i| ≤ ρ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (hρ.2.1 i).2.2 hv (abs_nonneg _) hρ.1
  simp only [linF]
  calc _ ≤ |alpha Dmax p d i * ((1 - total x / p.K) * v i - total v * x i / p.K) -
        p.dT i * v i| + |∑ j, coef Dmax p d i j * v j| := abs_add_le _ _
    _ ≤ |alpha Dmax p d i * ((1 - total x / p.K) * v i - total v * x i / p.K)| +
        |p.dT i * v i| + |∑ j, coef Dmax p d i j * v j| := by gcongr; exact abs_sub _ _
    _ ≤ ρ * (1 + 2 * ρ) * ((1 + 2 * n * R / Kmin) * ‖v‖) + ρ * ‖v‖ + n * (2 * ρ) * ‖v‖ := by
        gcongr
    _ = cLin ρ Kmin R n * ‖v‖ := by unfold cLin; ring

private theorem norm_quad_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) {d : ℝ}
    (hd : d ∈ Icc 0 Dmax) (x h : Fin n → ℝ) :
    ‖field Dmax p (x + h) d - field Dmax p x d - dF Dmax p x d h‖ ≤
      cQuad ρ Kmin n * ‖h‖ * ‖h‖ := by
  have hK : 0 < p.K := hKmin.trans_le hρ.2.2.2
  refine (norm_field_add_sub_le Dmax p x h d).trans ?_
  have hs : ∑ k, |alpha Dmax p d k| ≤ n * (ρ * (1 + 2 * ρ)) := by
    calc _ ≤ ∑ _k : Fin n, ρ * (1 + 2 * ρ) :=
          Finset.sum_le_sum fun k _ => abs_alpha_le hρ hDmax hd k
      _ = _ := by simp
  rw [abs_of_pos hK]
  unfold cQuad
  gcongr
  · have := hρ.1; positivity
  · exact hρ.2.2.2

/-- The Lipschitz constant of the field on the ball of radius `R`. -/
private noncomputable def cLip (ρ Kmin R : ℝ) (n : ℕ) : ℝ :=
  cLin ρ Kmin R n + 2 * R * cQuad ρ Kmin n

private theorem norm_field_sub_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin) (hDmax : 0 < Dmax)
    {d : ℝ} (hd : d ∈ Icc 0 Dmax) {x y : Fin n → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖field Dmax p y d - field Dmax p x d‖ ≤ cLip ρ Kmin R n * ‖y - x‖ := by
  have hq := norm_quad_le hρ hKmin hDmax hd x (y - x)
  rw [add_sub_cancel] at hq
  have hl := norm_linF_le hρ hKmin hDmax hd hx (y - x)
  rw [← dF_apply] at hl
  have hyx : ‖y - x‖ ≤ 2 * R := (norm_sub_le y x).trans (by linarith)
  have hc0 : 0 ≤ cQuad ρ Kmin n := by have := hρ.1; unfold cQuad; positivity
  calc ‖field Dmax p y d - field Dmax p x d‖ ≤
        ‖dF Dmax p x d (y - x)‖ + ‖field Dmax p y d - field Dmax p x d - dF Dmax p x d (y - x)‖ :=
        norm_le_insert' _ _
    _ ≤ cLin ρ Kmin R n * ‖y - x‖ + cQuad ρ Kmin n * ‖y - x‖ * ‖y - x‖ := add_le_add hl hq
    _ ≤ cLin ρ Kmin R n * ‖y - x‖ + cQuad ρ Kmin n * (2 * R) * ‖y - x‖ := by gcongr
    _ = cLip ρ Kmin R n * ‖y - x‖ := by unfold cLip; ring

private theorem norm_field_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin) (hDmax : 0 < Dmax)
    {d : ℝ} (hd : d ∈ Icc 0 Dmax) {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) :
    ‖field Dmax p x d‖ ≤ cLip ρ Kmin R n * R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have h := norm_field_sub_le hρ hKmin hDmax hd (x := 0) (y := x) (by simpa using hR) hx
  rw [field_zero, sub_zero, sub_zero] at h
  have hc : 0 ≤ cLip ρ Kmin R n := by
    have := hρ.1; unfold cLip cLin cQuad; positivity
  exact h.trans (mul_le_mul_of_nonneg_left hx hc)

private theorem controlField_eq (hDmax : 0 < Dmax) (x : Fin n → ℝ) :
    controlField Dmax p x = Dmax⁻¹ • (field Dmax p x Dmax - field Dmax p x 0) := by
  rw [field_sub_dose, sub_zero, smul_smul, inv_mul_cancel₀ hDmax.ne', one_smul]

private theorem norm_controlField_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin) (hDmax : 0 < Dmax)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) :
    ‖controlField Dmax p x‖ ≤ 2 * (cLip ρ Kmin R n * R) / Dmax := by
  rw [controlField_eq hDmax, norm_smul, norm_inv, Real.norm_of_nonneg hDmax.le]
  have h1 := norm_field_le hρ hKmin hDmax ⟨hDmax.le, le_rfl⟩ hx
  have h2 := norm_field_le hρ hKmin hDmax ⟨le_rfl, hDmax.le⟩ hx
  have := norm_sub_le (field Dmax p x Dmax) (field Dmax p x 0)
  rw [inv_mul_eq_div]
  gcongr
  linarith

private theorem norm_controlField_sub_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin)
    (hDmax : 0 < Dmax) {x y : Fin n → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖controlField Dmax p y - controlField Dmax p x‖ ≤ 2 * cLip ρ Kmin R n / Dmax * ‖y - x‖ := by
  rw [controlField_eq hDmax, controlField_eq hDmax, ← smul_sub, norm_smul, norm_inv,
    Real.norm_of_nonneg hDmax.le]
  have h1 := norm_field_sub_le hρ hKmin hDmax ⟨hDmax.le, le_rfl⟩ hx hy
  have h2 := norm_field_sub_le hρ hKmin hDmax ⟨le_rfl, hDmax.le⟩ hx hy
  have : ‖field Dmax p y Dmax - field Dmax p y 0 - (field Dmax p x Dmax - field Dmax p x 0)‖ ≤
      ‖field Dmax p y Dmax - field Dmax p x Dmax‖ + ‖field Dmax p y 0 - field Dmax p x 0‖ := by
    rw [show field Dmax p y Dmax - field Dmax p y 0 - (field Dmax p x Dmax - field Dmax p x 0) =
      (field Dmax p y Dmax - field Dmax p x Dmax) - (field Dmax p y 0 - field Dmax p x 0) by abel]
    exact norm_sub_le _ _
  calc Dmax⁻¹ * ‖_‖ ≤ Dmax⁻¹ * (2 * cLip ρ Kmin R n * ‖y - x‖) := by gcongr; linarith
    _ = 2 * cLip ρ Kmin R n / Dmax * ‖y - x‖ := by field_simp

private theorem abs_linF_sub_le (hρ : PB ρ Kmin p) (hKmin : 0 < Kmin) (hDmax : 0 < Dmax)
    {d : ℝ} (hd : d ∈ Icc 0 Dmax) (x y v : Fin n → ℝ) (i : Fin n) :
    |linF Dmax p x d v i - linF Dmax p y d v i| ≤
      2 * (ρ * (1 + 2 * ρ)) * n / Kmin * ‖x - y‖ * ‖v‖ := by
  have hK : 0 < p.K := hKmin.trans_le hρ.2.2.2
  have he : linF Dmax p x d v i - linF Dmax p y d v i =
      alpha Dmax p d i * (-(total (x - y) * v i / p.K) - total v * (x - y) i / p.K) := by
    simp only [linF, total_sub, Pi.sub_apply]
    ring
  have hv := norm_le_pi_norm v i
  have hxy := norm_le_pi_norm (x - y) i
  rw [Real.norm_eq_abs] at hv hxy
  have e1 : |-(total (x - y) * v i / p.K) - total v * (x - y) i / p.K| ≤
      2 * n * ‖x - y‖ * ‖v‖ / Kmin := by
    calc _ ≤ |-(total (x - y) * v i / p.K)| + |total v * (x - y) i / p.K| := abs_sub _ _
      _ = |total (x - y)| * |v i| / p.K + |total v| * |(x - y) i| / p.K := by
        rw [abs_neg, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hK]
      _ ≤ n * ‖x - y‖ * ‖v‖ / Kmin + n * ‖v‖ * ‖x - y‖ / Kmin := by
        gcongr
        · exact abs_total_le _
        · exact hρ.2.2.2
        · exact abs_total_le _
        · exact hρ.2.2.2
      _ = 2 * n * ‖x - y‖ * ‖v‖ / Kmin := by ring
  rw [he, abs_mul]
  calc _ ≤ ρ * (1 + 2 * ρ) * (2 * n * ‖x - y‖ * ‖v‖ / Kmin) :=
        mul_le_mul (abs_alpha_le hρ hDmax hd i) e1 (abs_nonneg _) (by have := hρ.1; positivity)
    _ = _ := by ring

end Bounds

/-! ### Gronwall estimates -/

private theorem intervalIntegrable_of_mem {f : ℝ → ℝ} {T s : ℝ} (hf : IntegrableOn f (Icc 0 T))
    (hs : s ∈ Icc 0 T) : IntervalIntegrable f volume 0 s :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (hf.mono_set (Icc_subset_Icc le_rfl hs.2))

private theorem gronwall_vec {Y w : ℝ → Fin n → ℝ} {T a b K : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hY : ContinuousOn Y (Icc 0 T)) (hw : ∀ i, IntegrableOn (fun s => w s i) (Icc 0 T))
    (hYw : ∀ t ∈ Icc 0 T, ∀ i, Y t i = Y 0 i + ∫ s in (0 : ℝ)..t, w s i)
    (hY0 : ‖Y 0‖ ≤ a) (hwb : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ b + K * ‖Y s‖) :
    ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ (a + b * T) * Real.exp (K * T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have ha : 0 ≤ a := (norm_nonneg _).trans hY0
  have hu : IntegrableOn (fun s => ‖Y s‖) (Icc 0 T) := hY.norm.integrableOn_Icc
  have key := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (u := fun s => ‖Y s‖)
    (a := a + b * T) hK hu (fun s _ => norm_nonneg _) ?_ t ht
  · calc ‖Y t‖ ≤ (a + b * T) * Real.exp (K * t) := key
      _ ≤ (a + b * T) * Real.exp (K * T) := by gcongr; exact ht.2
  · intro s hs
    have hint0 : 0 ≤ ∫ r in (0 : ℝ)..s, ‖Y r‖ :=
      intervalIntegral.integral_nonneg hs.1 fun r _ => norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hui := intervalIntegrable_of_mem hu hs
    have hwi := intervalIntegrable_of_mem (hw i) hs
    have hbi : IntervalIntegrable (fun r => b + K * ‖Y r‖) volume 0 s :=
      intervalIntegrable_const.add (hui.const_mul K)
    have h1 : |∫ r in (0 : ℝ)..s, w r i| ≤ ∫ r in (0 : ℝ)..s, (b + K * ‖Y r‖) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 hwi.abs hbi fun r hr => ?_)
      have := norm_le_pi_norm (w r) i
      rw [Real.norm_eq_abs] at this
      exact this.trans (hwb r ⟨hr.1, hr.2.trans hs.2⟩)
    have h2 : ∫ r in (0 : ℝ)..s, (b + K * ‖Y r‖) = b * s + K * ∫ r in (0 : ℝ)..s, ‖Y r‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hui.const_mul K),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    have h3 : |Y 0 i| ≤ a := by
      have := norm_le_pi_norm (Y 0) i
      rw [Real.norm_eq_abs] at this
      exact this.trans hY0
    rw [Real.norm_eq_abs, hYw s hs i]
    have hbs : b * s ≤ b * T := mul_le_mul_of_nonneg_left hs.2 hb
    calc _ ≤ |Y 0 i| + |∫ r in (0 : ℝ)..s, w r i| := abs_add_le _ _
      _ ≤ a + (b * s + K * ∫ r in (0 : ℝ)..s, ‖Y r‖) := by rw [← h2]; gcongr
      _ ≤ a + b * T + K * ∫ r in (0 : ℝ)..s, ‖Y r‖ := by linarith

private theorem gronwall_back {g a : ℝ → Fin n → ℝ} {T b K : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hg : ContinuousOn g (Icc 0 T)) (ha : ∀ j, IntegrableOn (fun s => a s j) (Icc 0 T))
    (hga : ∀ t ∈ Icc 0 T, ∀ j, g t j = ∫ s in t..T, a s j)
    (hab : ∀ s ∈ Icc 0 T, ‖a s‖ ≤ b + K * ‖g s‖) :
    ∀ t ∈ Icc 0 T, ‖g t‖ ≤ b * T * Real.exp (K * T) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hmaps : MapsTo (fun u => T - u) (Icc 0 T) (Icc 0 T) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hgT : g T = 0 := funext fun j => by
    rw [hga T ⟨hT, le_rfl⟩ j, intervalIntegral.integral_same]
    rfl
  have key := gronwall_vec (Y := fun u => g (T - u)) (w := fun u => a (T - u)) (a := 0) (T := T)
    hK hb (hg.comp (continuous_const.sub continuous_id).continuousOn hmaps) ?_ ?_ ?_ ?_ (T - t)
    (hmaps ht)
  · simpa using key
  · intro j
    have h1 : IntervalIntegrable (fun s => a s j) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (ha j)
    have h2 := h1.comp_sub_left T
    rw [sub_zero, sub_self] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp h2.symm
  · intro u hu j
    rw [sub_zero, hgT, hga (T - u) (hmaps hu) j,
      intervalIntegral.integral_comp_sub_left (fun s => a s j) T, sub_zero]
    simp
  · simp [hgT]
  · intro s hs
    exact hab (T - s) (hmaps hs)

/-! ### Existence of trajectories -/

/-- Carathéodory existence for a globally Lipschitz, bounded right-hand side measurable in time,
via Banach's fixed point theorem for the rescaled Picard map `Z ↦ e^{-λt} (x₀ + ∫₀ᵗ f(e^{λs} Z))`.
-/
private theorem exists_sol_of_lipschitz {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {L M T : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hlip : ∀ s x y, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hM : ∀ s x, ‖f s x‖ ≤ M) (hmeas : ∀ x, Measurable fun s => f s x) (x₀ : Fin n → ℝ) :
    ∃ X : ℝ → Fin n → ℝ, Continuous X ∧
      (∀ i a b, IntervalIntegrable (fun s => f s (X s) i) volume a b) ∧
      ∀ t ∈ Icc 0 T, ∀ i, X t i = x₀ i + ∫ s in (0 : ℝ)..t, f s (X s) i := by
  have hcont : ∀ s, Continuous (f s) := fun s =>
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]
      exact hlip s x y).continuous
  have hjm : Measurable fun q : (Fin n → ℝ) × ℝ => f q.2 q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun x s => f s x) hcont hmeas
  have hint : ∀ Z : ℝ → Fin n → ℝ, Continuous Z → ∀ i a b,
      IntervalIntegrable (fun s => f s (Z s) i) volume a b := by
    intro Z hZ i a b
    refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const ?_ ?_
    · exact ((measurable_pi_apply i).comp
        (hjm.comp (hZ.measurable.prodMk measurable_id))).aestronglyMeasurable
    · refine ae_of_all _ fun s => ?_
      exact (norm_le_pi_norm (f s (Z s)) i).trans (hM s (Z s))
  set lam : ℝ := 2 * L + 1 with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨ext, hext_def⟩ : ∃ ext : C(Icc (0 : ℝ) T, Fin n → ℝ) → ℝ → Fin n → ℝ,
      ∀ Z s, ext Z s = Real.exp (lam * s) • Z (projIcc 0 T hT s) := ⟨_, fun _ _ => rfl⟩
  have hext : ∀ Z, Continuous (ext Z) := fun Z => by
    simp only [funext (hext_def Z)]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (Z.continuous.comp continuous_projIcc)
  obtain ⟨Ψ, hΨ_def⟩ : ∃ Ψ : C(Icc (0 : ℝ) T, Fin n → ℝ) → C(Icc (0 : ℝ) T, Fin n → ℝ),
      ∀ Z t i, Ψ Z t i =
        Real.exp (-(lam * t)) * (x₀ i + ∫ s in (0 : ℝ)..t, f s (ext Z s) i) :=
    ⟨fun Z => ⟨fun t i => Real.exp (-(lam * t)) * (x₀ i + ∫ s in (0 : ℝ)..t, f s (ext Z s) i),
      continuous_pi fun i =>
        (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).mul
          (continuous_const.add ((intervalIntegral.continuous_primitive
            (hint _ (hext Z) i) 0).comp continuous_subtype_val))⟩, fun _ _ _ => rfl⟩
  have hΨ : ∀ Z₁ Z₂, dist (Ψ Z₁) (Ψ Z₂) ≤ 2⁻¹ * dist Z₁ Z₂ := by
    intro Z₁ Z₂
    set δ := dist Z₁ Z₂
    have hδ : 0 ≤ δ := dist_nonneg
    refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have ht := t.2
    have hdiff : (Ψ Z₁ t - Ψ Z₂ t) i = Real.exp (-(lam * t)) *
        ∫ s in (0 : ℝ)..t, (f s (ext Z₁ s) i - f s (ext Z₂ s) i) := by
      rw [Pi.sub_apply, hΨ_def, hΨ_def,
        intervalIntegral.integral_sub (hint _ (hext Z₁) i 0 t) (hint _ (hext Z₂) i 0 t)]
      ring
    have hpt : ∀ s, ‖f s (ext Z₁ s) i - f s (ext Z₂ s) i‖ ≤ L * δ * Real.exp (lam * s) := by
      intro s
      have h1 := norm_le_pi_norm (f s (ext Z₁ s) - f s (ext Z₂ s)) i
      rw [Pi.sub_apply] at h1
      have h2 : ‖ext Z₁ s - ext Z₂ s‖ ≤ Real.exp (lam * s) * δ := by
        rw [hext_def, hext_def, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      calc _ ≤ ‖f s (ext Z₁ s) - f s (ext Z₂ s)‖ := h1
        _ ≤ L * ‖ext Z₁ s - ext Z₂ s‖ := hlip s _ _
        _ ≤ L * (Real.exp (lam * s) * δ) := by gcongr
        _ = L * δ * Real.exp (lam * s) := by ring
    have hexp : ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
      rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hlam0.ne', integral_exp,
        mul_zero, Real.exp_zero, smul_eq_mul]
      field_simp
    have hI : ‖∫ s in (0 : ℝ)..t, (f s (ext Z₁ s) i - f s (ext Z₂ s) i)‖ ≤
        L * δ * ((Real.exp (lam * t) - 1) / lam) := by
      rw [← hexp, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s _ => hpt s)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
          0 t).const_mul (L * δ))
    have hE : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-(lam * t))
    rw [hdiff, norm_mul, Real.norm_of_nonneg hpos.le]
    calc Real.exp (-(lam * t)) * ‖_‖ ≤
          Real.exp (-(lam * t)) * (L * δ * ((Real.exp (lam * t) - 1) / lam)) := by gcongr
      _ = L * δ * (Real.exp (-(lam * t)) * Real.exp (lam * t) - Real.exp (-(lam * t))) / lam := by
          ring
      _ = L * δ * (1 - Real.exp (-(lam * t))) / lam := by rw [hE]
      _ ≤ L * δ * 1 / lam := by gcongr; linarith
      _ ≤ 2⁻¹ * δ := by
          rw [div_le_iff₀ hlam0]
          nlinarith
  have hC : ContractingWith 2⁻¹ Ψ := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun Z₁ Z₂ => ?_⟩
    rw [NNReal.coe_inv, NNReal.coe_ofNat]
    exact hΨ Z₁ Z₂
  have : Nonempty C(Icc (0 : ℝ) T, Fin n → ℝ) := ⟨ContinuousMap.const _ 0⟩
  set Zs := ContractingWith.fixedPoint Ψ hC
  have hfix : Ψ Zs = Zs := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨ext Zs, hext Zs, hint _ (hext Zs), fun t ht i => ?_⟩
  have h1 : Zs ⟨t, ht⟩ i =
      Real.exp (-(lam * t)) * (x₀ i + ∫ s in (0 : ℝ)..t, f s (ext Zs s) i) := by
    have h := hΨ_def Zs ⟨t, ht⟩ i
    rw [hfix] at h
    exact h
  rw [hext_def, Pi.smul_apply, smul_eq_mul, projIcc_of_mem hT ht, h1, ← mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Clamping a state coordinatewise to `[-R, R]`. -/
private def clampR (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (min (x i) R) (-R)

private theorem norm_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) : ‖clampR R x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).mpr fun i => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private theorem clampR_of_norm_le {R : ℝ} {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) : clampR R x = x := by
  funext i
  have := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs, abs_le] at this
  simp only [clampR, min_eq_left this.2, max_eq_left this.1]

private theorem norm_clampR_sub_le (R : ℝ) (x y : Fin n → ℝ) :
    ‖clampR R x - clampR R y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs, Pi.sub_apply]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have := norm_le_pi_norm (x - y) i
    rwa [Real.norm_eq_abs, Pi.sub_apply] at this

/-- Solutions only see the dose up to almost-everywhere equality on `[0, T]`. -/
private theorem isSolution_congr {Dmax T : ℝ} {p : Params n} {D D' : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (h : IsSolution Dmax p T D x₀ X)
    (hDD : D =ᵐ[volume.restrict (Icc 0 T)] D') : IsSolution Dmax p T D' x₀ X := by
  have hae : ∀ᵐ s, s ∈ Icc 0 T → D s = D' s := (ae_restrict_iff' measurableSet_Icc).mp hDD
  intro i
  refine ⟨(h i).1.congr_fun_ae ?_, fun t ht => ?_⟩
  · filter_upwards [hDD] with s hs
    rw [hs]
  · rw [(h i).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hs'
    rw [uIoc_of_le ht.1] at hs'
    rw [hs ⟨hs'.1.le, hs'.2.trans ht.2⟩]

/-- A measurable version of an admissible dose with values in `[0, D_max]` everywhere. -/
private theorem exists_measurable_dose {T Dmax : ℝ} (hDmax : 0 ≤ Dmax) {D : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) : ∃ Dc : ℝ → ℝ, Measurable Dc ∧
      (∀ s, Dc s ∈ Icc 0 Dmax) ∧ D =ᵐ[volume.restrict (Icc 0 T)] Dc := by
  refine ⟨fun s => clip Dmax (hD.1.aestronglyMeasurable.mk D s),
    ((hD.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable).min measurable_const).max
      measurable_const, fun s => ⟨le_max_right _ _, max_le (min_le_right _ _) hDmax⟩, ?_⟩
  filter_upwards [hD.1.aestronglyMeasurable.ae_eq_mk, hD.2] with s hs hb
  rw [← hs, clip, min_eq_left hb.2, max_eq_left hb.1]

private theorem norm_le_of_mem_stateSet {p : Params n} (hK : 0 ≤ p.K) {x : Fin n → ℝ}
    (hx : x ∈ stateSet p) : ‖x‖ ≤ p.K :=
  (pi_norm_le_iff_of_nonneg hK).mpr fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

/-- Every admissible dose has a Carathéodory trajectory from the initial state. -/
private theorem exists_isSolution {Kmin Kmax Dmax T : ℝ} {p : Params n} (hKmin : 0 < Kmin)
    (hp : p.IsAdmissible Kmin Kmax) (hDmax : 0 < Dmax) (hT : 0 ≤ T) {D : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) : ∃ X, IsSolution Dmax p T D (initialState p) X := by
  have hx0 : initialState p ∈ stateSet p := initialState_mem_stateSet hp
  obtain ⟨-, -, hdT, hA, hAI, -, -, hKI, -⟩ := hp
  have hK : 0 < p.K := hKmin.trans_le hKI.1
  set R := Kmax + 1 with hRdef
  have hR : 0 ≤ R := by linarith [hKI.1, hKI.2]
  have hρ : PB (pnorm p) Kmin p := pB_of_pnorm_le le_rfl hKI.1
  obtain ⟨Dc, hDcm, hDcb, hDcD⟩ := exists_measurable_dose hDmax.le hD
  set L := cLip (pnorm p) Kmin R n with hLdef
  have hL0 : 0 ≤ L := by have := hρ.1; rw [hLdef]; unfold cLip cLin cQuad; positivity
  obtain ⟨f, hf⟩ : ∃ f : ℝ → (Fin n → ℝ) → (Fin n → ℝ),
      ∀ s x, f s x = field Dmax p (clampR R x) (Dc s) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y, hYc, hYi, hY⟩ := exists_sol_of_lipschitz (f := f) (L := L) (M := L * R) hT hL0
    (fun s x y => by
      rw [hf, hf]
      exact (norm_field_sub_le hρ hKmin hDmax (hDcb s) (norm_clampR_le hR y)
        (norm_clampR_le hR x)).trans (mul_le_mul_of_nonneg_left (norm_clampR_sub_le R x y) hL0))
    (fun s x => by rw [hf]; exact norm_field_le hρ hKmin hDmax (hDcb s) (norm_clampR_le hR x))
    (fun x => by
      simp only [hf, field]
      exact measurable_const.add (hDcm.smul_const _))
    (initialState p)
  have hsol : ∀ τ ∈ Icc 0 T, (∀ s ∈ Ico 0 τ, ‖Y s‖ < R) →
      IsSolution Dmax p τ Dc (initialState p) Y := by
    intro τ hτ hlt
    have hae : ∀ᵐ s, s ∈ Icc 0 τ → f s (Y s) = field Dmax p (Y s) (Dc s) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) τ)]
        with s hs hsτ
      rw [hf, clampR_of_norm_le (hlt s ⟨hsτ.1, lt_of_le_of_ne hsτ.2 hs⟩).le]
    intro i
    refine ⟨?_, fun t ht => ?_⟩
    · have hi : IntegrableOn (fun s => f s (Y s) i) (Icc 0 τ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mp (hYi i 0 τ)
      refine hi.congr_fun_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr hae] with s hs
      rw [hs]
    · rw [hY t ⟨ht.1, ht.2.trans hτ.2⟩ i]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae] with s hs hs'
      rw [uIoc_of_le ht.1] at hs'
      rw [hs ⟨hs'.1.le, hs'.2.trans ht.2⟩]
  have hbound : ∀ t ∈ Icc 0 T, ‖Y t‖ < R := by
    by_contra hcon
    push Not at hcon
    have hSne : {t | t ∈ Icc 0 T ∧ R ≤ ‖Y t‖}.Nonempty :=
      let ⟨t, ht, h⟩ := hcon
      ⟨t, ht, h⟩
    have hScl : IsClosed {t | t ∈ Icc 0 T ∧ R ≤ ‖Y t‖} :=
      isClosed_Icc.inter (isClosed_le continuous_const (continuous_norm.comp hYc))
    have hSbdd : BddBelow {t | t ∈ Icc 0 T ∧ R ≤ ‖Y t‖} := ⟨0, fun t ht => ht.1.1⟩
    have hτS := hScl.csInf_mem hSne hSbdd
    set τ := sInf {t | t ∈ Icc 0 T ∧ R ≤ ‖Y t‖}
    have hlt : ∀ s ∈ Ico 0 τ, ‖Y s‖ < R := fun s hs => by
      by_contra h
      push Not at h
      exact absurd (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans hτS.1.2⟩, h⟩) (not_le.mpr hs.2)
    have hmem := (hsol τ hτS.1 hlt).mapsTo_stateSet hK hdT hA hAI (ae_of_all _ hDcb) hx0 τ
      ⟨hτS.1.1, le_rfl⟩
    have := norm_le_of_mem_stateSet hK.le hmem
    linarith [hτS.2, hKI.2]
  exact ⟨Y, isSolution_congr (hsol T ⟨hT, le_rfl⟩ fun s hs => hbound s ⟨hs.1, hs.2.le⟩)
    hDcD.symm⟩

/-! ### The cost to first order: the adjoint identity -/

private theorem continuous_total : Continuous (total : (Fin n → ℝ) → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

private theorem continuous_controlField (Dmax : ℝ) (p : Params n) :
    Continuous (controlField Dmax p) := by
  have ht := continuous_total (n := n)
  unfold controlField
  fun_prop

/-- A function given by a forward integral of an integrable function is continuous on `[0, T]`.
-/
private theorem continuousOn_of_forward {Y w : ℝ → ℝ} {T c : ℝ} (hT : 0 ≤ T)
    (hw : IntegrableOn w (Icc 0 T)) (hY : ∀ t ∈ Icc 0 T, Y t = c + ∫ s in (0 : ℝ)..t, w s) :
    ContinuousOn Y (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := w) (by rw [uIcc_of_le hT]; exact hw)
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => hY t ht

/-- A function given by a backward integral of an integrable function is continuous on `[0, T]`.
-/
private theorem continuousOn_of_backward {g a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : IntegrableOn a (Icc 0 T)) (hg : ∀ t ∈ Icc 0 T, g t = ∫ s in t..T, a s) :
    ContinuousOn g (Icc 0 T) := by
  refine (continuousOn_of_forward (c := ∫ s in (0 : ℝ)..T, a s) (w := fun s => -a s) hT ha.neg
    fun t ht => rfl).congr fun t ht => ?_
  beta_reduce
  rw [hg t ht, intervalIntegral.integral_neg, ← sub_eq_add_neg,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_of_mem ha ⟨hT, le_rfl⟩)
      (intervalIntegrable_of_mem ha ht)]

private theorem IsSolution.continuousOn' {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hX : IsSolution Dmax p T D x₀ X) (hT : 0 ≤ T) :
    ContinuousOn X (Icc 0 T) :=
  continuousOn_pi.mpr fun i => continuousOn_of_forward hT (hX i).1 (hX i).2

private theorem IsSolution.apply_zero {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hX : IsSolution Dmax p T D x₀ X) (hT : 0 ≤ T) :
    X 0 = x₀ :=
  funext fun i => by simpa using (hX i).2 0 ⟨le_rfl, hT⟩

private theorem IsAdjoint.continuousOn' {Dmax T : ℝ} {p : Params n} {ℓ D : ℝ → ℝ}
    {X g : ℝ → Fin n → ℝ} (hg : IsAdjoint Dmax p T ℓ D X g) (hT : 0 ≤ T) :
    ContinuousOn g (Icc 0 T) :=
  continuousOn_pi.mpr fun j => continuousOn_of_backward hT (hg j).1 (hg j).2

/-- Adjoints only see the dose up to almost-everywhere equality on `[0, T]`. -/
private theorem isAdjoint_congr {Dmax T : ℝ} {p : Params n} {ℓ D D' : ℝ → ℝ}
    {X g : ℝ → Fin n → ℝ} (h : IsAdjoint Dmax p T ℓ D X g)
    (hDD : D =ᵐ[volume.restrict (Icc 0 T)] D') : IsAdjoint Dmax p T ℓ D' X g := by
  have hae : ∀ᵐ s, s ∈ Icc 0 T → D s = D' s := (ae_restrict_iff' measurableSet_Icc).mp hDD
  intro j
  refine ⟨(h j).1.congr_fun_ae ?_, fun t ht => ?_⟩
  · filter_upwards [hDD] with s hs
    rw [hs]
  · rw [(h j).2 t ht]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hs'
    rw [uIoc_of_le ht.2] at hs'
    rw [hs ⟨ht.1.trans hs'.1.le, hs'.2⟩]

/-- Integration by parts between a forward and a backward primitive. -/
private theorem integral_mul_eq_of_primitives {H a Y g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hH : IntegrableOn H (Icc 0 T)) (ha : IntegrableOn a (Icc 0 T))
    (hY : ∀ t ∈ Icc 0 T, Y t = ∫ s in (0 : ℝ)..t, H s)
    (hg : ∀ t ∈ Icc 0 T, g t = ∫ s in t..T, a s) :
    ∫ t in (0 : ℝ)..T, a t * Y t = ∫ t in (0 : ℝ)..T, g t * H t := by
  have hHi : IntervalIntegrable H volume 0 T := intervalIntegrable_of_mem hH ⟨hT, le_rfl⟩
  have hai : IntervalIntegrable a volume 0 T := intervalIntegrable_of_mem ha ⟨hT, le_rfl⟩
  set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, H s with hF
  set G : ℝ → ℝ := fun x => ∫ s in T..x, a s with hG
  have hFac : AbsolutelyContinuousOnInterval F 0 T :=
    hHi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hGac : AbsolutelyContinuousOnInterval G 0 T :=
    hai.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc
  have key := hGac.integral_deriv_mul_eq_sub hFac
  have hG0 : G T = 0 := intervalIntegral.integral_same
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  rw [hG0, hF0, zero_mul, mul_zero, sub_zero] at key
  have key' : ∫ x in (0 : ℝ)..T, (a x * F x + G x * H x) = 0 := by
    have hc : ∫ x in (0 : ℝ)..T, (a x * F x + G x * H x) =
        ∫ x in (0 : ℝ)..T, (deriv G x * F x + G x * deriv F x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hai,
        IntervalIntegrable.ae_hasDerivAt_integral hHi] with x h1 h2 hx
      have hx' : x ∈ uIcc 0 T := uIoc_subset_uIcc hx
      rw [(h1 hx' T right_mem_uIcc).deriv, (h2 hx' 0 left_mem_uIcc).deriv]
    rw [hc]
    exact key
  have hcF : ContinuousOn F (uIcc 0 T) := hFac.continuousOn
  have hcG : ContinuousOn G (uIcc 0 T) := hGac.continuousOn
  have i1 : IntervalIntegrable (fun x => a x * F x) volume 0 T := hai.mul_continuousOn hcF
  have i2 : IntervalIntegrable (fun x => G x * H x) volume 0 T := hHi.continuousOn_mul hcG
  have e1 : ∫ t in (0 : ℝ)..T, a t * Y t = ∫ t in (0 : ℝ)..T, a t * F t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hT] at ht
      simp only [hY t ht, hF]
  have e2 : ∫ t in (0 : ℝ)..T, g t * H t = -∫ t in (0 : ℝ)..T, G t * H t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    simp only [hg t ht, hG, intervalIntegral.integral_symm t T, neg_mul, neg_neg]
  rw [e1, e2, intervalIntegral.integral_add i1 i2] at *
  linarith

/-- The penalty to second order on `[-B, B]`. -/
private theorem ell_bounds {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (B : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ a b, |a| ≤ B → |b| ≤ B → |ℓ b - ℓ a - deriv ℓ a * (b - a)| ≤ C * (b - a) ^ 2 ∧
      |ℓ b - ℓ a| ≤ C * |b - a| ∧ |deriv ℓ b - deriv ℓ a| ≤ C * |b - a| ∧ |deriv ℓ a| ≤ C := by
  have h2 : ContDiff ℝ (1 + 1) ℓ := by rw [one_add_one_eq_two]; exact hℓ
  have h1 : ContDiff ℝ 1 (deriv ℓ) := h2.deriv'
  have hd1 : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv ℓ) := h1.differentiable one_ne_zero
  obtain ⟨C1, hC1⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
    h1.continuous.continuousOn
  obtain ⟨C2, hC2⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
    (h1.continuous_deriv le_rfl).continuousOn
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun a b ha hb => ?_⟩
  have haI : a ∈ Icc (-B) B := abs_le.mp ha
  have hbI : b ∈ Icc (-B) B := abs_le.mp hb
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 a haI)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 a haI)
  have hconv : Convex ℝ (Icc (-B) B) := convex_Icc _ _
  have hlip2 : ∀ x ∈ Icc (-B) B, ‖deriv ℓ x - deriv ℓ a‖ ≤ C2 * ‖x - a‖ := fun x hx =>
    hconv.norm_image_sub_le_of_norm_deriv_le (fun y _ => hd2 y) hC2 haI hx
  have hlip1 : ‖ℓ b - ℓ a‖ ≤ C1 * ‖b - a‖ :=
    hconv.norm_image_sub_le_of_norm_deriv_le (fun y _ => hd1 y) hC1 haI hbI
  have htay : |ℓ b - ℓ a - deriv ℓ a * (b - a)| ≤ C2 * |b - a| * |b - a| := by
    have hφd : ∀ x, HasDerivAt (fun y => ℓ y - deriv ℓ a * y) (deriv ℓ x - deriv ℓ a) x :=
      fun x => by
        have h := (hd1 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv ℓ a))
        rw [mul_one] at h
        exact h
    have hsub : uIcc a b ⊆ Icc (-B) B := uIcc_subset_Icc haI hbI
    have := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
      (f := fun y => ℓ y - deriv ℓ a * y) (C := C2 * |b - a|)
      (fun x _ => (hφd x).differentiableAt) (fun x hx => by
        rw [(hφd x).deriv]
        refine (hlip2 x (hsub hx)).trans ?_
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hC20)
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc _ = |ℓ b - deriv ℓ a * b - (ℓ a - deriv ℓ a * a)| := by ring_nf
      _ ≤ _ := this
  have hM1 : C1 ≤ max (max C1 C2) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hM2 : C2 ≤ max (max C1 C2) 0 := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sq_abs]
    calc _ ≤ C2 * |b - a| * |b - a| := htay
      _ ≤ max (max C1 C2) 0 * |b - a| ^ 2 := by rw [sq, ← mul_assoc]; gcongr
  · rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact hlip1.trans (by gcongr)
  · rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact (hlip2 b hbI).trans (by gcongr)
  · rw [← Real.norm_eq_abs]
    exact (hC1 a haI).trans hM1

/-- **First-order expansion of one trajectory cost.** Along `D_ε = D₀ + ε (D₁ - D₀)`, the cost
`∫₀ᵀ ℓ(N)` changes by `ε ∫₀ᵀ (g · F₁(X₀)) (D₁ - D₀)` up to `O(ε²)`, with explicit constants. -/
private theorem cost_expansion {Dmax T R L M1 L1 C2 Cg Cl ε E : ℝ} {p : Params n}
    {ℓ : ℝ → ℝ} {D0 D1 : ℝ → ℝ} {x₀ : Fin n → ℝ} {X0 X1 g : ℝ → Fin n → ℝ}
    (hT : 0 ≤ T) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) (hL1 : 0 ≤ L1) (hC2 : 0 ≤ C2)
    (hCl : 0 ≤ Cl) (hD0m : Measurable D0) (hD1m : Measurable D1)
    (hD0b : ∀ s, D0 s ∈ Icc 0 Dmax) (hD1b : ∀ s, D1 s ∈ Icc 0 Dmax)
    (hX0 : IsSolution Dmax p T D0 x₀ X0)
    (hX1 : IsSolution Dmax p T (fun s => D0 s + ε * (D1 s - D0 s)) x₀ X1)
    (hX0R : ∀ t ∈ Icc 0 T, ‖X0 t‖ ≤ R) (hX1R : ∀ t ∈ Icc 0 T, ‖X1 t‖ ≤ R)
    (hg : IsAdjoint Dmax p T ℓ D0 X0 g) (hgb : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ Cg)
    (hLip : ∀ d ∈ Icc 0 Dmax, ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖field Dmax p y d - field Dmax p x d‖ ≤ L * ‖y - x‖)
    (hM1 : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ‖controlField Dmax p x‖ ≤ M1)
    (hF1L : ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖controlField Dmax p y - controlField Dmax p x‖ ≤ L1 * ‖y - x‖)
    (hQ : ∀ d ∈ Icc 0 Dmax, ∀ x h : Fin n → ℝ,
      ‖field Dmax p (x + h) d - field Dmax p x d - dF Dmax p x d h‖ ≤ C2 * ‖h‖ * ‖h‖)
    (hℓc : Continuous ℓ)
    (hℓ2 : ∀ a b, |a| ≤ n * R → |b| ≤ n * R →
      |ℓ b - ℓ a - deriv ℓ a * (b - a)| ≤ Cl * (b - a) ^ 2)
    (hE : ε * Dmax * M1 * T * Real.exp (L * T) ≤ E) :
    |(∫ t in (0 : ℝ)..T, ℓ (total (X1 t))) - (∫ t in (0 : ℝ)..T, ℓ (total (X0 t))) -
        ε * ∫ t in (0 : ℝ)..T, (∑ i, g t i * controlField Dmax p (X0 t) i) * (D1 t - D0 t)| ≤
      T * (Cl * (n * E) ^ 2 + n * (Cg * (C2 * E * E)) + ε * Dmax * (n * (Cg * (L1 * E)))) := by
  set Dε : ℝ → ℝ := fun s => D0 s + ε * (D1 s - D0 s) with hDε
  have hDmax : 0 ≤ Dmax := (hD0b 0).1.trans (hD0b 0).2
  have hDεb : ∀ s, Dε s ∈ Icc 0 Dmax := fun s => by
    have h0 := hD0b s
    have h1 := hD1b s
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hε1) h0.1, mul_nonneg hε0 h1.1]
    · nlinarith [mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.2 hε1),
        mul_le_mul_of_nonneg_left h1.2 hε0]
  have hδb : ∀ s, |D1 s - D0 s| ≤ Dmax := fun s => by
    rw [abs_le]
    constructor <;> linarith [(hD0b s).1, (hD0b s).2, (hD1b s).1, (hD1b s).2]
  have hX0c := IsSolution.continuousOn' hX0 hT
  have hX1c := IsSolution.continuousOn' hX1 hT
  have hgc := IsAdjoint.continuousOn' hg hT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 _ (hX0R 0 h0T))
  have hCg : 0 ≤ Cg := (norm_nonneg _).trans (hgb 0 h0T)
  set Y : ℝ → Fin n → ℝ := fun s => X1 s - X0 s with hYdef
  set H : ℝ → Fin n → ℝ := fun s => field Dmax p (X1 s) (Dε s) - field Dmax p (X0 s) (D0 s)
    with hHdef
  have hHi : ∀ i, IntegrableOn (fun s => H s i) (Icc 0 T) := fun i => (hX1 i).1.sub (hX0 i).1
  have hYH : ∀ t ∈ Icc 0 T, ∀ i, Y t i = ∫ s in (0 : ℝ)..t, H s i := fun t ht i => by
    simp only [hYdef, hHdef, Pi.sub_apply]
    rw [(hX1 i).2 t ht, (hX0 i).2 t ht, intervalIntegral.integral_sub
      (intervalIntegrable_of_mem (hX1 i).1 ht) (intervalIntegrable_of_mem (hX0 i).1 ht)]
    ring
  have hY0 : Y 0 = 0 := by simp [hYdef, IsSolution.apply_zero hX0 hT, IsSolution.apply_zero hX1 hT]
  have hYc : ContinuousOn Y (Icc 0 T) := hX1c.sub hX0c
  have hYb : ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ E := by
    have key := gronwall_vec (Y := Y) (w := H) (a := 0) (b := ε * Dmax * M1) (K := L) hL
      (by positivity) hYc hHi (fun t ht i => by rw [hYH t ht i, hY0]; simp)
      (by rw [hY0, norm_zero]) (fun s hs => ?_)
    · intro t ht
      refine (key t ht).trans (le_of_eq_of_le ?_ hE)
      ring
    · have e1 : H s = (field Dmax p (X1 s) (Dε s) - field Dmax p (X0 s) (Dε s)) +
          (ε * (D1 s - D0 s)) • controlField Dmax p (X0 s) := by
        rw [show ε * (D1 s - D0 s) = Dε s - D0 s by simp only [hDε]; ring, ← field_sub_dose]
        simp only [hHdef]
        abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε0]
      have h1 := hLip (Dε s) (hDεb s) (X0 s) (X1 s) (hX0R s hs) (hX1R s hs)
      have h2 := hM1 (X0 s) (hX0R s hs)
      have h3 : ε * |D1 s - D0 s| * ‖controlField Dmax p (X0 s)‖ ≤ ε * Dmax * M1 := by
        gcongr
        exact hδb s
      have h4 : ‖X1 s - X0 s‖ = ‖Y s‖ := rfl
      linarith
  set a : ℝ → Fin n → ℝ := fun s j => adjointRHS Dmax p ℓ (X0 s) (D0 s) (g s) j with hadef
  have hai : ∀ j, IntegrableOn (fun s => a s j) (Icc 0 T) := fun j => (hg j).1
  have hibp : ∀ j, ∫ t in (0 : ℝ)..T, a t j * Y t j = ∫ t in (0 : ℝ)..T, g t j * H t j :=
    fun j => integral_mul_eq_of_primitives hT (hHi j) (hai j) (fun t ht => hYH t ht j) (hg j).2
  have iaY : ∀ j, IntegrableOn (fun t => a t j * Y t j) (Icc 0 T) := fun j =>
    (hai j).mul_continuousOn ((continuous_apply j).comp_continuousOn hYc) isCompact_Icc
  have igH : ∀ j, IntegrableOn (fun t => g t j * H t j) (Icc 0 T) := fun j =>
    (hHi j).continuousOn_mul ((continuous_apply j).comp_continuousOn hgc) isCompact_Icc
  have toII : ∀ {f : ℝ → ℝ}, IntegrableOn f (Icc 0 T) → IntervalIntegrable f volume 0 T :=
    fun hf => intervalIntegrable_of_mem hf ⟨hT, le_rfl⟩
  have hsumeq : ∫ t in (0 : ℝ)..T, ∑ j, a t j * Y t j = ∫ t in (0 : ℝ)..T, ∑ j, g t j * H t j := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => toII (iaY j)),
      intervalIntegral.integral_finsetSum (fun j _ => toII (igH j))]
    exact Finset.sum_congr rfl fun j _ => hibp j
  have hI1 : IntervalIntegrable (fun t => ℓ (total (X1 t))) volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT]
      exact hℓc.comp_continuousOn (continuous_total.comp_continuousOn hX1c))
  have hI2 : IntervalIntegrable (fun t => ℓ (total (X0 t))) volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT]
      exact hℓc.comp_continuousOn (continuous_total.comp_continuousOn hX0c))
  have hhc : ContinuousOn (fun t => ∑ i, g t i * controlField Dmax p (X0 t) i) (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hgc).mul
      ((continuous_apply i).comp_continuousOn
        ((continuous_controlField Dmax p).comp_continuousOn hX0c))
  have hδi : IntegrableOn (fun t => D1 t - D0 t) (Icc 0 T) :=
    IntegrableOn.of_bound measure_Icc_lt_top (hD1m.sub hD0m).aestronglyMeasurable Dmax
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hδb s)
  have hI3 : IntervalIntegrable
      (fun t => (∑ i, g t i * controlField Dmax p (X0 t) i) * (D1 t - D0 t)) volume 0 T :=
    toII (hδi.continuousOn_mul hhc isCompact_Icc)
  have hI4 : IntervalIntegrable (fun t => ∑ j, g t j * H t j) volume 0 T :=
    toII (integrable_finsetSum _ fun j _ => igH j)
  have hI5 : IntervalIntegrable (fun t => ∑ j, a t j * Y t j) volume 0 T :=
    toII (integrable_finsetSum _ fun j _ => iaY j)
  have hRm : (∫ t in (0 : ℝ)..T, ℓ (total (X1 t))) - (∫ t in (0 : ℝ)..T, ℓ (total (X0 t))) -
      ε * ∫ t in (0 : ℝ)..T, (∑ i, g t i * controlField Dmax p (X0 t) i) * (D1 t - D0 t) =
      ∫ t in (0 : ℝ)..T, (ℓ (total (X1 t)) - ℓ (total (X0 t)) -
        ε * ((∑ i, g t i * controlField Dmax p (X0 t) i) * (D1 t - D0 t)) -
        (∑ j, a t j * Y t j - ∑ j, g t j * H t j)) := by
    rw [intervalIntegral.integral_sub ((hI1.sub hI2).sub (hI3.const_mul ε)) (hI5.sub hI4),
      intervalIntegral.integral_sub (hI1.sub hI2) (hI3.const_mul ε),
      intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hI5 hI4, hsumeq, sub_self, sub_zero]
  rw [hRm, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hT, mul_comm])
  rw [uIoc_of_le hT] at ht
  have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
  have hYt := hYb t ht'
  have hY0' : 0 ≤ E := (norm_nonneg _).trans hYt
  set Q : Fin n → ℝ := field Dmax p (X0 t + Y t) (D0 t) - field Dmax p (X0 t) (D0 t) -
    dF Dmax p (X0 t) (D0 t) (Y t) with hQdef
  have hX0Y : X0 t + Y t = X1 t := by simp [hYdef]
  have hadj : ∑ j, a t j * Y t j = deriv ℓ (total (X0 t)) * total (Y t) +
      ∑ i, g t i * linF Dmax p (X0 t) (D0 t) (Y t) i :=
    sum_adjointRHS_mul Dmax p ℓ (X0 t) (D0 t) (g t) (Y t)
  have hHj : ∀ j, H t j = Q j + linF Dmax p (X0 t) (D0 t) (Y t) j +
      ε * (D1 t - D0 t) * controlField Dmax p (X1 t) j := fun j => by
    have e := congrFun (field_sub_dose Dmax p (X1 t) (D0 t) (Dε t)) j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [hHdef, hQdef, hX0Y, Pi.sub_apply, dF_apply]
    rw [show ε * (D1 t - D0 t) = Dε t - D0 t by simp only [hDε]; ring]
    linear_combination e
  have hsum : ∑ j, g t j * H t j = ∑ j, g t j * Q j +
      ∑ j, g t j * linF Dmax p (X0 t) (D0 t) (Y t) j +
      ε * (D1 t - D0 t) * ∑ j, g t j * controlField Dmax p (X1 t) j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hHj j]; ring
  have hF1d : ∑ j, g t j * controlField Dmax p (X1 t) j -
      ∑ i, g t i * controlField Dmax p (X0 t) i =
      ∑ j, g t j * (controlField Dmax p (X1 t) - controlField Dmax p (X0 t)) j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
  have htot : total (Y t) = total (X1 t) - total (X0 t) := total_sub _ _
  have hsplit : ℓ (total (X1 t)) - ℓ (total (X0 t)) -
      ε * ((∑ i, g t i * controlField Dmax p (X0 t) i) * (D1 t - D0 t)) -
      (∑ j, a t j * Y t j - ∑ j, g t j * H t j) =
      (ℓ (total (X1 t)) - ℓ (total (X0 t)) -
        deriv ℓ (total (X0 t)) * (total (X1 t) - total (X0 t))) + ∑ j, g t j * Q j +
      ε * (D1 t - D0 t) *
        ∑ j, g t j * (controlField Dmax p (X1 t) - controlField Dmax p (X0 t)) j := by
    rw [hadj, hsum, htot]
    linear_combination (ε * (D1 t - D0 t)) * hF1d
  rw [hsplit, Real.norm_eq_abs]
  have hN0 : |total (X0 t)| ≤ n * R :=
    (abs_total_le _).trans (mul_le_mul_of_nonneg_left (hX0R t ht') (Nat.cast_nonneg _))
  have hN1 : |total (X1 t)| ≤ n * R :=
    (abs_total_le _).trans (mul_le_mul_of_nonneg_left (hX1R t ht') (Nat.cast_nonneg _))
  have hA : |ℓ (total (X1 t)) - ℓ (total (X0 t)) -
      deriv ℓ (total (X0 t)) * (total (X1 t) - total (X0 t))| ≤ Cl * (n * E) ^ 2 := by
    refine (hℓ2 _ _ hN0 hN1).trans (mul_le_mul_of_nonneg_left ?_ hCl)
    rw [← htot, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_total_le _).trans (mul_le_mul_of_nonneg_left hYt (Nat.cast_nonneg _))) 2
  have hB : |∑ j, g t j * Q j| ≤ n * (Cg * (C2 * E * E)) := by
    refine (abs_sum_mul_le _ _).trans ?_
    have hq : ‖Q‖ ≤ C2 * E * E := by
      refine (hQ (D0 t) (hD0b t) (X0 t) (Y t)).trans ?_
      gcongr
    gcongr
    exact hgb t ht'
  have hC : |ε * (D1 t - D0 t) *
      ∑ j, g t j * (controlField Dmax p (X1 t) - controlField Dmax p (X0 t)) j| ≤
      ε * Dmax * (n * (Cg * (L1 * E))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hε0]
    have hf : ‖controlField Dmax p (X1 t) - controlField Dmax p (X0 t)‖ ≤ L1 * E :=
      (hF1L _ _ (hX0R t ht') (hX1R t ht')).trans (by gcongr)
    gcongr
    · exact hδb t
    · refine (abs_sum_mul_le _ _).trans ?_
      gcongr
      exact hgb t ht'
  calc _ ≤ |ℓ (total (X1 t)) - ℓ (total (X0 t)) -
          deriv ℓ (total (X0 t)) * (total (X1 t) - total (X0 t))| + |∑ j, g t j * Q j| +
        |ε * (D1 t - D0 t) *
          ∑ j, g t j * (controlField Dmax p (X1 t) - controlField Dmax p (X0 t)) j| :=
        abs_add_three _ _ _
    _ ≤ _ := by gcongr

/-! ### Continuity in the parameter -/

private theorem adjointRHS_eq (Dmax : ℝ) (p : Params n) (ℓ : ℝ → ℝ) (x : Fin n → ℝ) (d : ℝ)
    (g : Fin n → ℝ) (j : Fin n) : adjointRHS Dmax p ℓ x d g j =
      deriv ℓ (total x) + ∑ i, g i * linF Dmax p x d (Pi.single j 1) i := by
  simp only [adjointRHS, fderiv_field, dF_apply]

section Param

variable {Θ : Type*} [TopologicalSpace Θ] {P : Θ → Params n}

/-- The parameter components as continuous functions of `θ`. -/
private theorem exists_param_fns (hP : IsContinuousFamily P) (hK : ∀ θ, 0 < (P θ).K) :
    ∃ (r dI dT f : Θ → Fin n → ℝ) (Ki N : Θ → ℝ) (A AI : Θ → Fin n → Fin n → ℝ),
      Continuous r ∧ Continuous dI ∧ Continuous dT ∧ Continuous f ∧ Continuous Ki ∧
      Continuous N ∧ Continuous A ∧ Continuous AI ∧ ∀ θ, (P θ).r = r θ ∧ (P θ).dI = dI θ ∧
        (P θ).dT = dT θ ∧ (P θ).f = f θ ∧ ((P θ).K)⁻¹ = Ki θ ∧ (P θ).N₀ = N θ ∧
        (∀ i j, (P θ).A i j = A θ i j) ∧ ∀ i j, (P θ).AI i j = AI θ i j := by
  obtain ⟨hr, hKc, hdI, hdT, hA, hAI, hf, hN⟩ := hP
  exact ⟨_, _, _, _, _, _, fun θ i j => (P θ).A i j, fun θ i j => (P θ).AI i j, hr, hdI, hdT, hf,
    hKc.inv₀ fun θ => (hK θ).ne', hN, hA, hAI,
    fun θ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

private theorem continuous_param_field (hP : IsContinuousFamily P) (hK : ∀ θ, 0 < (P θ).K)
    (Dmax : ℝ) : Continuous fun z : Θ × ((Fin n → ℝ) × ℝ) => field Dmax (P z.1) z.2.1 z.2.2 := by
  obtain ⟨r, dI, dT, _, Ki, _, A, AI, hr, hdI, hdT, -, hKi, -, hA, hAI, he⟩ :=
    exists_param_fns hP hK
  have e : (fun z : Θ × ((Fin n → ℝ) × ℝ) => field Dmax (P z.1) z.2.1 z.2.2) = fun z i =>
      r z.1 i * (1 - (∑ k, z.2.1 k) * Ki z.1) * (1 - 2 * dI z.1 i * Dmax⁻¹ * z.2.2) *
        z.2.1 i - dT z.1 i * z.2.1 i +
        ∑ j, (A z.1 i j + AI z.1 i j * Dmax⁻¹ * z.2.2) * z.2.1 j := by
    funext z i
    obtain ⟨h1, h2, h3, -, h5, -, h7, h8⟩ := he z.1
    rw [field_apply]
    simp only [total, div_eq_mul_inv, h1, h2, h3, h5, h7, h8]
  rw [e]
  fun_prop

private theorem continuous_param_controlField (hP : IsContinuousFamily P)
    (hK : ∀ θ, 0 < (P θ).K) (Dmax : ℝ) :
    Continuous fun z : Θ × (Fin n → ℝ) => controlField Dmax (P z.1) z.2 := by
  obtain ⟨r, dI, _, _, Ki, _, _, AI, hr, hdI, -, -, hKi, -, -, hAI, he⟩ :=
    exists_param_fns hP hK
  have e : (fun z : Θ × (Fin n → ℝ) => controlField Dmax (P z.1) z.2) = fun z i =>
      -(r z.1 i * (1 - (∑ k, z.2 k) * Ki z.1) * (2 * dI z.1 i * Dmax⁻¹) * z.2 i) +
        ∑ j, AI z.1 i j * Dmax⁻¹ * z.2 j := by
    funext z i
    obtain ⟨h1, h2, -, -, h5, -, -, h8⟩ := he z.1
    simp only [controlField, total, div_eq_mul_inv, h1, h2, h5, h8]
  rw [e]
  fun_prop

private theorem continuous_param_linF (hP : IsContinuousFamily P) (hK : ∀ θ, 0 < (P θ).K)
    (Dmax : ℝ) : Continuous fun z : Θ × ((Fin n → ℝ) × ℝ) =>
      fun i j => linF Dmax (P z.1) z.2.1 z.2.2 (Pi.single j 1) i := by
  obtain ⟨r, dI, dT, _, Ki, _, A, AI, hr, hdI, hdT, -, hKi, -, hA, hAI, he⟩ :=
    exists_param_fns hP hK
  have e : (fun z : Θ × ((Fin n → ℝ) × ℝ) =>
      fun i j => linF Dmax (P z.1) z.2.1 z.2.2 (Pi.single j 1) i) = fun z i j =>
      r z.1 i * (1 - 2 * dI z.1 i * Dmax⁻¹ * z.2.2) *
        ((1 - (∑ k, z.2.1 k) * Ki z.1) * (Pi.single j 1 : Fin n → ℝ) i -
          (∑ k, (Pi.single j 1 : Fin n → ℝ) k) * z.2.1 i * Ki z.1) -
        dT z.1 i * (Pi.single j 1 : Fin n → ℝ) i +
        ∑ k, (A z.1 i k + AI z.1 i k * Dmax⁻¹ * z.2.2) * (Pi.single j 1 : Fin n → ℝ) k := by
    funext z i j
    obtain ⟨h1, h2, h3, -, h5, -, h7, h8⟩ := he z.1
    simp only [linF, alpha, coef, total, div_eq_mul_inv, h1, h2, h3, h5, h7, h8]
  rw [e]
  fun_prop

private theorem continuous_param_initialState (hP : IsContinuousFamily P)
    (hK : ∀ θ, 0 < (P θ).K) : Continuous fun θ => initialState (P θ) := by
  obtain ⟨_, _, _, f, _, N, _, _, -, -, -, hf, -, hN, -, -, he⟩ := exists_param_fns hP hK
  have e : (fun θ => initialState (P θ)) = fun θ i => f θ i * N θ := by
    funext θ i
    obtain ⟨-, -, -, h4, -, h6, -, -⟩ := he θ
    simp only [initialState, h4, h6]
  rw [e]
  fun_prop

end Param

/-- Uniform closeness on a compact set for a jointly continuous family. -/
private theorem eventually_dist_lt {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [PseudoMetricSpace γ] {F : α → β → γ} (hF : Continuous fun z : α × β => F z.1 z.2) (x₀ : α)
    {K : Set β} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, dist (F x y) (F x₀ y) < η := by
  refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
  have h1 : Tendsto (fun z : α × β => F z.1 z.2) (𝓝 (x₀, y)) (𝓝 (F x₀ y)) := hF.tendsto _
  have h2 : Tendsto (fun z : α × β => F x₀ z.2) (𝓝 (x₀, y)) (𝓝 (F x₀ y)) :=
    (hF.comp (continuous_const.prodMk continuous_snd)).tendsto (x₀, y)
  have h3 := h1.dist h2
  rw [dist_self] at h3
  exact h3.eventually (gt_mem_nhds hη)

section Close

variable {Θ : Type*} [TopologicalSpace Θ] {P : Θ → Params n}

/-- Trajectories for nearby parameters are uniformly close on `[0, T]`. -/
private theorem traj_close {Dmax T R L : ℝ} {Dc : ℝ → ℝ} {X : Θ → ℝ → Fin n → ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hDc : ∀ s, Dc s ∈ Icc 0 Dmax)
    (hX : ∀ θ, IsSolution Dmax (P θ) T Dc (initialState (P θ)) (X θ))
    (hXR : ∀ θ, ∀ t ∈ Icc 0 T, ‖X θ t‖ ≤ R)
    (hLip : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖field Dmax (P θ) y d - field Dmax (P θ) x d‖ ≤ L * ‖y - x‖)
    (hcF : Continuous fun z : Θ × ((Fin n → ℝ) × ℝ) => field Dmax (P z.1) z.2.1 z.2.2)
    (hcx : Continuous fun θ => initialState (P θ)) (θ₀ : Θ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Icc 0 T, ‖X θ t - X θ₀ t‖ ≤ η := by
  have hc : 0 < (1 + T) * Real.exp (L * T) := by positivity
  set η₁ := η / ((1 + T) * Real.exp (L * T)) with hη₁
  have hη₁0 : 0 < η₁ := div_pos hη hc
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) R ×ˢ Icc 0 Dmax) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hX0 : ∀ θ', X θ' 0 = initialState (P θ') := fun θ' => IsSolution.apply_zero (hX θ') hT
  filter_upwards [eventually_dist_lt (F := fun θ (y : (Fin n → ℝ) × ℝ) => field Dmax (P θ) y.1 y.2)
    hcF θ₀ hK hη₁0, (hcx.tendsto θ₀).eventually (Metric.ball_mem_nhds _ hη₁0)] with θ hF hx
  have key := gronwall_vec (Y := fun s => X θ s - X θ₀ s)
    (w := fun s => field Dmax (P θ) (X θ s) (Dc s) - field Dmax (P θ₀) (X θ₀ s) (Dc s))
    (a := η₁) (b := η₁) (K := L) hL hη₁0.le
    ((IsSolution.continuousOn' (hX θ) hT).sub (IsSolution.continuousOn' (hX θ₀) hT))
    (fun i => ((hX θ) i).1.sub ((hX θ₀) i).1) (fun t ht i => ?_) ?_ (fun s hs => ?_)
  · intro t ht
    refine (key t ht).trans (le_of_eq ?_)
    rw [hη₁]
    field_simp
  · simp only [Pi.sub_apply]
    rw [((hX θ) i).2 t ht, ((hX θ₀) i).2 t ht, hX0, hX0, intervalIntegral.integral_sub
      (intervalIntegrable_of_mem ((hX θ) i).1 ht) (intervalIntegrable_of_mem ((hX θ₀) i).1 ht)]
    ring
  · simp only [hX0]
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hx).le
  · have h1 := hLip θ (Dc s) (hDc s) (X θ₀ s) (X θ s) (hXR θ₀ s hs) (hXR θ s hs)
    have h2 := hF (X θ₀ s, Dc s) ⟨mem_closedBall_zero_iff.mpr (hXR θ₀ s hs), hDc s⟩
    rw [dist_eq_norm] at h2
    calc ‖field Dmax (P θ) (X θ s) (Dc s) - field Dmax (P θ₀) (X θ₀ s) (Dc s)‖
        ≤ ‖field Dmax (P θ) (X θ s) (Dc s) - field Dmax (P θ) (X θ₀ s) (Dc s)‖ +
          ‖field Dmax (P θ) (X θ₀ s) (Dc s) - field Dmax (P θ₀) (X θ₀ s) (Dc s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖X θ s - X θ₀ s‖ + η₁ := add_le_add h1 h2.le
      _ = η₁ + L * ‖X θ s - X θ₀ s‖ := by ring

/-- Adjoints for nearby parameters are uniformly close on `[0, T]`. -/
private theorem adj_close {Dmax T R Clin C3 Cl Cg : ℝ} {ℓ Dc : ℝ → ℝ}
    {X g : Θ → ℝ → Fin n → ℝ} (hT : 0 ≤ T) (hClin : 0 ≤ Clin) (hC3 : 0 ≤ C3) (hCl : 0 ≤ Cl)
    (hDc : ∀ s, Dc s ∈ Icc 0 Dmax)
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dc (X θ) (g θ))
    (hXR : ∀ θ, ∀ t ∈ Icc 0 T, ‖X θ t‖ ≤ R) (hgb : ∀ θ, ∀ t ∈ Icc 0 T, ‖g θ t‖ ≤ Cg)
    (hlin : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ∀ v,
      ‖linF Dmax (P θ) x d v‖ ≤ Clin * ‖v‖)
    (hlinL : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x y v : Fin n → ℝ, ∀ i,
      |linF Dmax (P θ) x d v i - linF Dmax (P θ) y d v i| ≤ C3 * ‖x - y‖ * ‖v‖)
    (hℓ' : ∀ a b, |a| ≤ n * R → |b| ≤ n * R → |deriv ℓ b - deriv ℓ a| ≤ Cl * |b - a|)
    (hcL : Continuous fun z : Θ × ((Fin n → ℝ) × ℝ) =>
      fun i j => linF Dmax (P z.1) z.2.1 z.2.2 (Pi.single j 1) i) (θ₀ : Θ)
    (hXc : ∀ η > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Icc 0 T, ‖X θ t - X θ₀ t‖ ≤ η) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Icc 0 T, ‖g θ t - g θ₀ t‖ ≤ η := by
  have hCg : 0 ≤ Cg := (norm_nonneg _).trans (hgb θ₀ 0 ⟨le_rfl, hT⟩)
  have hK0 : 0 ≤ (n : ℝ) * Clin := by positivity
  have hc : 0 < T * Real.exp (n * Clin * T) + 1 := by positivity
  set η₁ := η / (T * Real.exp (n * Clin * T) + 1) with hη₁
  have hη₁0 : 0 < η₁ := div_pos hη hc
  have hm0 : 0 < Cl * n + n * Cg * (C3 + 1) + 1 := by positivity
  set ηX := η₁ / (Cl * n + n * Cg * (C3 + 1) + 1) with hηX
  have hηX0 : 0 < ηX := div_pos hη₁0 hm0
  have hKc : IsCompact (Metric.closedBall (0 : Fin n → ℝ) R ×ˢ Icc 0 Dmax) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  filter_upwards [hXc ηX hηX0, eventually_dist_lt
    (F := fun θ (y : (Fin n → ℝ) × ℝ) i j => linF Dmax (P θ) y.1 y.2 (Pi.single j 1) i)
    hcL θ₀ hKc hηX0] with θ hX hL
  have hgc := fun θ' => IsAdjoint.continuousOn' (hg θ') hT
  have key := gronwall_back (g := fun s => g θ s - g θ₀ s)
    (a := fun s j => adjointRHS Dmax (P θ) ℓ (X θ s) (Dc s) (g θ s) j -
      adjointRHS Dmax (P θ₀) ℓ (X θ₀ s) (Dc s) (g θ₀ s) j)
    (b := η₁) (K := n * Clin) hK0 hη₁0.le ((hgc θ).sub (hgc θ₀))
    (fun j => ((hg θ) j).1.sub ((hg θ₀) j).1) (fun t ht j => ?_) (fun s hs => ?_)
  · intro t ht
    refine (key t ht).trans ?_
    rw [hη₁, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith [Real.exp_pos (n * Clin * T)]
  · have hi : ∀ θ', IntervalIntegrable
        (fun s => adjointRHS Dmax (P θ') ℓ (X θ' s) (Dc s) (g θ' s) j) volume t T := fun θ' =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (((hg θ') j).1.mono_set (Icc_subset_Icc ht.1 le_rfl))
    simp only [Pi.sub_apply]
    rw [((hg θ) j).2 t ht, ((hg θ₀) j).2 t ht, intervalIntegral.integral_sub (hi θ) (hi θ₀)]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Real.norm_eq_abs, adjointRHS_eq, adjointRHS_eq]
    have he : ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 := by rw [Pi.norm_single, norm_one]
    have hsplit : deriv ℓ (total (X θ s)) +
        ∑ i, g θ s i * linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) i -
        (deriv ℓ (total (X θ₀ s)) +
          ∑ i, g θ₀ s i * linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1) i) =
        (deriv ℓ (total (X θ s)) - deriv ℓ (total (X θ₀ s))) +
        ∑ i, (g θ s - g θ₀ s) i * linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) i +
        ∑ i, g θ₀ s i * (linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) -
          linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1)) i := by
      simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hXs := hX s hs
    have b1 : |deriv ℓ (total (X θ s)) - deriv ℓ (total (X θ₀ s))| ≤ Cl * (n * ηX) := by
      have hN : ∀ θ', |total (X θ' s)| ≤ n * R := fun θ' =>
        (abs_total_le _).trans (mul_le_mul_of_nonneg_left (hXR θ' s hs) (Nat.cast_nonneg _))
      refine (hℓ' _ _ (hN θ₀) (hN θ)).trans (mul_le_mul_of_nonneg_left ?_ hCl)
      rw [← total_sub]
      exact (abs_total_le _).trans (mul_le_mul_of_nonneg_left hXs (Nat.cast_nonneg _))
    have b2 : |∑ i, (g θ s - g θ₀ s) i * linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) i| ≤
        n * Clin * ‖g θ s - g θ₀ s‖ := by
      refine (abs_sum_mul_le _ _).trans ?_
      have hl1 : ‖linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1)‖ ≤ Clin :=
        (hlin θ (Dc s) (hDc s) (X θ s) (hXR θ s hs) _).trans
          (by nlinarith [norm_nonneg (Pi.single j 1 : Fin n → ℝ)])
      have := mul_le_mul_of_nonneg_left hl1 (norm_nonneg (g θ s - g θ₀ s))
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have b3 : |∑ i, g θ₀ s i * (linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) -
        linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1)) i| ≤ n * (Cg * (C3 * ηX + ηX)) := by
      refine (abs_sum_mul_le _ _).trans ?_
      have hd : ‖linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) -
          linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1)‖ ≤ C3 * ηX + ηX := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        rw [Real.norm_eq_abs, Pi.sub_apply]
        have c1 := hlinL θ (Dc s) (hDc s) (X θ s) (X θ₀ s) (Pi.single j 1) i
        have c2 := hL (X θ₀ s, Dc s) ⟨mem_closedBall_zero_iff.mpr (hXR θ₀ s hs), hDc s⟩
        have c2' : |linF Dmax (P θ) (X θ₀ s) (Dc s) (Pi.single j 1) i -
            linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1) i| ≤ ηX := by
          have := (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans c2.le)
          rwa [Real.dist_eq] at this
        calc _ ≤ |linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) i -
              linF Dmax (P θ) (X θ₀ s) (Dc s) (Pi.single j 1) i| +
              |linF Dmax (P θ) (X θ₀ s) (Dc s) (Pi.single j 1) i -
              linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1) i| := abs_sub_le _ _ _
          _ ≤ C3 * ‖X θ s - X θ₀ s‖ * ‖(Pi.single j 1 : Fin n → ℝ)‖ + ηX := add_le_add c1 c2'
          _ ≤ C3 * ηX * 1 + ηX := by gcongr
          _ = C3 * ηX + ηX := by ring
      gcongr
      exact hgb θ₀ s hs
    have b4 : Cl * (n * ηX) + n * (Cg * (C3 * ηX + ηX)) ≤ η₁ := by
      have : ηX * (Cl * n + n * Cg * (C3 + 1) + 1) = η₁ := by
        rw [hηX]
        field_simp
      nlinarith [hηX0]
    calc _ ≤ |deriv ℓ (total (X θ s)) - deriv ℓ (total (X θ₀ s))| +
          |∑ i, (g θ s - g θ₀ s) i * linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) i| +
          |∑ i, g θ₀ s i * (linF Dmax (P θ) (X θ s) (Dc s) (Pi.single j 1) -
            linF Dmax (P θ₀) (X θ₀ s) (Dc s) (Pi.single j 1)) i| := abs_add_three _ _ _
      _ ≤ Cl * (n * ηX) + n * Clin * ‖g θ s - g θ₀ s‖ + n * (Cg * (C3 * ηX + ηX)) := by
          gcongr
      _ ≤ η₁ + n * Clin * ‖g θ s - g θ₀ s‖ := by linarith

end Close

private theorem norm_adjointRHS_le {Dmax Clin Cl : ℝ} {p : Params n} {ℓ : ℝ → ℝ}
    {x : Fin n → ℝ} {d : ℝ} {gv : Fin n → ℝ} (hClin : 0 ≤ Clin) (hCl : 0 ≤ Cl)
    (hl : ∀ v, ‖linF Dmax p x d v‖ ≤ Clin * ‖v‖) (hd : |deriv ℓ (total x)| ≤ Cl) :
    ‖fun j => adjointRHS Dmax p ℓ x d gv j‖ ≤ Cl + n * Clin * ‖gv‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Real.norm_eq_abs, adjointRHS_eq]
  have he : ‖(Pi.single j 1 : Fin n → ℝ)‖ ≤ 1 := by rw [Pi.norm_single, norm_one]
  have h1 : ‖linF Dmax p x d (Pi.single j 1)‖ ≤ Clin :=
    (hl _).trans (by nlinarith [norm_nonneg (Pi.single j 1 : Fin n → ℝ)])
  have h2 := abs_sum_mul_le gv (linF Dmax p x d (Pi.single j 1))
  have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg gv)
  calc _ ≤ |deriv ℓ (total x)| + |∑ i, gv i * linF Dmax p x d (Pi.single j 1) i| :=
        abs_add_le _ _
    _ ≤ Cl + n * Clin * ‖gv‖ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The first-order argument at a minimiser: a uniform expansion
`F ε - F 0 = ε L + O(ε²)` with `F 0 ≤ F ε` forces `∫ L ≥ 0`. -/
private theorem nonneg_of_expansion {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {F : ℝ → Θ → ℝ} {Lθ : Θ → ℝ} {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hF : ∀ ε ∈ Icc (0 : ℝ) 1, Integrable (F ε) μ) (hL : Integrable Lθ μ)
    (hmin : ∀ ε ∈ Icc (0 : ℝ) 1, ∫ θ, F 0 θ ∂μ ≤ ∫ θ, F ε θ ∂μ)
    (hexp : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ θ, |F ε θ - F 0 θ - ε * Lθ θ| ≤ ε ^ 2 * Kc) :
    0 ≤ ∫ θ, Lθ θ ∂μ := by
  by_contra hneg
  push Not at hneg
  set S := ∫ θ, Lθ θ ∂μ
  set ε := min 1 (-S / (2 * (Kc + 1))) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : ε * Kc ≤ -S / 2 := by
    have h1 : ε ≤ -S / (2 * (Kc + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hε : ε ∈ Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hle : ∫ θ, (F ε θ - F 0 θ) ∂μ ≤ ∫ θ, (ε * Lθ θ + ε ^ 2 * Kc) ∂μ :=
    integral_mono ((hF ε hε).sub (hF 0 h0)) ((hL.const_mul ε).add (integrable_const _))
      fun θ => by
        have := (abs_le.mp (hexp ε hε θ)).2
        linarith
  rw [integral_sub (hF ε hε) (hF 0 h0), integral_add (hL.const_mul ε) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  have := hmin ε hε
  nlinarith [mul_le_mul_of_nonneg_left hεK hε0.le, mul_neg_of_pos_of_neg hε0 hneg]

end Helpers

/-- **Bang-bang structure of optimal doses** (Scagliotti et al., Remark 4, with `ψ = ∇𝒥` as in
Proposition 2.5). Let `Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a
probability measure on `Θ`. Let `P : Θ → Params n` be a continuous family
(`IsContinuousFamily`) of parameter vectors that are admissible (`Params.IsAdmissible`) for
bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`, `T > 0`, and let `ℓ` be a
nonnegative `C²` penalty. Let `D⋆` be an admissible dose (`admissibleDoses`) minimising the
averaged ensemble cost `𝒥` (`ensembleCost`) over the admissible doses, and for every `θ` let
`g^θ` solve the backward adjoint equation along `X_{D⋆}^θ` (`IsAdjoint`, `trajectory`). Write
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_{D⋆}^θ(t)) dμ(θ)` (`switchingFunction`). Then for almost every
`t ∈ [0, T]`, `D⋆(t)` minimises `ψ(t) v` over `v ∈ [0, D_max]`; in particular `D⋆(t) = 0` if
`ψ(t) > 0` and `D⋆(t) = D_max` if `ψ(t) < 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Remark 4,
Proposition 2.5 and Corollary 2.6. -/
public theorem ae_minimum_of_isMinOn_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    {Dstar : ℝ → ℝ} (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) Dstar)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dstar (trajectory Dmax (P θ) T Dstar) (g θ)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (∀ v ∈ Icc 0 Dmax, switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * Dstar t ≤
        switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * v) ∧
      (0 < switchingFunction (μ : Measure Θ) P Dmax T Dstar g t → Dstar t = 0) ∧
      (switchingFunction (μ : Measure Θ) P Dmax T Dstar g t < 0 → Dstar t = Dmax) := by
  -- The first-order condition does not use the nonnegativity of the penalty.
  have _ := hℓ0
  have hT0 : 0 ≤ T := hT.le
  have hKI : ∀ θ, (P θ).K ∈ Icc Kmin Kmax := fun θ => (hadm θ).2.2.2.2.2.2.2.1
  have hKpos : ∀ θ, 0 < (P θ).K := fun θ => hKmin.trans_le (hKI θ).1
  set R := |Kmax| + 1 with hRdef
  have hR : 0 ≤ R := by positivity
  have hKR : ∀ θ, (P θ).K ≤ R := fun θ => (hKI θ).2.trans ((le_abs_self _).trans (by linarith))
  -- a uniform bound on the parameters
  have hpc : Continuous fun θ => pnorm (P θ) := by
    obtain ⟨r, dI, dT, _, _, _, A, AI, hr, hdI, hdT, -, -, -, hA, hAI, he⟩ :=
      exists_param_fns hP hKpos
    have e : (fun θ => pnorm (P θ)) = fun θ => ∑ i, (|r θ i| + |dI θ i| + |dT θ i|) +
        ∑ i, ∑ j, (|A θ i j| + |AI θ i j|) := by
      funext θ
      obtain ⟨h1, h2, h3, -, -, -, h7, h8⟩ := he θ
      simp only [pnorm, h1, h2, h3, h7, h8]
    rw [e]
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hpc.continuousOn
  set ρ := max C 0 with hρdef
  have hPB : ∀ θ, PB ρ Kmin (P θ) := fun θ => pB_of_pnorm_le
    ((le_abs_self _).trans (((Real.norm_eq_abs _).symm.trans_le (hC θ trivial)).trans
      (le_max_left _ _))) (hKI θ).1
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  -- uniform constants
  set L := cLip ρ Kmin R n with hLdef
  set Clin := cLin ρ Kmin R n with hClindef
  set C2 := cQuad ρ Kmin n with hC2def
  set M1 := 2 * (L * R) / Dmax with hM1def
  set L1 := 2 * L / Dmax with hL1def
  set C3 := 2 * (ρ * (1 + 2 * ρ)) * n / Kmin with hC3def
  have hClin0 : 0 ≤ Clin := by rw [hClindef]; unfold cLin; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2def]; unfold cQuad; positivity
  have hL0 : 0 ≤ L := by rw [hLdef]; unfold cLip; positivity
  have hL10 : 0 ≤ L1 := by positivity
  have hM10 : 0 ≤ M1 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  obtain ⟨Cl, hCl0, hℓb⟩ := ell_bounds hℓ (n * R)
  have hLipθ : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖field Dmax (P θ) y d - field Dmax (P θ) x d‖ ≤ L * ‖y - x‖ :=
    fun θ d hd x y hx hy => norm_field_sub_le (hPB θ) hKmin hDmax hd hx hy
  have hM1θ : ∀ θ, ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ‖controlField Dmax (P θ) x‖ ≤ M1 :=
    fun θ x hx => norm_controlField_le (hPB θ) hKmin hDmax hx
  have hF1Lθ : ∀ θ, ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖controlField Dmax (P θ) y - controlField Dmax (P θ) x‖ ≤ L1 * ‖y - x‖ :=
    fun θ x y hx hy => norm_controlField_sub_le (hPB θ) hKmin hDmax hx hy
  have hQθ : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x h : Fin n → ℝ,
      ‖field Dmax (P θ) (x + h) d - field Dmax (P θ) x d - dF Dmax (P θ) x d h‖ ≤
        C2 * ‖h‖ * ‖h‖ := fun θ d hd x h => norm_quad_le (hPB θ) hKmin hDmax hd x h
  have hlinθ : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ∀ v,
      ‖linF Dmax (P θ) x d v‖ ≤ Clin * ‖v‖ :=
    fun θ d hd x hx v => norm_linF_le (hPB θ) hKmin hDmax hd hx v
  have hlinLθ : ∀ θ, ∀ d ∈ Icc 0 Dmax, ∀ x y v : Fin n → ℝ, ∀ i,
      |linF Dmax (P θ) x d v i - linF Dmax (P θ) y d v i| ≤ C3 * ‖x - y‖ * ‖v‖ :=
    fun θ d hd x y v i => abs_linF_sub_le (hPB θ) hKmin hDmax hd x y v i
  have hNR : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → |total x| ≤ n * R := fun x hx =>
    (abs_total_le x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  -- trajectories exist and stay in the ball of radius `R`
  have htraj : ∀ θ, ∀ D ∈ admissibleDoses T Dmax,
      IsSolution Dmax (P θ) T D (initialState (P θ)) (trajectory Dmax (P θ) T D) ∧
        ∀ t ∈ Icc 0 T, ‖trajectory Dmax (P θ) T D t‖ ≤ R := by
    intro θ D hD
    obtain ⟨-, -, hdT, hA, hAI, -, -, -, -⟩ := hadm θ
    obtain ⟨hs, hmem⟩ := trajectory_mem_stateSet (hKpos θ) hdT hA hAI hD.2
      (initialState_mem_stateSet (hadm θ)) (exists_isSolution hKmin (hadm θ) hDmax hT0 hD)
    exact ⟨hs, fun t ht => (norm_le_of_mem_stateSet (hKpos θ).le (hmem t ht)).trans (hKR θ)⟩
  have hcF := continuous_param_field hP hKpos Dmax
  have hcF1 := continuous_param_controlField hP hKpos Dmax
  have hcL := continuous_param_linF hP hKpos Dmax
  have hcx := continuous_param_initialState hP hKpos
  -- the trajectory costs are continuous, hence integrable, in the parameter
  have hJcont : ∀ D ∈ admissibleDoses T Dmax,
      Continuous fun θ => ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t)) := by
    intro D hD
    obtain ⟨Dc, -, hDcb, hDce⟩ := exists_measurable_dose hDmax.le hD
    have hXD : ∀ θ, IsSolution Dmax (P θ) T Dc (initialState (P θ))
        (trajectory Dmax (P θ) T D) := fun θ => isSolution_congr (htraj θ D hD).1 hDce
    have hii : ∀ θ, IntervalIntegrable (fun t => ℓ (total (trajectory Dmax (P θ) T D t)))
        volume 0 T := fun θ => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT0]
      exact hℓ.continuous.comp_continuousOn
        (continuous_total.comp_continuousOn (IsSolution.continuousOn' (hXD θ) hT0)))
    refine continuous_iff_continuousAt.mpr fun θ₀ => Metric.tendsto_nhds.mpr fun η hη => ?_
    have hc : 0 < 2 * (T * (Cl * n) + 1) := by positivity
    filter_upwards [traj_close hT0 hL0 hDcb hXD (fun θ => (htraj θ D hD).2) hLipθ hcF hcx θ₀
      (div_pos hη hc)] with θ hθ
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hii θ) (hii θ₀), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Cl * (n * (η / (2 * (T * (Cl * n) + 1))))) fun t ht => ?_).trans_lt ?_
    · rw [uIoc_of_le hT0] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      refine ((hℓb _ _ (hNR _ ((htraj θ₀ D hD).2 t ht'))
        (hNR _ ((htraj θ D hD).2 t ht'))).2.1).trans (mul_le_mul_of_nonneg_left ?_ hCl0)
      rw [← total_sub]
      exact (abs_total_le _).trans (mul_le_mul_of_nonneg_left (hθ t ht') (Nat.cast_nonneg _))
    · rw [sub_zero, abs_of_nonneg hT0]
      have h1 : Cl * (n * (η / (2 * (T * (Cl * n) + 1)))) * T =
          η * (T * (Cl * n)) / (2 * (T * (Cl * n) + 1)) := by ring
      rw [h1, div_lt_iff₀ hc]
      nlinarith [mul_nonneg hT0 (mul_nonneg hCl0 (Nat.cast_nonneg (α := ℝ) n))]
  have hJint : ∀ D ∈ admissibleDoses T Dmax, Integrable
      (fun θ => ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))) (μ : Measure Θ) := by
    intro D hD
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hJcont D hD).continuousOn
    exact Integrable.of_bound (hJcont D hD).aestronglyMeasurable B
      (ae_of_all _ fun θ => hB θ trivial)
  -- the adjoints along the optimal dose
  obtain ⟨Dc0, hDc0m, hDc0b, hDc0e⟩ := exists_measurable_dose hDmax.le hDstar
  have hX0 : ∀ θ, IsSolution Dmax (P θ) T Dc0 (initialState (P θ))
      (trajectory Dmax (P θ) T Dstar) := fun θ => isSolution_congr (htraj θ Dstar hDstar).1 hDc0e
  have hX0R := fun θ => (htraj θ Dstar hDstar).2
  have hgc : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dc0 (trajectory Dmax (P θ) T Dstar) (g θ) :=
    fun θ => isAdjoint_congr (hg θ) hDc0e
  set Cg := Cl * T * Real.exp (n * Clin * T) with hCgdef
  have hgb : ∀ θ, ∀ t ∈ Icc 0 T, ‖g θ t‖ ≤ Cg := fun θ =>
    gronwall_back (g := g θ)
      (a := fun s j => adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T Dstar s) (Dc0 s)
        (g θ s) j) (b := Cl) (K := n * Clin) (by positivity) hCl0
      (IsAdjoint.continuousOn' (hgc θ) hT0) (fun j => (hgc θ j).1)
      (fun t ht j => (hgc θ j).2 t ht) (fun s hs => norm_adjointRHS_le hClin0 hCl0
        (hlinθ θ (Dc0 s) (hDc0b s) _ (hX0R θ s hs))
        ((hℓb _ 0 (hNR _ (hX0R θ s hs))
          (by simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR)).2.2.2))
  have hCg0 : 0 ≤ Cg := by positivity
  have hXc : ∀ θ₀, ∀ η > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Icc 0 T,
      ‖trajectory Dmax (P θ) T Dstar t - trajectory Dmax (P θ₀) T Dstar t‖ ≤ η :=
    fun θ₀ η hη => traj_close hT0 hL0 hDc0b hX0 hX0R hLipθ hcF hcx θ₀ hη
  have hgcl : ∀ θ₀, ∀ η > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ t ∈ Icc 0 T, ‖g θ t - g θ₀ t‖ ≤ η :=
    fun θ₀ η hη => adj_close hT0 hClin0 hC30 hCl0 hDc0b hgc hX0R hgb hlinθ hlinLθ
      (fun a b ha hb => (hℓb a b ha hb).2.2.1) hcL θ₀ (hXc θ₀) hη
  -- the integrand of the switching function
  set h : Θ → ℝ → ℝ := fun θ t =>
    ∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T Dstar t) i with hhdef
  have hhb : ∀ θ, ∀ t ∈ Icc 0 T, |h θ t| ≤ n * (Cg * M1) := fun θ t ht =>
    (abs_sum_mul_le _ _).trans (by
      gcongr
      · exact hgb θ t ht
      · exact hM1θ θ _ (hX0R θ t ht))
  have hhct : ∀ θ, ContinuousOn (h θ) (Icc 0 T) := fun θ =>
    continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn (IsAdjoint.continuousOn' (hgc θ) hT0)).mul
        ((continuous_apply i).comp_continuousOn
          ((continuous_controlField Dmax (P θ)).comp_continuousOn
            (IsSolution.continuousOn' (hX0 θ) hT0)))
  have hhcθ : ∀ t ∈ Icc 0 T, Continuous fun θ => h θ t := by
    intro t ht
    refine continuous_iff_continuousAt.mpr fun θ₀ => ?_
    have hgt : Tendsto (fun θ => g θ t) (𝓝 θ₀) (𝓝 (g θ₀ t)) :=
      Metric.tendsto_nhds.mpr fun η hη => (hgcl θ₀ (η / 2) (half_pos hη)).mono fun θ hθ => by
        rw [dist_eq_norm]
        linarith [hθ t ht]
    have hXt : Tendsto (fun θ => trajectory Dmax (P θ) T Dstar t) (𝓝 θ₀)
        (𝓝 (trajectory Dmax (P θ₀) T Dstar t)) :=
      Metric.tendsto_nhds.mpr fun η hη => (hXc θ₀ (η / 2) (half_pos hη)).mono fun θ hθ => by
        rw [dist_eq_norm]
        linarith [hθ t ht]
    have hF1t : Tendsto (fun θ => controlField Dmax (P θ) (trajectory Dmax (P θ) T Dstar t))
        (𝓝 θ₀) (𝓝 (controlField Dmax (P θ₀) (trajectory Dmax (P θ₀) T Dstar t))) :=
      (hcF1.tendsto (θ₀, trajectory Dmax (P θ₀) T Dstar t)).comp (tendsto_id.prodMk_nhds hXt)
    exact tendsto_finsetSum _ fun i _ =>
      (((continuous_apply i).tendsto _).comp hgt).mul (((continuous_apply i).tendsto _).comp hF1t)
  -- a jointly measurable version on `ℝ × Θ`
  set hx : Θ → ℝ → ℝ := fun θ t => h θ (projIcc 0 T hT0 t) with hxdef
  have hxeq : ∀ θ, ∀ t ∈ Icc 0 T, hx θ t = h θ t := fun θ t ht => by
    simp only [hxdef, projIcc_of_mem hT0 ht]
  have hxb : ∀ θ t, |hx θ t| ≤ n * (Cg * M1) := fun θ t => hhb θ _ (projIcc 0 T hT0 t).2
  have hxm : Measurable fun q : ℝ × Θ => hx q.2 q.1 :=
    measurable_uncurry_of_continuous_of_measurable (u := fun t θ => hx θ t)
      (fun θ => (hhct θ).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t => (projIcc 0 T hT0 t).2)
      (fun t => (hhcθ _ (projIcc 0 T hT0 t).2).measurable)
  set ν : Measure ℝ := volume.restrict (Icc 0 T) with hνdef
  have hxi : Integrable (fun q : ℝ × Θ => hx q.2 q.1) (ν.prod (μ : Measure Θ)) :=
    Integrable.of_bound hxm.aestronglyMeasurable (n * (Cg * M1))
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hxb _ _)
  have hψeq : ∀ t ∈ Icc 0 T, ∫ θ, hx θ t ∂(μ : Measure Θ) =
      switchingFunction (μ : Measure Θ) P Dmax T Dstar g t := fun t ht => by
    simp only [switchingFunction]
    exact integral_congr_ae (ae_of_all _ fun θ => hxeq θ t ht)
  have hψ : IntegrableOn (switchingFunction (μ : Measure Θ) P Dmax T Dstar g) (Icc 0 T) := by
    refine hxi.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hψeq t ht
  -- the variational inequality
  have hvar : ∀ D' ∈ admissibleDoses T Dmax, 0 ≤ ∫ t in (0 : ℝ)..T,
      switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * (D' t - Dstar t) := by
    intro D' hD'
    obtain ⟨Dc1, hDc1m, hDc1b, hDc1e⟩ := exists_measurable_dose hDmax.le hD'
    have hδb : ∀ s, |Dc1 s - Dc0 s| ≤ Dmax := fun s => by
      rw [abs_le]
      constructor <;> linarith [(hDc0b s).1, (hDc0b s).2, (hDc1b s).1, (hDc1b s).2]
    set Lθ : Θ → ℝ := fun θ => ∫ t in (0 : ℝ)..T, h θ t * (Dc1 t - Dc0 t) with hLθdef
    have hfi : Integrable (Function.uncurry fun t θ => hx θ t * (Dc1 t - Dc0 t))
        (ν.prod (μ : Measure Θ)) :=
      Integrable.of_bound ((hxm.mul ((hDc1m.sub hDc0m).comp measurable_fst)).aestronglyMeasurable)
        (n * (Cg * M1) * Dmax) (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
          exact mul_le_mul (hxb _ _) (hδb _) (abs_nonneg _) (by positivity))
    have hLeq : ∀ θ, Lθ θ = ∫ t, hx θ t * (Dc1 t - Dc0 t) ∂ν := fun θ => by
      simp only [hLθdef, hνdef]
      rw [intervalIntegral.integral_of_le hT0, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hxeq θ t ht]
    have hLint : Integrable Lθ (μ : Measure Θ) :=
      hfi.integral_prod_right.congr (ae_of_all _ fun θ => (hLeq θ).symm)
    have hFub : ∫ θ, Lθ θ ∂(μ : Measure Θ) = ∫ t in (0 : ℝ)..T,
        switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * (D' t - Dstar t) := by
      calc ∫ θ, Lθ θ ∂(μ : Measure Θ) =
            ∫ θ, ∫ t, hx θ t * (Dc1 t - Dc0 t) ∂ν ∂(μ : Measure Θ) :=
            integral_congr_ae (ae_of_all _ hLeq)
        _ = ∫ t, ∫ θ, hx θ t * (Dc1 t - Dc0 t) ∂(μ : Measure Θ) ∂ν :=
            (integral_integral_swap hfi).symm
        _ = ∫ t, switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * (D' t - Dstar t) ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc, hDc0e, hDc1e] with t ht h0 h1
            rw [integral_mul_const, hψeq t ht, h0, h1]
        _ = _ := by rw [intervalIntegral.integral_of_le hT0, integral_Icc_eq_integral_Ioc]
    rw [← hFub]
    set E0 := Dmax * M1 * T * Real.exp (L * T) with hE0def
    set Kc := T * (Cl * (n * E0) ^ 2 + n * (Cg * (C2 * E0 * E0)) +
      Dmax * (n * (Cg * (L1 * E0)))) with hKcdef
    have hKc0 : 0 ≤ Kc := by positivity
    have hDε : ∀ ε ∈ Icc (0 : ℝ) 1, Dstar + ε • (D' - Dstar) ∈ admissibleDoses T Dmax :=
      fun ε hε => add_smul_sub_mem_admissibleDoses hDstar hD' hε
    refine nonneg_of_expansion (F := fun ε θ => ∫ t in (0 : ℝ)..T,
      ℓ (total (trajectory Dmax (P θ) T (Dstar + ε • (D' - Dstar)) t))) hKc0
      (fun ε hε => hJint _ (hDε ε hε)) hLint (fun ε hε => ?_) (fun ε hε θ => ?_)
    · simp only [zero_smul, add_zero]
      exact isMinOn_iff.mp hmin _ (hDε ε hε)
    · simp only [zero_smul, add_zero]
      have hDεe : Dstar + ε • (D' - Dstar) =ᵐ[ν] fun s => Dc0 s + ε * (Dc1 s - Dc0 s) := by
        filter_upwards [hDc0e, hDc1e] with s h0 h1
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h0, h1]
      have key := cost_expansion (E := ε * E0) hT0 hε.1 hε.2 hL0 hL10 hC20 hCl0 hDc0m hDc1m
        hDc0b hDc1b (hX0 θ) (isSolution_congr (htraj θ _ (hDε ε hε)).1 hDεe) (hX0R θ)
        (htraj θ _ (hDε ε hε)).2 (hgc θ) (hgb θ) (hLipθ θ) (hM1θ θ) (hF1Lθ θ) (hQθ θ)
        hℓ.continuous (fun a b ha hb => (hℓb a b ha hb).1) (le_of_eq (by rw [hE0def]; ring))
      refine key.trans (le_of_eq ?_)
      rw [hKcdef]
      ring
  filter_upwards [ae_minimum_of_integral_nonneg hT0 hψ hDstar hvar, hDstar.2] with t h1 h2
  exact ⟨h1, bangBang_of_minimum h2 h1⟩


end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted
