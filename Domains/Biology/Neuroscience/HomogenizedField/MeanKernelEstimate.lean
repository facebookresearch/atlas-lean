/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.HomogenizedField.TwoScale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Finite-time mean-kernel approximation for two interacting populations

Compare a continuous mild solution on the line times the unit circle with a lifted line solution.
Its line kernels are Haar probability averages on integrable phase slices, which exist for
Lebesgue-almost every displacement; on nonintegrable slices the representatives are zero. The
spatial kernels are nonnegative with Lebesgue × Haar probability mass one. Firing laws take
values in `[0,1]` and are Lipschitz. The estimate uses the sum of component sup distances, allows
different initial data, and retains the finite-time exponential factor. Forward invariance of
the unit box is not a compact-attractor claim.

Source: K. Kolodina et al., *Pattern formation in a 2-population homogenized neuronal network
model* (2021), equations (4), (14)–(19), Theorem 1 and Appendix A.
<https://doi.org/10.1186/s13408-021-00107-1>
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open scoped BoundedContinuousFunction NNReal

namespace Domains.Biology.Neuroscience.HomogenizedField

/-- The two populations are indexed by `false` (excitatory) and `true` (inhibitory).
A kernel is indexed first by its source, then its target. Time is in excitatory decay units. -/
structure Circuit where
  kernel : Bool → Bool → Projection
  firing : Bool → FiringLaw
  tau : ℝ
  tau_pos : 0 < tau

/-- Inverse decay time of a population: one for excitation, `1/τ` for inhibition with `τ>0`. -/
def Circuit.speed (N : Circuit) (p : Bool) : ℝ := if p then N.tau⁻¹ else 1

private theorem Circuit.speed_pos (N : Circuit) (p : Bool) : 0 < N.speed p := by
  cases p <;> simp [speed, N.tau_pos]

/-- Net input to a target population: excitatory convolution minus inhibitory convolution,
using the original scaled kernels or their lifted line representatives. Each representative is
the Haar fiber mean almost everywhere in space and zero on nonintegrable phase slices. -/
def Circuit.drive (N : Circuit) (a : Bool) (u : Bool → Site →ᵇ ℝ) (p : Bool) (z : Site) : ℝ :=
  (N.kernel false p).input a (N.firing false) (u false) z -
  (N.kernel true p).input a (N.firing true) (u true) z

/-- With nonnegative normalized kernels and firing rates in `[0,1]`, net input to either target
is in `[-1,1]`, not necessarily `[0,1]`. This holds for the scaled kernels and their lifted
Haar-mean representatives, which use zero on nonintegrable phase slices (a spatial null set). -/
theorem Circuit.drive_mem (N : Circuit) (a : Bool) (u : Bool → Site →ᵇ ℝ) (p : Bool) (z : Site) :
    N.drive a u p z ∈ Icc (-1) 1 := by
  have he := (N.kernel false p).input_mem a (N.firing false) (u false) z
  have hi := (N.kernel true p).input_mem a (N.firing true) (u true) z
  exact ⟨by dsimp [drive]; linarith [he.1, hi.2], by dsimp [drive]; linarith [he.2, hi.1]⟩

/-- A mild solution on `[0,T]` is componentwise sup-norm continuous and satisfies the pointwise
variation-of-constants equation with the integrable, exponentially weighted signed drive.
The Boolean selects scaled kernels (`false`) or lifted Haar-mean representatives (`true`),
which use zero on nonintegrable phase slices, a Lebesgue-null set of spatial displacements. -/
structure Circuit.IsMild (N : Circuit) (a : Bool) (T : ℝ) (u : ℝ → Bool → Site →ᵇ ℝ) : Prop where
  continuous : ∀ p, ContinuousOn (fun t => u t p) (Icc 0 T)
  integrable : ∀ p t, t ∈ Icc 0 T → ∀ z, IntervalIntegrable
    (fun s => N.speed p * exp (N.speed p * (s - t)) * N.drive a (u s) p z) volume 0 t
  eqn : ∀ p t, t ∈ Icc 0 T → ∀ z, u t p z = exp (-N.speed p * t) * u 0 p z +
    ∫ s in (0 : ℝ)..t, N.speed p * exp (N.speed p * (s - t)) * N.drive a (u s) p z

private theorem exp_weight_integral (r t : ℝ) :
    (∫ s in (0 : ℝ)..t, r * exp (r * (s - t))) = 1 - exp (-r * t) := by
  have hd (s : ℝ) : HasDerivAt (fun s => exp (r * (s - t))) (r * exp (r * (s - t))) s := by
    convert (((hasDerivAt_id s).sub_const t).const_mul r).exp using 1 <;> simp [mul_comm]
  simpa [neg_mul, mul_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) (by apply Continuous.intervalIntegrable; fun_prop)

/-- For either population of a continuous mild solution on `[0,T]`, nonnegative normalized
kernels, firing range `[0,1]` and positive decay times give a sup distance of at most
`1 − exp(−t/τₚ)` from the freely decaying initial field. This holds for the scaled kernels and
for the lifted Haar-mean representatives, zero on the spatial null set of nonintegrable slices. -/
theorem Circuit.IsMild.decay {N : Circuit} {a p : Bool} {T t : ℝ} {u : ℝ → Bool → Site →ᵇ ℝ}
    (h : N.IsMild a T u) (ht : t ∈ Icc 0 T) :
    dist (u t p) (exp (-N.speed p * t) • u 0 p) ≤ 1 - exp (-N.speed p * t) := by
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro z
  change |u t p z - exp (-N.speed p * t) * u 0 p z| ≤ _
  rw [h.eqn p t ht z, add_sub_cancel_left, ← exp_weight_integral]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1
  · filter_upwards with s _
    have hd := N.drive_mem a (u s) p z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (N.speed_pos p).le (exp_pos _).le)]
    exact mul_le_of_le_one_right (mul_nonneg (N.speed_pos p).le (exp_pos _).le) (abs_le.mpr hd)
  · apply Continuous.intervalIntegrable
    fun_prop

/-- An initial component of sup norm at most one stays in that unit ball throughout the finite
interval of a continuous mild solution, for either nonnegative normalized kernel system with
firing range `[0,1]` and positive decay times. Both components together give the unit box. -/
theorem Circuit.IsMild.unit_box {N : Circuit} {a p : Bool} {T t : ℝ}
    {u : ℝ → Bool → Site →ᵇ ℝ} (h : N.IsMild a T u) (ht : t ∈ Icc 0 T) (h₀ : ‖u 0 p‖ ≤ 1) :
    ‖u t p‖ ≤ 1 := by
  have hd := h.decay (p := p) ht
  have htri := dist_triangle (u t p) (exp (-N.speed p * t) • u 0 p) 0
  rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at htri
  linarith [mul_le_of_le_one_right (exp_pos (-N.speed p * t)).le h₀]

/-- Separation of two population states: the **sum** of the two spatial sup distances, not the
maximum of them. Both states are bounded continuous fields on the line times the unit circle. -/
def separation (u v : Bool → Site →ᵇ ℝ) : ℝ := dist (u false) (v false) + dist (u true) (v true)

/-- Sum of the incoming excitatory and inhibitory product L¹ errors for the target (first index
source, second target). Each compares a scaled kernel to the lift of its Haar fiber average,
represented by zero on the Lebesgue-null set of nonintegrable phase slices. -/
def Circuit.defect (N : Circuit) (p : Bool) : ℝ :=
  (N.kernel false p).error + (N.kernel true p).error

/-- Maximum Lipschitz bound of the two thresholded firing laws. For a common sigmoid bound `L`
and nonnegative gains `βₑ,βᵢ`, the two slopes are `βₑ L` and `βᵢ L`. -/
def Circuit.gain (N : Circuit) : ℝ := max (N.firing false).slope (N.firing true).slope

/-- For two laws obtained from one differentiable sigmoid into `[0,1]` with nonnegative bounded
derivative, actual steepnesses `βₑ, βᵢ ≥ 0` and arbitrary thresholds, the gain in the finite-time
estimate is `max(βₑ,βᵢ) sup S'`. No small-gain replacement of the exponential is involved. -/
theorem Circuit.gain_of_common_sigmoid (N : Circuit) (S : ℝ → ℝ) (β : Bool → ℝ≥0)
    (θ : Bool → ℝ) (h : ∀ x, S x ∈ Icc 0 1) (hd : Differentiable ℝ S)
    (hn : ∀ x, 0 ≤ deriv S x) (hb : BddAbove (Set.range (deriv S)))
    (hf : ∀ p, N.firing p = FiringLaw.ofDerivative S (β p) (θ p) h hd hn hb) :
    N.gain = max (β false : ℝ) (β true : ℝ) * sSup (Set.range (deriv S)) := by
  have hL : 0 ≤ sSup (Set.range (deriv S)) := (hn 0).trans (le_csSup hb (mem_range_self 0))
  simp only [gain, hf, FiringLaw.ofDerivative, FiringLaw.ofSigmoid]
  exact (max_mul_of_nonneg _ _ hL).symm

private theorem Circuit.defect_nonneg (N : Circuit) (p : Bool) : 0 ≤ N.defect p :=
  add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)

private theorem Circuit.gain_nonneg (N : Circuit) : 0 ≤ N.gain := by
  unfold gain
  positivity

private theorem Circuit.drive_difference (N : Circuit) (u v : Bool → Site →ᵇ ℝ) (p : Bool)
    (z : Site) : |N.drive false u p z - N.drive true v p z| ≤
      N.defect p + N.gain * separation u v := by
  have he := (N.kernel false p).input_difference (N.firing false) (u false) (v false) z
  have hi := (N.kernel true p).input_difference (N.firing true) (u true) (v true) z
  have hg₁ : ((N.firing false).slope : ℝ) ≤ N.gain := by simp [gain]
  have hg₂ : ((N.firing true).slope : ℝ) ≤ N.gain := by simp [gain]
  unfold drive
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  unfold defect separation
  linarith [mul_le_mul_of_nonneg_right hg₁ (dist_nonneg (x := u false) (y := v false)),
    mul_le_mul_of_nonneg_right hg₂ (dist_nonneg (x := u true) (y := v true)),
    mul_add N.gain (dist (u false) (v false)) (dist (u true) (v true))]

private theorem separation_cont {N : Circuit} {T : ℝ} {u v : ℝ → Bool → Site →ᵇ ℝ}
    (hu : N.IsMild false T u) (hv : N.IsMild true T v) :
    ContinuousOn (fun s => separation (u s) (v s)) (Icc 0 T) :=
  fun _ ht => (((hu.continuous false) _ ht).dist ((hv.continuous false) _ ht)).add
    (((hu.continuous true) _ ht).dist ((hv.continuous true) _ ht))

private theorem component_comparison {N : Circuit} {T t : ℝ} {u v : ℝ → Bool → Site →ᵇ ℝ}
    (hu : N.IsMild false T u) (hv : N.IsMild true T v) (ht : t ∈ Icc 0 T) (p : Bool) :
    dist (u t p) (v t p) ≤ dist (u 0 p) (v 0 p) + N.speed p *
      (t * N.defect p + N.gain * ∫ s in (0 : ℝ)..t, separation (u s) (v s)) := by
  let r := N.speed p
  let B := fun s => N.defect p + N.gain * separation (u s) (v s)
  have hI : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hD : IntervalIntegrable (fun s => separation (u s) (v s)) volume 0 t :=
    ((separation_cont hu hv).mono hI).intervalIntegrable
  have hB : ContinuousOn B (uIcc 0 t) := continuousOn_const.add
    (continuousOn_const.mul ((separation_cont hu hv).mono hI))
  have hr := (N.speed_pos p).le
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro z
  let W := fun s => r * exp (r * (s - t))
  let F := fun s => W s * N.drive false (u s) p z
  let G := fun s => W s * N.drive true (v s) p z
  have hJ : |∫ s in (0 : ℝ)..t, F s - G s| ≤ ∫ s in (0 : ℝ)..t, r * B s := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _
      ((continuousOn_const.mul hB).intervalIntegrable)
    filter_upwards with s hs
    have hW : 0 ≤ W s := mul_nonneg hr (exp_pos _).le
    have hWr : W s ≤ r := mul_le_of_le_one_right hr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hs.2)))
    change |W s * _ - W s * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hW]
    exact mul_le_mul hWr (N.drive_difference (u s) (v s) p z) (abs_nonneg _) hr
  have hJ' : |(∫ s in (0 : ℝ)..t, F s) - ∫ s in (0 : ℝ)..t, G s| ≤
      r * (t * N.defect p + N.gain * ∫ s in (0 : ℝ)..t, separation (u s) (v s)) := by
    rw [intervalIntegral.integral_sub (hu.integrable p t ht z) (hv.integrable p t ht z)] at hJ
    simpa [B, intervalIntegral.integral_add intervalIntegrable_const (hD.const_mul N.gain)] using hJ
  have hA : |exp (-r * t) * (u 0 p z - v 0 p z)| ≤ dist (u 0 p) (v 0 p) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) ht.1))).trans
        (BoundedContinuousFunction.dist_coe_le_dist (f := u 0 p) (g := v 0 p) z)
  change |u t p z - v t p z| ≤ _
  rw [hu.eqn p t ht z, hv.eqn p t ht z, add_sub_add_comm, ← mul_sub]
  exact (abs_add_le _ _).trans (add_le_add hA hJ')

/-- Net input in the line system: the excitatory line convolution minus the inhibitory one.
Each kernel is the Haar probability average on integrable phase slices (Lebesgue-almost every
displacement) and zero on nonintegrable slices. -/
def Circuit.lineDrive (N : Circuit) (v : Bool → ℝ →ᵇ ℝ) (p : Bool) (x : ℝ) : ℝ :=
  convolution (N.kernel false p).mean (fun y => (N.firing false).rate (v false y))
    (ContinuousLinearMap.mul ℝ ℝ) volume x -
  convolution (N.kernel true p).mean (fun y => (N.firing true).rate (v true y))
    (ContinuousLinearMap.mul ℝ ℝ) volume x

/-- The one-dimensional mild equation uses ordinary line convolutions. The kernels are Haar
probability averages on integrable phase slices and zero on the null set of displacements with
nonintegrable slices. Both potentials are sup-norm continuous on `[0,T]`, with integrable
Duhamel integrands. -/
structure Circuit.IsLineMild (N : Circuit) (T : ℝ) (v : ℝ → Bool → ℝ →ᵇ ℝ) : Prop where
  continuous : ∀ p, ContinuousOn (fun t => v t p) (Icc 0 T)
  integrable : ∀ p t, t ∈ Icc 0 T → ∀ x, IntervalIntegrable (fun s =>
    N.speed p * exp (N.speed p * (s - t)) * N.lineDrive (v s) p x) volume 0 t
  eqn : ∀ p t, t ∈ Icc 0 T → ∀ x, v t p x = exp (-N.speed p * t) * v 0 p x +
    ∫ s in (0 : ℝ)..t, N.speed p * exp (N.speed p * (s - t)) * N.lineDrive (v s) p x

/-- A norm-continuous mild solution of the line equations lifts to a mild solution on the line
times the unit circle. Both systems use the same representative of each Haar probability fiber
mean: its finite value on integrable slices, zero on nonintegrable slices (a spatial null set). -/
theorem Circuit.IsLineMild.lift {N : Circuit} {T : ℝ} {v : ℝ → Bool → ℝ →ᵇ ℝ}
    (hv : N.IsLineMild T v) : N.IsMild true T (fun s p => liftLine (v s p)) where
  continuous p := (BoundedContinuousFunction.continuous_compContinuous
    (g := ⟨Prod.fst, continuous_fst⟩)).comp_continuousOn (hv.continuous p)
  integrable p t ht z := by
    simpa only [drive, Projection.mean_input_lift, lineDrive] using hv.integrable p t ht z.1
  eqn p t ht z := by
    simp only [drive, Projection.mean_input_lift]
    exact hv.eqn p t ht z.1

/-- **Finite-time mean-kernel estimate.** Compare sup-norm continuous mild solutions of the
two-scale excitatory-minus-inhibitory field and its line system on `[0,T]`, `T ≥ 0`. The
nonnegative scaled kernels have unit mass for Lebesgue times Haar probability; their line
representatives are Haar averages on integrable phase slices and zero on the Lebesgue-null set
of nonintegrable slices. Let `Lₑ,Lᵢ` bound the Lipschitz constants of the rates into `[0,1]`.
The sum of component sup distances is at most its initial value plus `T` times the sum of incoming
L¹ kernel errors weighted by inverse decay times `1,1/τ`, all multiplied by
`exp((1 + 1/τ) · max(Lₑ,Lᵢ) · T)`, with `τ > 0`. Initial fields need not agree.
Kolodina et al., Theorem 1, equations (17)–(19). -/
theorem finite_time_mean_kernel {N : Circuit} {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → Bool → Site →ᵇ ℝ} {v : ℝ → Bool → ℝ →ᵇ ℝ}
    (hu : N.IsMild false T u) (hv : N.IsLineMild T v) :
    let D := fun s => separation (u s) (fun p => liftLine (v s p))
    D T ≤ (D 0 + (N.defect false + N.tau⁻¹ * N.defect true) * T) *
      exp (((1 + N.tau⁻¹) * N.gain) * T) := by
  intro D
  have hw := hv.lift
  have hD : ContinuousOn D (Icc 0 T) := separation_cont hu hw
  have hi := (inv_pos.mpr N.tau_pos).le
  have hA : 0 ≤ N.defect false + N.tau⁻¹ * N.defect true :=
    add_nonneg (N.defect_nonneg false) (mul_nonneg hi (N.defect_nonneg true))
  apply MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral
    (mul_nonneg (by linarith : 0 ≤ 1 + N.tau⁻¹) N.gain_nonneg) hD.integrableOn_Icc
    (fun _ _ => add_nonneg dist_nonneg dist_nonneg) _ T ⟨hT, le_rfl⟩
  intro t ht
  have he := component_comparison hu hw ht false
  have hi' := component_comparison hu hw ht true
  simp only [Circuit.speed, Bool.false_eq_true, ↓reduceIte, one_mul] at he hi'
  calc
    D t ≤ _ := add_le_add he hi'
    _ = D 0 + (N.defect false + N.tau⁻¹ * N.defect true) * t +
        ((1 + N.tau⁻¹) * N.gain) * ∫ s in (0 : ℝ)..t, D s := by dsimp [D, separation]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht.2 hA]

end Domains.Biology.Neuroscience.HomogenizedField
