/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import MathlibExt.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# The Kantorovich–Rubinstein misfit between signed integrable signals

For a nonempty compact set `Ω ⊆ ℝᵈ` with the `ℓ¹` distance `d(x, y) = ∑ |xₖ - yₖ|` and Lebesgue
measure, and a bound `M > 0`, the bounded `1`-Lipschitz ball `BL₁ᴹ(Ω)` consists of the continuous
functions on `Ω` that are `1`-Lipschitz for `d` and bounded by `M`. The Kantorovich–Rubinstein
misfit of two integrable signals `f, g ∈ L¹(Ω)`, which need not be nonnegative or have equal
integrals, is `sup_{φ ∈ BL₁ᴹ(Ω)} ∫ φ (f - g)`. `kantorovichRubinstein_misfit` shows that
`h ↦ sup_{φ} ∫ φ h` is a norm on `L¹(Ω)` bounded by `M ‖h‖₁`, that the supremum is attained by some
`φ`, and that every maximizer, as a continuous linear functional on `L¹(Ω)`, is a subgradient of
`f ↦ J(f, g)`.

## Main definitions

* `MathlibExt.MeasureTheory.KantorovichRubinsteinNorm.l1Dist`: the `ℓ¹` distance on `ℝᵈ`.
* `MathlibExt.MeasureTheory.KantorovichRubinsteinNorm.lebesgueOn`: Lebesgue measure on `Ω`.
* `MathlibExt.MeasureTheory.KantorovichRubinsteinNorm.boundedLipschitzBall`: the ball `BL₁ᴹ(Ω)`.
* `MathlibExt.MeasureTheory.KantorovichRubinsteinNorm.krMisfit` and `krNorm`: the misfit `J(f, g)`
  and the norm `‖h‖_{KR, M} = J(h, 0)`.
* `MathlibExt.MeasureTheory.KantorovichRubinsteinNorm.blPairing`: the functional `h ↦ ∫ φ h`.

## Main results

* `MathlibExt.MeasureTheory.KantorovichRubinsteinNorm.kantorovichRubinstein_misfit`: the norm
  property, attainment of the supremum and the subgradient property.

## Implementation notes

`ℝᵈ` is `Fin d → ℝ`, whose default distance in Lean is the supremum distance, so the `ℓ¹` distance
is written out as `l1Dist`. `Ω` is a subtype with the measure `lebesgueOn Ω`, the pullback of
Lebesgue measure along the inclusion, which is Lebesgue measure on `Ω` for a measurable (here
compact) `Ω`; `L¹(Ω)` is `Lp ℝ 1 (lebesgueOn Ω)`. The supremum is a real supremum: it is `0` for an
empty or unbounded set in Lean, and neither happens for `M > 0` (the ball contains `0`, and the
pairings are bounded by `M ‖h‖₁`). Integrals are Bochner integrals, which are `0` for a function
that is not integrable; the integrands here are integrable because one factor is a bounded
continuous function and the other is in `L¹`.

## References

* [L. Métivier, R. Brossier, Q. Mérigot, E. Oudet and J. Virieux, *Measuring the misfit between
  seismograms using an optimal transport distance: application to full waveform inversion*,
  submitted version (§2.1, equations (4)–(10), pp. 11–12)][metivier2016measuring]
* [L. Métivier, R. Brossier, Q. Mérigot, E. Oudet and J. Virieux, *An optimal transport approach
  for seismic tomography: application to 3D full waveform inversion*, authors' manuscript of
  Inverse Problems 32(11), 115008 (2016) (§2, equations (22) and (23), p. 7; §4.2, equations
  (69)–(71), p. 13)][metivier2016optimal]
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace MathlibExt.MeasureTheory.KantorovichRubinsteinNorm

variable {d : ℕ}

/-- **The `ℓ¹` distance.** `l1Dist x y = ∑ k, |x k - y k|` for `x, y : Fin d → ℝ`. It is written
out because the default distance on `Fin d → ℝ` in Lean is the supremum distance.

Source: [L. Métivier et al., *Measuring the misfit between seismograms using an optimal transport
distance* (§2.1, equations (4) and (6), p. 11 of the submitted version)][metivier2016measuring],
the `ℓ¹` norm on `ℝᵈ` and the `1`-Lipschitz condition `|φ(x) - φ(y)| ≤ ‖x - y‖₁`. -/
def l1Dist (x y : Fin d → ℝ) : ℝ := ∑ k, |x k - y k|

/-- **The `ℓ¹` distance is the distance of `PiLp 1`.** `l1Dist x y` is the distance of `x` and `y`
in Mathlib's `ℓ¹` product space `PiLp 1 (fun _ : Fin d => ℝ)`.

Source: derived here from `PiLp.dist_eq_of_L1`; [L. Métivier et al., *Measuring the misfit between
seismograms using an optimal transport distance* (§2.1, equation (4), p. 11 of the submitted
version)][metivier2016measuring] defines the `ℓ¹` norm `‖x‖₁ = ∑ᵢ |xᵢ|` on `ℝᵈ`. -/
theorem l1Dist_eq_dist (x y : Fin d → ℝ) :
    l1Dist x y = dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) := by
  rw [PiLp.dist_eq_of_L1]
  simp [l1Dist, Real.dist_eq]

/-- **Lebesgue measure on `Ω`.** The measure on the subtype `Ω ⊆ ℝᵈ` that is the pullback of the
Lebesgue measure on `ℝᵈ` along the inclusion. For a measurable set `Ω`, in particular a compact
one, it is Lebesgue measure restricted to `Ω`, transported to the subtype
(`MeasureTheory.integral_subtype_comap`); for a set that is not null-measurable the pullback is
the zero measure. It is the volume of Mathlib's `MeasureTheory.Measure.Subtype.measureSpace`,
which is not a global instance.

Source: derived here; [L. Métivier et al., *Measuring the misfit between seismograms using an
optimal transport distance* (§2.1, equation (10), p. 12 of the submitted
version)][metivier2016measuring] integrates `dx` over the domain, which the theorem page takes to
be Lebesgue measure on `Ω`. -/
noncomputable abbrev lebesgueOn (Ω : Set (Fin d → ℝ)) : Measure Ω :=
  Measure.comap Subtype.val volume

/-- **The bounded `1`-Lipschitz ball.** `boundedLipschitzBall Ω M` is the set `BL₁ᴹ(Ω)` of the
continuous functions `φ : Ω → ℝ` with `|φ x - φ y| ≤ l1Dist x y` for all `x, y ∈ Ω` and
`|φ x| ≤ M` for all `x ∈ Ω`, that is, `‖φ‖∞ ≤ M`
(`mem_boundedLipschitzBall_iff_norm_le` for compact `Ω`). It is empty when `Ω` is nonempty and
`M < 0`.

Source: [L. Métivier et al., *An optimal transport approach for seismic tomography*, authors'
manuscript (§2, equations (22) and (23), p. 7)][metivier2016optimal], where the `1`-Lipschitz
functions for the `ℓ¹` distance with `‖φ‖∞ ≤ λ` are denoted `BLip₁,λ`; and [L. Métivier et al.,
*Measuring the misfit between seismograms using an optimal transport distance* (§2.1, equations (9)
and (10), p. 12 of the submitted version)][metivier2016measuring], where the bound is
`∃ c > 0, ∀ x, |φ x| ≤ c`. -/
def boundedLipschitzBall (Ω : Set (Fin d → ℝ)) (M : ℝ) : Set C(Ω, ℝ) :=
  {φ | (∀ x y : Ω, |φ x - φ y| ≤ l1Dist (x : Fin d → ℝ) y) ∧ ∀ x, |φ x| ≤ M}

/-- **The Kantorovich–Rubinstein misfit.** `krMisfit Ω M f g` is
`sup_{φ ∈ BL₁ᴹ(Ω)} ∫ φ (f - g) dx` for `f, g ∈ L¹(Ω)`. It is a real supremum, `0` when the ball is
empty (`Ω` nonempty and `M < 0`); for compact `Ω` and `M > 0` it is at most `M ‖f - g‖₁` and
attained (`kantorovichRubinstein_misfit`).

Source: [L. Métivier et al., *Measuring the misfit between seismograms using an optimal transport
distance* (§2.1, equation (10), p. 12 of the submitted version)][metivier2016measuring], which
writes the maximum `max_{ϕ ∈ BLip₁} ∫ ϕ(x) (f(x) - g(x)) dx` for functions `f, g` on `X ⊂ ℝᵈ`; and
[L. Métivier et al., *An optimal transport approach for seismic tomography*, authors' manuscript
(§2, equation (22), p. 7)][metivier2016optimal]. -/
noncomputable def krMisfit (Ω : Set (Fin d → ℝ)) (M : ℝ) (f g : Lp ℝ 1 (lebesgueOn Ω)) : ℝ :=
  ⨆ φ : boundedLipschitzBall Ω M, ∫ x, φ.1 x * (f x - g x) ∂(lebesgueOn Ω)

/-- **The Kantorovich–Rubinstein norm.** `krNorm Ω M h = krMisfit Ω M h 0` is
`sup_{φ ∈ BL₁ᴹ(Ω)} ∫ φ h`, so that `krMisfit Ω M f g = krNorm Ω M (f - g)`
(`kantorovichRubinstein_misfit`).

Source: [L. Métivier et al., *An optimal transport approach for seismic tomography*, authors'
manuscript (§2, p. 7)][metivier2016optimal], which says that (22) with the `ℓ¹` distance (23)
corresponds to the definition of the KR norm of Bogachev (2007) on Radon measures; the norm on
`L¹(Ω)` is written `‖·‖_{KR, M}` on the theorem page. -/
noncomputable def krNorm (Ω : Set (Fin d → ℝ)) (M : ℝ) (h : Lp ℝ 1 (lebesgueOn Ω)) : ℝ :=
  krMisfit Ω M h 0

/-- **The pairing with a continuous function.** `pairing φ h = ∫ φ h dx` for a continuous
function `φ` on `Ω` and `h ∈ L¹(Ω)`, the quantity whose supremum over the ball is the misfit. It is
a Bochner integral, which is `0` when `φ h` is not integrable; for a bounded `φ` it is integrable.

Source: derived here; [L. Métivier et al., *Measuring the misfit between seismograms using an
optimal transport distance* (§2.1, equation (10), p. 12 of the submitted
version)][metivier2016measuring] writes the integral `∫ ϕ(x) (f(x) - g(x)) dx`, which is
`pairing ϕ (f - g)`. -/
noncomputable def pairing {Ω : Set (Fin d → ℝ)} (φ : C(Ω, ℝ)) (h : Lp ℝ 1 (lebesgueOn Ω)) : ℝ :=
  ∫ x, φ x * h x ∂(lebesgueOn Ω)

variable {Ω : Set (Fin d → ℝ)} {M : ℝ}

/-- A bounded continuous function times an `L¹` function is integrable.

Proved here; the source has no such statement. -/
private theorem integrable_mul (φ : C(Ω, ℝ)) {C : ℝ} (hφ : ∀ x, |φ x| ≤ C)
    (h : Lp ℝ 1 (lebesgueOn Ω)) : Integrable (fun x => φ x * h x) (lebesgueOn Ω) := by
  have hh : Integrable (h : Ω → ℝ) (lebesgueOn Ω) := L1.integrable_coeFn h
  exact hh.bdd_mul φ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hφ x)

/-- The pairing of a function bounded by `C` with `h` is at most `C ‖h‖₁` in absolute value.

Proved here; the source has no such statement. -/
private theorem abs_pairing_le {φ : C(Ω, ℝ)} {C : ℝ} (hφ : ∀ x, |φ x| ≤ C)
    (h : Lp ℝ 1 (lebesgueOn Ω)) : |pairing φ h| ≤ C * ‖h‖ := by
  have hh : Integrable (h : Ω → ℝ) (lebesgueOn Ω) := L1.integrable_coeFn h
  have hint := integrable_mul φ hφ h
  unfold pairing
  calc |∫ x, φ x * h x ∂(lebesgueOn Ω)| ≤ ∫ x, ‖φ x * h x‖ ∂(lebesgueOn Ω) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := lebesgueOn Ω) (fun x => φ x * h x)
    _ ≤ ∫ x, C * ‖h x‖ ∂(lebesgueOn Ω) := by
        refine integral_mono hint.norm (hh.norm.const_mul C) fun x => ?_
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg _)
    _ = C * ‖h‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

/-- The pairing is additive in `h` for a bounded `φ`.

Proved here; the source has no such statement. -/
private theorem pairing_add {φ : C(Ω, ℝ)} {C : ℝ} (hφ : ∀ x, |φ x| ≤ C)
    (h₁ h₂ : Lp ℝ 1 (lebesgueOn Ω)) : pairing φ (h₁ + h₂) = pairing φ h₁ + pairing φ h₂ := by
  unfold pairing
  rw [← integral_add (integrable_mul φ hφ h₁) (integrable_mul φ hφ h₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
  simp only [hx, Pi.add_apply, mul_add]

/-- The pairing is homogeneous in `h`.

Proved here; the source has no such statement. -/
private theorem pairing_smul (φ : C(Ω, ℝ)) (c : ℝ) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    pairing φ (c • h) = c * pairing φ h := by
  unfold pairing
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c h] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul]
  ring

/-- The pairing with `-φ` is the negative of the pairing with `φ`.

Proved here; the source has no such statement. -/
private theorem pairing_neg_left (φ : C(Ω, ℝ)) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    pairing (-φ) h = - pairing φ h := by
  unfold pairing
  rw [← integral_neg]
  simp

/-- The pairing with `-h` is the negative of the pairing with `h`.

Proved here; the source has no such statement. -/
private theorem pairing_neg_right (φ : C(Ω, ℝ)) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    pairing φ (-h) = - pairing φ h := by
  rw [← neg_one_smul ℝ h, pairing_smul]
  ring

/-- **The ball is the `1`-Lipschitz functions of supremum norm at most `M`.** On a compact set and
for `M ≥ 0`, a continuous function is bounded by `M` pointwise exactly when its supremum norm is.
So `boundedLipschitzBall` is the set of `1`-Lipschitz functions with `‖φ‖∞ ≤ M`.

Source: derived here; [L. Métivier et al., *An optimal transport approach for seismic tomography*,
authors' manuscript (§2, equation (22), p. 7)][metivier2016optimal] writes the bound as
`‖ϕ‖∞ ≤ λ`. -/
theorem mem_boundedLipschitzBall_iff_norm_le [CompactSpace Ω] (hM : 0 ≤ M) (φ : C(Ω, ℝ)) :
    φ ∈ boundedLipschitzBall Ω M ↔
      (∀ x y : Ω, |φ x - φ y| ≤ l1Dist (x : Fin d → ℝ) y) ∧ ‖φ‖ ≤ M := by
  rw [boundedLipschitzBall, Set.mem_ofPred_eq, ContinuousMap.norm_le φ hM]
  simp only [Real.norm_eq_abs]

/-- **The pairing as a continuous linear functional.** For `φ ∈ BL₁ᴹ(Ω)`, `blPairing Ω M φ` is the
continuous linear functional `h ↦ ∫ φ h dx` on `L¹(Ω)`, of norm at most `M` when `M ≥ 0`. For
compact `Ω` and `M > 0`, by the last claim of `kantorovichRubinstein_misfit` it is a subgradient of
the misfit when `φ` is a maximizer, which is the adjoint source of the theorem page.

Source: derived here; in [L. Métivier et al., *An optimal transport approach for seismic
tomography*, authors' manuscript (§4.2, equations (70) and (71), p. 13)][metivier2016optimal] the
maximizer `ϕ` gives the source term `-Rᵀ ϕ` of the adjoint equation. -/
@[no_expose]
noncomputable def blPairing (Ω : Set (Fin d → ℝ)) (M : ℝ) (φ : boundedLipschitzBall Ω M) :
    Lp ℝ 1 (lebesgueOn Ω) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := pairing φ.1
      map_add' := pairing_add φ.2.2
      map_smul' := fun c h => by simpa using pairing_smul φ.1 c h }
    M fun h => by simpa [Real.norm_eq_abs] using abs_pairing_le φ.2.2 h

/-- **Formula for the pairing functional.** The functional `blPairing Ω M φ` is `h ↦ ∫ φ h dx`.

Source: derived here from the definition of `blPairing`; [L. Métivier et al., *An optimal transport
approach for seismic tomography*, authors' manuscript (§4.2, equations (69) and
(70), p. 13)][metivier2016optimal] write the source term as the derivative of
`max ∫ ϕ (Rp - dobs)` with respect to `p`. -/
theorem blPairing_apply (φ : boundedLipschitzBall Ω M) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    blPairing Ω M φ h = ∫ x, φ.1 x * h x ∂(lebesgueOn Ω) := by
  rfl

/-- The supremum defining `krMisfit` is the supremum of the pairings of the difference.

Proved here; the source has no such statement. -/
private theorem krMisfit_eq (f g : Lp ℝ 1 (lebesgueOn Ω)) :
    krMisfit Ω M f g = ⨆ φ : boundedLipschitzBall Ω M, pairing φ.1 (f - g) := by
  unfold krMisfit
  refine iSup_congr fun φ => ?_
  unfold pairing
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  simp only [hx, Pi.sub_apply]

/-- The norm is the supremum of the pairings.

Proved here; the source has no such statement. -/
private theorem krNorm_eq (h : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M h = ⨆ φ : boundedLipschitzBall Ω M, pairing φ.1 h := by
  rw [krNorm, krMisfit_eq, sub_zero]

/-- The zero function is in the ball when `M ≥ 0`.

Proved here; the source has no such statement. -/
private theorem zero_mem_ball (hM : 0 ≤ M) : (0 : C(Ω, ℝ)) ∈ boundedLipschitzBall Ω M := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [ContinuousMap.zero_apply, sub_zero, abs_zero, l1Dist]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  · simpa using hM

/-- The ball is symmetric: `-φ` is in it when `φ` is.

Proved here; the source has no such statement. -/
private theorem neg_mem_ball {φ : C(Ω, ℝ)} (h : φ ∈ boundedLipschitzBall Ω M) :
    -φ ∈ boundedLipschitzBall Ω M := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm]
    exact h.1 x y
  · simpa using h.2 x

/-- The pairings with the elements of the ball are bounded above by `M ‖h‖₁`.

Proved here; the source has no such statement. -/
private theorem bddAbove_pairing (h : Lp ℝ 1 (lebesgueOn Ω)) :
    BddAbove (Set.range fun φ : boundedLipschitzBall Ω M => pairing φ.1 h) := by
  refine ⟨M * ‖h‖, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact (le_abs_self _).trans (abs_pairing_le φ.2.2 h)

/-- Each pairing with an element of the ball is at most the norm.

Proved here; the source has no such statement. -/
private theorem pairing_le_krNorm {φ : C(Ω, ℝ)} (hφ : φ ∈ boundedLipschitzBall Ω M)
    (h : Lp ℝ 1 (lebesgueOn Ω)) : pairing φ h ≤ krNorm Ω M h := by
  rw [krNorm_eq]
  exact le_ciSup (f := fun ψ : boundedLipschitzBall Ω M => pairing ψ.1 h) (bddAbove_pairing h)
    ⟨φ, hφ⟩

/-- The norm is nonnegative.

Proved here; the source has no such statement. -/
private theorem krNorm_nonneg (hM : 0 ≤ M) (h : Lp ℝ 1 (lebesgueOn Ω)) : 0 ≤ krNorm Ω M h := by
  have := pairing_le_krNorm (zero_mem_ball hM) h
  simpa [pairing] using this

/-- The norm is at most `M ‖h‖₁`: the supremum is finite.

Proved here; the source has no such statement. -/
private theorem krNorm_le (hM : 0 ≤ M) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M h ≤ M * ‖h‖ := by
  rw [krNorm_eq]
  have : Nonempty (boundedLipschitzBall Ω M) := ⟨⟨0, zero_mem_ball hM⟩⟩
  exact ciSup_le fun φ => (le_abs_self _).trans (abs_pairing_le φ.2.2 h)

/-- The norm of `-k` is at most the norm of `k`.

Proved here; the source has no such statement. -/
private theorem krNorm_neg_le (hM : 0 ≤ M) (k : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M (-k) ≤ krNorm Ω M k := by
  rw [krNorm_eq (M := M) (-k)]
  have : Nonempty (boundedLipschitzBall Ω M) := ⟨⟨0, zero_mem_ball hM⟩⟩
  refine ciSup_le fun φ => ?_
  calc pairing φ.1 (-k) = pairing (-φ.1) k := by rw [pairing_neg_right, pairing_neg_left]
    _ ≤ krNorm Ω M k := pairing_le_krNorm (neg_mem_ball φ.2) k

/-- The norm of `-h` is the norm of `h`.

Proved here; the source has no such statement. -/
private theorem krNorm_neg (hM : 0 ≤ M) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M (-h) = krNorm Ω M h :=
  le_antisymm (krNorm_neg_le hM h) (by simpa using krNorm_neg_le hM (-h))

/-- The norm is homogeneous for nonnegative scalars.

Proved here; the source has no such statement. -/
private theorem krNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M (c • h) = c * krNorm Ω M h := by
  rw [krNorm_eq, krNorm_eq, Real.mul_iSup_of_nonneg hc]
  refine iSup_congr fun φ => ?_
  rw [pairing_smul]

/-- The norm is absolutely homogeneous.

Proved here; the source has no such statement. -/
private theorem krNorm_smul (hM : 0 ≤ M) (c : ℝ) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M (c • h) = |c| * krNorm Ω M h := by
  rcases le_total 0 c with hc | hc
  · rw [krNorm_smul_of_nonneg hc, abs_of_nonneg hc]
  · have : c • h = (-c) • (-h) := by simp
    rw [this, krNorm_smul_of_nonneg (neg_nonneg.mpr hc), krNorm_neg hM, abs_of_nonpos hc]

/-- The norm satisfies the triangle inequality.

Proved here; the source has no such statement. -/
private theorem krNorm_add_le (hM : 0 ≤ M) (h k : Lp ℝ 1 (lebesgueOn Ω)) :
    krNorm Ω M (h + k) ≤ krNorm Ω M h + krNorm Ω M k := by
  rw [krNorm_eq (M := M) (h + k)]
  have : Nonempty (boundedLipschitzBall Ω M) := ⟨⟨0, zero_mem_ball hM⟩⟩
  refine ciSup_le fun φ => ?_
  rw [pairing_add φ.2.2]
  exact add_le_add (pairing_le_krNorm φ.2 h) (pairing_le_krNorm φ.2 k)

/-- The misfit is the norm of the difference.

Proved here; the source has no such statement. -/
private theorem krMisfit_eq_krNorm_sub (f g : Lp ℝ 1 (lebesgueOn Ω)) :
    krMisfit Ω M f g = krNorm Ω M (f - g) := by
  rw [krMisfit_eq, krNorm_eq]

/-- The `ℓ¹` distance dominates the supremum distance.

Proved here; the source has no such statement. -/
private theorem dist_le_l1Dist (x y : Fin d → ℝ) : dist x y ≤ l1Dist x y := by
  refine (dist_pi_le_iff (Finset.sum_nonneg fun k _ => abs_nonneg _)).2 fun k => ?_
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun k => |x k - y k|) (fun k _ => abs_nonneg _)
    (Finset.mem_univ k)

/-- The elements of the ball are `d`-Lipschitz for the supremum distance.

Proved here; the source has no such statement. -/
private theorem lipschitzWith_of_mem {φ : C(Ω, ℝ)} (h : φ ∈ boundedLipschitzBall Ω M) :
    LipschitzWith d φ := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  refine (h.1 x y).trans ?_
  unfold l1Dist
  calc ∑ k, |(x : Fin d → ℝ) k - (y : Fin d → ℝ) k|
      ≤ ∑ _k : Fin d, dist x y := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Real.dist_eq]
        exact dist_le_pi_dist (x : Fin d → ℝ) (y : Fin d → ℝ) k
    _ = d * dist x y := by simp

/-- The pointwise conditions of the ball define a closed set of functions.

Proved here; the source has no such statement. -/
private theorem isClosed_pointwise_ball (M : ℝ) :
    IsClosed {f : Ω → ℝ | (∀ x y : Ω, |f x - f y| ≤ l1Dist (x : Fin d → ℝ) y) ∧
      ∀ x, |f x| ≤ M} := by
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · have : {f : Ω → ℝ | ∀ x y : Ω, |f x - f y| ≤ l1Dist (x : Fin d → ℝ) y} =
        ⋂ x : Ω, ⋂ y : Ω, {f : Ω → ℝ | |f x - f y| ≤ l1Dist (x : Fin d → ℝ) y} := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (by fun_prop) continuous_const
  · have : {f : Ω → ℝ | ∀ x : Ω, |f x| ≤ M} = ⋂ x : Ω, {f : Ω → ℝ | |f x| ≤ M} := by
      ext f; simp
    rw [this]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const

/-- **Compactness of the ball** (Arzelà–Ascoli). `BL₁ᴹ(Ω)` is compact in `C(Ω)` for the
compact-open topology, which for a compact `Ω` is the topology of the supremum norm: it is
equicontinuous, and pointwise it is a closed subset of a product of intervals.

Proved here with `ArzelaAscoli.isCompact_of_equicontinuous`; the page's proof says only "compact
in `C(Ω)` by Arzelà–Ascoli", and the sources do not discuss compactness. -/
private theorem isCompact_ball : IsCompact (boundedLipschitzBall Ω M) := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have hbox : IsCompact (Set.pi Set.univ fun _ : Ω => Set.Icc (-M) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hA : IsCompact {f : Ω → ℝ | (∀ x y : Ω, |f x - f y| ≤ l1Dist (x : Fin d → ℝ) y) ∧
        ∀ x, |f x| ≤ M} := by
      refine hbox.of_isClosed_subset (isClosed_pointwise_ball M) ?_
      rintro f ⟨-, hb⟩ x -
      exact abs_le.mp (hb x)
    convert hA using 1
    ext f
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hf
      have hlip : LipschitzWith d f := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Real.dist_eq]
        refine (hf.1 x y).trans ?_
        unfold l1Dist
        calc ∑ k, |(x : Fin d → ℝ) k - (y : Fin d → ℝ) k|
            ≤ ∑ _k : Fin d, dist x y := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← Real.dist_eq]
              exact dist_le_pi_dist (x : Fin d → ℝ) (y : Fin d → ℝ) k
          _ = d * dist x y := by simp
      exact ⟨⟨f, hlip.continuous⟩, hf, rfl⟩
  · exact (LipschitzWith.uniformEquicontinuous (fun φ : boundedLipschitzBall Ω M => (φ.1 : Ω → ℝ))
      d fun φ => lipschitzWith_of_mem φ.2).equicontinuous

/-- The pairing is linear in the function.

Proved here; the source has no such statement. -/
private theorem pairing_sub_left [CompactSpace Ω] (φ ψ : C(Ω, ℝ)) (h : Lp ℝ 1 (lebesgueOn Ω)) :
    pairing (φ - ψ) h = pairing φ h - pairing ψ h := by
  have h1 := integrable_mul φ (C := ‖φ‖) (fun x => by simpa using φ.norm_coe_le_norm x) h
  have h2 := integrable_mul ψ (C := ‖ψ‖) (fun x => by simpa using ψ.norm_coe_le_norm x) h
  unfold pairing
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [sub_mul]

/-- The pairing is continuous in the function for the supremum norm.

Proved here; the source has no such statement. -/
private theorem continuous_pairing [CompactSpace Ω] (h : Lp ℝ 1 (lebesgueOn Ω)) :
    Continuous fun φ : C(Ω, ℝ) => pairing φ h := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖h‖₊) fun φ ψ => ?_).continuous
  rw [Real.dist_eq, ← pairing_sub_left, dist_eq_norm, coe_nnNorm, mul_comm]
  exact abs_pairing_le (fun x => by simpa using (φ - ψ).norm_coe_le_norm x) h

/-- **Attainment.** On a compact `Ω` the supremum defining the norm is attained.

Proved here: the page's proof says that the linear functional attains its supremum on the compact
ball, which is a continuous function on a compact set; the sources do not discuss attainment. -/
private theorem exists_pairing_eq_krNorm [CompactSpace Ω] (hM : 0 ≤ M)
    (h : Lp ℝ 1 (lebesgueOn Ω)) : ∃ φ ∈ boundedLipschitzBall Ω M, pairing φ h = krNorm Ω M h := by
  obtain ⟨φ, hφ, hmax⟩ := isCompact_ball.exists_isMaxOn (s := boundedLipschitzBall Ω M)
    ⟨0, zero_mem_ball hM⟩ (continuous_pairing h).continuousOn
  refine ⟨φ, hφ, le_antisymm (pairing_le_krNorm hφ h) ?_⟩
  rw [krNorm_eq]
  have : Nonempty (boundedLipschitzBall Ω M) := ⟨⟨0, zero_mem_ball hM⟩⟩
  exact ciSup_le fun ψ => isMaxOn_iff.mp hmax ψ.1 ψ.2

/-- A smooth compactly supported function on `ℝᵈ`, multiplied by a small positive constant and
restricted to `Ω`, lies in the ball.

Proved here; the source has no such statement. -/
private theorem exists_scaled_mem_ball (hM : 0 < M) {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) :
    ∃ c : ℝ, 0 < c ∧ ∃ φ : C(Ω, ℝ), (∀ x : Ω, φ x = c * g x) ∧
      φ ∈ boundedLipschitzBall Ω M := by
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hgs (by simp)
  obtain ⟨B, hB⟩ := hgs.exists_bound_of_continuous hg.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.2
  obtain ⟨c, hc1, hc2, hcpos⟩ : ∃ c : ℝ, c ≤ 1 / ((K : ℝ) + 1) ∧ c ≤ M / (B + 1) ∧ 0 < c :=
    ⟨min (1 / ((K : ℝ) + 1)) (M / (B + 1)), min_le_left _ _, min_le_right _ _,
      lt_min (by positivity) (by positivity)⟩
  refine ⟨c, hcpos, ⟨fun x => c * g x,
      continuous_const.mul (hg.continuous.comp continuous_subtype_val)⟩, fun x => rfl, ?_, ?_⟩
  · intro x y
    have hxy := hK.dist_le_mul (x : Fin d → ℝ) (y : Fin d → ℝ)
    rw [Real.dist_eq] at hxy
    change |c * g x - c * g y| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hcpos.le]
    have hd := dist_le_l1Dist (x : Fin d → ℝ) y
    have hl : 0 ≤ l1Dist (x : Fin d → ℝ) y := (dist_nonneg).trans hd
    calc c * |g x - g y| ≤ (1 / ((K : ℝ) + 1)) * ((K : ℝ) * l1Dist (x : Fin d → ℝ) y) := by
          refine mul_le_mul hc1 (hxy.trans ?_) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hd hK0
      _ ≤ l1Dist (x : Fin d → ℝ) y := by
          rw [← mul_assoc, one_div, inv_mul_eq_div]
          have : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          nlinarith
  · intro x
    change |c * g x| ≤ M
    rw [abs_mul, abs_of_nonneg hcpos.le]
    have hgx : |g x| ≤ B := by simpa using hB x
    calc c * |g x| ≤ M / (B + 1) * B := mul_le_mul hc2 hgx (abs_nonneg _) (by positivity)
      _ ≤ M := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith

/-- **Definiteness.** If `h ∈ L¹(Ω)` pairs to zero with every element of the ball, then `h = 0`.
The proof extends `h` by zero to `ℝᵈ` and tests it against smooth compactly supported functions,
which after scaling lie in the ball.

Proved here, with `ae_eq_zero_of_integral_contDiff_smul_eq_zero`; the page's proof says only that
"`BL₁ᴹ(Ω)` spans a dense subspace of `C(Ω)`". -/
private theorem eq_zero_of_forall_pairing_eq_zero (hΩ : IsCompact Ω) (hM : 0 < M)
    (h : Lp ℝ 1 (lebesgueOn Ω)) (h0 : ∀ φ ∈ boundedLipschitzBall Ω M, pairing φ h = 0) :
    h = 0 := by
  classical
  have hmeas : MeasurableSet Ω := hΩ.isClosed.measurableSet
  set F : (Fin d → ℝ) → ℝ := fun x => if hx : x ∈ Ω then h ⟨x, hx⟩ else 0 with hF
  have hFval : ∀ x : Ω, F x = h x := fun x => by simp [hF]
  have hF0 : ∀ x, x ∉ Ω → F x = 0 := fun x hx => by simp [hF, hx]
  have hInt : Integrable F volume := by
    have hOn : IntegrableOn F Ω volume := by
      rw [integrableOn_iff_comap_subtypeVal hmeas]
      have : (F ∘ ((↑) : Ω → Fin d → ℝ)) = h := funext hFval
      rw [this]
      exact L1.integrable_coeFn h
    refine (integrableOn_iff_integrable_of_support_subset (s := Ω) ?_).mp hOn
    intro x hx
    by_contra hxΩ
    exact hx (hF0 x hxΩ)
  have hae : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), F x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hInt.locallyIntegrable fun g hg hgs => ?_
    obtain ⟨c, hc, φ, hφx, hφ⟩ := exists_scaled_mem_ball (Ω := Ω) hM hg hgs
    have hp : pairing φ h = 0 := h0 φ hφ
    have hint : ∫ x : Ω, g x * h x ∂(lebesgueOn Ω) = 0 := by
      have : pairing φ h = c * ∫ x : Ω, g x * h x ∂(lebesgueOn Ω) := by
        unfold pairing
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hφx]
        ring
      rw [this] at hp
      exact (mul_eq_zero.mp hp).resolve_left hc.ne'
    calc ∫ x, g x • F x = ∫ x in Ω, g x * F x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · simp
          · intro x hx
            simp [hF0 x hx]
      _ = ∫ x : Ω, g x * h x ∂(lebesgueOn Ω) := by
          rw [← integral_subtype_comap hmeas (fun x => g x * F x)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [hFval]
      _ = 0 := hint
  have hae' : ∀ᵐ x ∂(lebesgueOn Ω), h x = 0 := by
    have := (ae_restrict_iff_subtype hmeas).mp (ae_restrict_of_ae hae)
    filter_upwards [this] with x hx
    rwa [hFval] at hx
  exact Lp.eq_zero_iff_ae_eq_zero.mpr hae'

/-- **The norm is zero only at zero.** If `krNorm Ω M h = 0` for `h ∈ L¹(Ω)` then `h = 0`.

Proved here; the source has no such statement. -/
private theorem eq_zero_of_krNorm_eq_zero (hΩ : IsCompact Ω) (hM : 0 < M)
    (h : Lp ℝ 1 (lebesgueOn Ω)) (h0 : krNorm Ω M h = 0) : h = 0 := by
  refine eq_zero_of_forall_pairing_eq_zero hΩ hM h fun φ hφ => ?_
  have h1 : pairing φ h ≤ 0 := h0 ▸ pairing_le_krNorm hφ h
  have h2 : pairing (-φ) h ≤ 0 := h0 ▸ pairing_le_krNorm (neg_mem_ball hφ) h
  rw [pairing_neg_left] at h2
  linarith

/-- **The Kantorovich–Rubinstein misfit for signed signals.** Let `Ω ⊆ ℝᵈ` be nonempty and compact,
with the `ℓ¹` distance and Lebesgue measure, and `M > 0`. For `f, g ∈ L¹(Ω)`, not required to be
nonnegative or to have equal integrals, let `J(f, g) = krMisfit Ω M f g`, which is
`sup_{φ ∈ BL₁ᴹ(Ω)} ∫ φ (f - g)`.

1. **Norm property.** `J(f, g) = ‖f - g‖_{KR, M}` with `‖h‖_{KR, M} = krNorm Ω M h`, and
   `‖·‖_{KR, M}` is a norm on `L¹(Ω)`: it is nonnegative, `‖h‖_{KR, M} ≤ M ‖h‖₁` (so the supremum
   is finite), it vanishes only at `h = 0`, it is absolutely homogeneous and it satisfies the
   triangle inequality.
2. **Attainment and subgradient.** For all `f, g` there is a maximizer `φ* ∈ BL₁ᴹ(Ω)` with
   `∫ φ* (f - g) = J(f, g)`, and every maximizer, as the continuous linear functional
   `h ↦ ∫ φ* h` on `L¹(Ω)` (`blPairing`), belongs to the convex subdifferential
   `MetaMathlibExt.convexSubdifferential` of `f' ↦ J(f', g)` at `f`.

The hypothesis that `Ω` is nonempty is not used, as the statement holds trivially for an empty `Ω`;
it is named `_hne`. The dimension `d` is arbitrary, including `0`.

Source: [L. Métivier et al., *Measuring the misfit between seismograms using an optimal transport
distance* (§2.1, equation (10), p. 12 of the submitted version)][metivier2016measuring] defines the
maximum `max_{ϕ ∈ BLip₁} ∫ ϕ (f - g) dx` over the bounded `1`-Lipschitz functions for `ℓ¹`; and
[L. Métivier et al., *An optimal transport approach for seismic tomography*, authors' manuscript
(§2, equations (22) and (23), p. 7; §4.2, equations (69)–(71), p. 13)][metivier2016optimal] says
that this corresponds to the definition of the Kantorovich–Rubinstein norm, which is defined on
Radon measures, and, for the `ϕ` that maximizes, gives the adjoint source `-Rᵀ ϕ` almost
everywhere. The sources do not state or prove the norm property on `L¹(Ω)`, the finiteness bound,
the attainment of the supremum (the first writes a maximum, the second says "we denote by `ϕ` the
solution") or the inclusion in the subdifferential; these are proved here, with
`ArzelaAscoli.isCompact_of_equicontinuous` for attainment and
`ae_eq_zero_of_integral_contDiff_smul_eq_zero` for definiteness. -/
theorem kantorovichRubinstein_misfit (Ω : Set (Fin d → ℝ)) (hΩ : IsCompact Ω)
    (_hne : Ω.Nonempty) (M : ℝ) (hM : 0 < M) :
    ((∀ f g : Lp ℝ 1 (lebesgueOn Ω), krMisfit Ω M f g = krNorm Ω M (f - g)) ∧
      (∀ h : Lp ℝ 1 (lebesgueOn Ω), 0 ≤ krNorm Ω M h ∧ krNorm Ω M h ≤ M * ‖h‖) ∧
      (∀ h : Lp ℝ 1 (lebesgueOn Ω), krNorm Ω M h = 0 ↔ h = 0) ∧
      (∀ (c : ℝ) (h : Lp ℝ 1 (lebesgueOn Ω)), krNorm Ω M (c • h) = |c| * krNorm Ω M h) ∧
      (∀ h k : Lp ℝ 1 (lebesgueOn Ω),
        krNorm Ω M (h + k) ≤ krNorm Ω M h + krNorm Ω M k)) ∧
    (∀ f g : Lp ℝ 1 (lebesgueOn Ω), ∃ φ : boundedLipschitzBall Ω M,
      ∫ x, φ.1 x * (f x - g x) ∂(lebesgueOn Ω) = krMisfit Ω M f g) ∧
    (∀ (f g : Lp ℝ 1 (lebesgueOn Ω)) (φ : boundedLipschitzBall Ω M),
      ∫ x, φ.1 x * (f x - g x) ∂(lebesgueOn Ω) = krMisfit Ω M f g →
        blPairing Ω M φ ∈ MetaMathlibExt.convexSubdifferential
          (fun f' : Lp ℝ 1 (lebesgueOn Ω) => (krMisfit Ω M f' g : EReal)) f) := by
  have hM0 : 0 ≤ M := hM.le
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  refine ⟨⟨krMisfit_eq_krNorm_sub, fun h => ⟨krNorm_nonneg hM0 h, krNorm_le hM0 h⟩,
    fun h => ⟨eq_zero_of_krNorm_eq_zero hΩ hM h, fun h0 => ?_⟩, krNorm_smul hM0,
    krNorm_add_le hM0⟩, fun f g => ?_, fun f g φ hφ => ?_⟩
  · subst h0
    have : krNorm Ω M (0 : Lp ℝ 1 (lebesgueOn Ω)) = 0 := by
      have h1 := krNorm_smul (M := M) hM0 0 (0 : Lp ℝ 1 (lebesgueOn Ω))
      simpa using h1
    exact this
  · obtain ⟨φ, hφ, hp⟩ := exists_pairing_eq_krNorm hM0 (f - g)
    refine ⟨⟨φ, hφ⟩, ?_⟩
    rw [krMisfit_eq_krNorm_sub, ← hp]
    unfold pairing
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with x hx
    simp only [hx, Pi.sub_apply]
  · have hφ' : pairing φ.1 (f - g) = krMisfit Ω M f g := by
      rw [← hφ]
      unfold pairing
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f g] with x hx
      simp only [hx, Pi.sub_apply]
    refine MetaMathlibExt.mem_convexSubdifferential_iff.mpr
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y => ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, blPairing_apply]
    have h1 : pairing φ.1 (y - g) ≤ krMisfit Ω M y g := by
      rw [krMisfit_eq_krNorm_sub]
      exact pairing_le_krNorm φ.2 _
    have h2 : y - g = (f - g) + (y - f) := by abel
    rw [h2, pairing_add φ.2.2, hφ'] at h1
    exact h1

end MathlibExt.MeasureTheory.KantorovichRubinsteinNorm
