/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Physlib.QuantumMechanics.Operators.OneDimension.Momentum
public import Physlib.QuantumMechanics.Operators.OneDimension.Position
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The Einstein–Podolsky–Rosen argument

The ideal EPR state predicts two incompatible observables under alternative remote measurements.

## i. Overview

We use units with Planck's constant `h = 1` (not `ℏ = 1`). The ideal state is the kernel
`δ(y − x − d)`, not a normalizable two-particle wave function. Its contraction against an
Alice measurement bra is translation by `d`. We work with tempered distributions, so that
both point masses and plane waves, and both orders of the canonical commutator, are defined.
Physlib acts on Schwartz test functions. Transposition preserves the sign of position but
reverses the sign of the derivative; the momentum bridge also converts Physlib's units via
`h = 2πℏ`. Thus a momentum bra labelled `p` steers Bob to momentum `−p`.

## ii. Key results

- `kernel_expansions` identifies the position and momentum descriptions of one preparation.
- `conditional_prediction` gives a nonzero eigenstate for each possible remote reading.
- `incompleteness` rules out a single wave function representing both elements of reality,
  under EPR's locality and reality assumptions.

## iii. Table of contents

- A. Operators, units and the EPR kernel
- B. Canonical commutator and incompatible sharp values
- C. Alternative measurements and their predictions
- D. The completeness argument

## iv. References

A. Einstein, B. Podolsky and N. Rosen, “Can Quantum-Mechanical Description of Physical
Reality Be Considered Complete?”, *Physical Review* **47** (1935), 777–780, §§1–2,
[doi:10.1103/PhysRev.47.777](https://doi.org/10.1103/PhysRev.47.777).
-/

@[expose] public noncomputable section

namespace Quantum.EPR

open SchwartzMap TemperedDistribution FourierTransform
open QuantumMechanics.OneDimension
open scoped SchwartzMap

/-! ## A. Operators, units and the EPR kernel -/

/-- Position, multiplication by the coordinate on tempered distributions on the line. -/
def position : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- Momentum `P = (2πi)⁻¹ d/dx` on tempered distributions, in units `h = 1`. -/
def momentum : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • TemperedDistribution.derivCLM ℂ

/-- The EPR kernel as a map from Alice's bra to Bob's conditional ket:
`(steer d T)(φ) = T(x ↦ φ(x + d))`. Both settings use this one kernel. -/
def steer (d : ℝ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (compSubConstCLM ℂ (-d))

private lemma coord_growth : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := by fun_prop

/-- Position on distributions is the transpose of Physlib's Schwartz position operator:
`(Q T)(f) = T(Qₛ f)`. -/
lemma position_apply_eq_transpose (T : 𝓢'(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) :
    position T f = T (positionOperatorSchwartz f) := by
  apply congrArg T
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply coord_growth]

/-- Converting EPR momentum to Physlib's units gives the negative transpose:
`h (P T)(f) = −T(Pₛ f)`, where `h = 2πℏ`. The sign is from the distributional derivative;
Physlib's constant is not assumed to be one. -/
lemma momentum_apply_eq_neg_transpose (T : 𝓢'(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) :
    ((Constants.h : ℝ) : ℂ) * momentum T f = -T (momentumOperatorSchwartz f) := by
  change _ * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * T (-SchwartzMap.derivCLM ℂ ℂ f)) =
    -T ((-Complex.I * ((Constants.ℏ : ℝ) : ℂ)) • SchwartzMap.derivCLM ℂ ℂ f)
  rw [Constants.h_eq_two_pi_hbar, map_neg, map_smul]
  push_cast
  simp only [smul_eq_mul]
  field_simp
  ring_nf
  simp [Complex.I_sq]


/-- A position outcome `x` on the first particle steers the second to `δ(x + d)`. -/
lemma steer_delta (d x : ℝ) : steer d (delta x) = delta (x + d) := by
  ext1 f
  change f (x - -d) = f (x + d)
  simp

private lemma position_delta (q : ℝ) : position (delta q) = (q : ℂ) • delta q := by
  ext1 f
  change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) f) q = (q : ℂ) * f q
  simp [SchwartzMap.smulLeftCLM_apply_apply coord_growth]

private lemma delta_ne_zero (x : ℝ) : delta x ≠ 0 := by
  let b : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
  let f := b.hasCompactSupport.toSchwartzMap b.contDiff
  intro h
  have hz := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T (f.postcompCLM Complex.ofRealCLM)) h
  change ((b x : ℝ) : ℂ) = 0 at hz
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hz
  simp at hz

private lemma deriv_steer (d : ℝ) (T : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.derivCLM ℂ (steer d T) = steer d (TemperedDistribution.derivCLM ℂ T) := by
  ext1 f
  apply congrArg T
  apply SchwartzMap.ext
  intro x
  change -deriv (⇑f) (x - -d) = -deriv (fun y : ℝ ↦ f (y - -d)) x
  rw [deriv_comp_sub_const]

private lemma momentum_fourier_delta (p : ℝ) :
    momentum (𝓕 (delta p)) = ((-p : ℝ) : ℂ) • 𝓕 (delta p) := by
  have hp := planeWaveFunctional_generalized_eigenvector_momentumOperatorUnbounded p
  rw [momentumOperatorUnbounded, UnboundedOperator.isGeneralizedEigenvector_ofSelfCLM_iff] at hp
  ext1 f
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Constants.h_ne_zero)
  rw [momentum_apply_eq_neg_transpose]
  change -HilbertSpace.planewaveFunctional p (momentumOperatorSchwartz f) =
    ((Constants.h : ℝ) : ℂ) * (((-p : ℝ) : ℂ) * HilbertSpace.planewaveFunctional p f)
  rw [hp f, Constants.h_eq_two_pi_hbar]
  push_cast
  simp only [smul_eq_mul]
  ring

private lemma steer_neg_steer (d : ℝ) (T : 𝓢'(ℝ, ℂ)) : steer (-d) (steer d T) = T := by
  ext1 f
  apply congrArg T
  ext x
  change f ((x - -d) - - -d) = f x
  simp

private lemma steer_ne_zero {T : 𝓢'(ℝ, ℂ)} (d : ℝ) (hT : T ≠ 0) : steer d T ≠ 0 := by
  intro h
  apply hT
  rw [← steer_neg_steer d T, h, map_zero]

private lemma fourier_delta_ne_zero (p : ℝ) : (𝓕 (delta p) : 𝓢'(ℝ, ℂ)) ≠ 0 := by
  intro h
  apply delta_ne_zero p
  have hh := congrArg (fun S : 𝓢'(ℝ, ℂ) ↦ (𝓕⁻ S : 𝓢'(ℝ, ℂ))) h
  simpa using hh

/-- On measuring momentum `p` on the first particle its bra is the negative-frequency plane
wave `𝓕(δ p)`. Its image under the EPR kernel satisfies the momentum equation `Pψ = −pψ`. -/
lemma momentum_steer_fourier_delta (d p : ℝ) :
    momentum (steer d (𝓕 (delta p))) = ((-p : ℝ) : ℂ) • steer d (𝓕 (delta p)) := by
  calc
    momentum (steer d (𝓕 (delta p))) = steer d (momentum (𝓕 (delta p))) := by
      simp only [momentum, smul_apply, deriv_steer, map_smul]
    _ = _ := by rw [momentum_fourier_delta, map_smul]

/-! ## B. Canonical commutator and incompatible sharp values -/

private lemma deriv_position_sub (T : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.derivCLM ℂ (position T) - position (TemperedDistribution.derivCLM ℂ T) =
      T := by
  ext1 f
  change T _ - T _ = T f
  rw [← map_sub]
  apply congrArg T
  apply SchwartzMap.ext
  intro x
  change (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) (-SchwartzMap.derivCLM ℂ ℂ f)) x -
    -deriv (⇑(SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) f)) x = f x
  simp only [SchwartzMap.smulLeftCLM_apply_apply coord_growth, SchwartzMap.smulLeftCLM_apply
    coord_growth, smul_eq_mul, neg_apply, SchwartzMap.derivCLM_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv (⇑f) x) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).mul (f.hasDerivAt x)
  rw [hd.deriv]
  ring

/-- The canonical commutator `[P,Q]` acts as the *nonzero scalar* `1/(2πi)` on every
one-particle generalized wave function. Noncommutation alone need not exclude a common
eigenvector. -/
theorem momentum_position_sub (T : 𝓢'(ℝ, ℂ)) :
    momentum (position T) - position (momentum T) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • T := by
  simpa only [momentum, smul_apply, map_smul, smul_sub] using
    congrArg (fun S : 𝓢'(ℝ, ℂ) ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • S)
      (deriv_position_sub T)

/-- No nonzero generalized wave function is an eigenvector of both position and momentum,
even when the putative eigenvalues are allowed to be complex. -/
theorem no_common_eigenvector (T : 𝓢'(ℝ, ℂ)) (q p : ℂ) :
    ¬ (Module.End.HasEigenvector position.toLinearMap q T ∧
      Module.End.HasEigenvector momentum.toLinearMap p T) := by
  rintro ⟨hq, hp⟩
  have hQ : position T = q • T := hq.apply_eq_smul
  have hP : momentum T = p • T := hp.apply_eq_smul
  have hc := momentum_position_sub T
  rw [hQ, map_smul, hP, map_smul, hQ, smul_comm q p, sub_self] at hc
  exact hp.2 ((smul_eq_zero.mp hc.symm).resolve_left (by simp [Real.pi_ne_zero]))

/-! ## C. Alternative measurements and their predictions -/

/-- The two alternative measurements on particle I, with the corresponding quantity on II. -/
inductive Setting where
  | position
  | momentum

/-- Alice's bra for a position reading `x` is `δₓ`, and for a momentum reading `p` it is
`𝓕(δₚ)`, the conjugate of the positive-frequency ket. These are Physlib's position and
plane-wave functionals viewed as tempered distributions. -/
def Setting.bra : Setting → ℝ → 𝓢'(ℝ, ℂ)
  | .position, x => HilbertSpace.positionState x
  | .momentum, p => HilbertSpace.planewaveFunctional p

/-- The position bra acts by evaluation, so it equals the distribution `δₓ`. -/
lemma bra_position_eq_delta (x : ℝ) : Setting.position.bra x = delta x := rfl

/-- The momentum bra evaluates the Fourier transform of the test function at `p`, so it equals
`𝓕(δₚ)` with Mathlib's negative Fourier sign. -/
lemma bra_momentum_eq_fourier_delta (p : ℝ) : Setting.momentum.bra p = 𝓕 (delta p) := by
  ext1 f
  rfl

/-- Bob's observable is `Q` for the position setting and `P` for the momentum setting. -/
def Setting.observable : Setting → Module.End ℂ 𝓢'(ℝ, ℂ)
  | .position => Quantum.EPR.position.toLinearMap
  | .momentum => Quantum.EPR.momentum.toLinearMap

/-- If Alice reads `a`, Bob's predicted position is `a + d` or his predicted momentum is `−a`,
according to the setting. -/
def Setting.prediction (s : Setting) (d a : ℝ) : ℝ :=
  match s with
  | .position => a + d
  | .momentum => -a

/-- The two decompositions in EPR (9)–(16), tested on a product of Schwartz functions.
In position space the kernel pairs `f(x)` with `g(x+d)`; its momentum expansion pairs the
positive-frequency coefficient of `f` with the steered negative-frequency plane wave.
This weak identity needs neither a delta function in `L²` nor a divergent pointwise integral. -/
theorem kernel_expansions (d : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, f x * steer d (delta x) g) =
      ∫ p : ℝ, (𝓕⁻ f : 𝓢(ℝ, ℂ)) p * steer d (𝓕 (delta p)) g := by
  have h := SchwartzMap.integral_fourier_mul_eq (𝓕⁻ f) (g.compSubConstCLM ℂ (-d))
  rw [FourierTransform.fourier_fourierInv_eq] at h
  exact h

/-- EPR's two perfect conditional predictions, for *every* reading of either measurement.
The generalized eigenvector in each branch is nonzero; the branches need not agree. -/
theorem conditional_prediction (d : ℝ) (s : Setting) (a : ℝ) :
    s.observable.HasEigenvector (s.prediction d a : ℂ) (steer d (s.bra a)) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  cases s with
  | position =>
    change position (steer d (delta a)) = ((a + d : ℝ) : ℂ) • steer d (delta a) ∧
      steer d (delta a) ≠ 0
    rw [steer_delta]
    exact ⟨position_delta _, delta_ne_zero _⟩
  | momentum => exact ⟨momentum_steer_fourier_delta d a, steer_ne_zero d (fourier_delta_ne_zero a)⟩

/-! ## D. The completeness argument -/

/-- The wave function `T` represents the two quantities in situation `r` if, for every setting
`s`, `element r s → ∃ a : ℝ, s.observable.HasEigenvector (a : ℂ) T`. This is only a necessary
condition for completeness: real quantities must have sharp values, not conversely. -/
def Represents {R : Type*} (element : R → Setting → Prop) (r : R) (T : 𝓢'(ℝ, ℂ)) : Prop :=
  ∀ s, element r s → ∃ a : ℝ, s.observable.HasEigenvector (a : ℂ) T

/-- EPR's conditional incompleteness argument (§2). The criterion of reality is a *sufficient*
condition: if every possible reading in one setting predicts a sharp value, the corresponding
quantity is real in that remote situation. Locality identifies Bob's physical situation under
both alternative choices with the same `r`. No simultaneous measurement or joint outcome,
and no equality of the two conditional wave functions, is assumed. Then no single generalized
wave function can represent all those elements of reality. -/
theorem incompleteness {R : Type*} (d : ℝ) (r : R) (after : Setting → R)
    (element : R → Setting → Prop) (locality : ∀ s, after s = r)
    (reality : ∀ s : Setting, (∀ a : ℝ,
      s.observable.HasEigenvector (s.prediction d a : ℂ) (steer d (s.bra a))) →
      element (after s) s) : ¬ ∃ T, Represents element r T := by
  rintro ⟨T, hT⟩
  have both (s : Setting) : element r s :=
    locality s ▸ reality s (conditional_prediction d s)
  obtain ⟨q, hq⟩ := hT .position (both .position)
  obtain ⟨p, hp⟩ := hT .momentum (both .momentum)
  exact no_common_eigenvector T q p ⟨hq, hp⟩

end Quantum.EPR
