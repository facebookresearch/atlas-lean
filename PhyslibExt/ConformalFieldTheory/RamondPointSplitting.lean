/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ramond stress expectation from point splitting

The actual derivative of the subtracted fermion kernel on the complex slit plane.

## i. Overview

Use the prescribed chiral Ramond contraction `(z+w)/(2√z√w(z-w))`, the plane contraction
`1/(z-w)`, and `T = -(1/2) :χ∂χ:`. The individual complex square roots specify a consistent
branch on the product of slit planes. Point splitting uses the actual right derivative of
the difference of these kernels. This is an explicit analytic-kernel model; constructing a
Ramond representation or a twist-field operator requires separate results.

## ii. Key results

The normal-order subtraction, its actual derivative, and the stress coincidence limit.

## iii. Table of contents

* A. The specified fermion kernels.
* B. The normal-order subtraction and its derivative.
* C. The stress point-splitting limit.

## iv. References

* [P. Ginsparg, *Applied Conformal Field Theory*
  (§6.2, (6.9)–(6.10), pp. 74–75)][ginsparg1988appliedcft]. Ginsparg uses the negative
  fermion kernel and positive stress prefactor; `χ = iψ` gives the normalization here.

Related formalization credits Fedor K. Popov's completed bosonic twisted-Heisenberg
`r/16` conformal-mode calculation, in `VOA/Moonshine/HeisenbergTwistedModuleL0.lean` at
LeanVOA commit `b38cd3d8adb991088a070cd1621d0fb2a6f0eee3`, and the LeanVOA project of
Fedor K. Popov and Leonardo Rastelli. Mathlib's complex square-root derivative API is by
Chris Birkbeck. No code from LeanVOA is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.Ramond

open Filter
open scoped Topology

/-! ## A. The specified fermion kernels -/

/-- The normalized Ramond fermion contraction with consistent individual square roots. -/
noncomputable def ramondContraction (z w : ℂ) : ℂ :=
  (z + w) / (2 * Complex.sqrt z * Complex.sqrt w * (z - w))

/-- The actual normal-order subtraction of the plane fermion contraction. -/
noncomputable def subtractedContraction (z w : ℂ) : ℂ :=
  ramondContraction z w - (z - w)⁻¹

/-- The continuous regular expression for the subtracted kernel on nonzero points. -/
noncomputable def regularContraction (z w : ℂ) : ℂ :=
  (Complex.sqrt z - Complex.sqrt w) /
    (2 * Complex.sqrt z * Complex.sqrt w * (Complex.sqrt z + Complex.sqrt w))

/-- The closed expression to be identified with the actual right kernel derivative. -/
noncomputable def regularDerivative (z w : ℂ) : ℂ :=
  -(Complex.sqrt z ^ 2 + 2 * Complex.sqrt z * Complex.sqrt w - Complex.sqrt w ^ 2) /
    (4 * Complex.sqrt z * Complex.sqrt w ^ 3 * (Complex.sqrt z + Complex.sqrt w) ^ 2)

/-- The point-split stress expectation, defined by the actual derivative of the subtraction. -/
noncomputable def splitStress (z w : ℂ) : ℂ :=
  (-1 / 2 : ℂ) * deriv (subtractedContraction z) w

/-! ## B. The normal-order subtraction and its derivative -/

private lemma sqrt_square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simpa only [Complex.sqrt, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)

private lemma sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  apply hz
  rw [← sqrt_square z, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private lemma sqrt_sum_ne_zero {z w : ℂ} (hz : z ≠ 0) :
    Complex.sqrt z + Complex.sqrt w ≠ 0 := by
  intro h
  have ht : Complex.sqrt w = -Complex.sqrt z := by
    calc
      Complex.sqrt w = (Complex.sqrt z + Complex.sqrt w) - Complex.sqrt z := by ring
      _ = -Complex.sqrt z := by rw [h, zero_sub]
  have hzw : z = w := by
    calc
      z = Complex.sqrt z ^ 2 := (sqrt_square z).symm
      _ = (-Complex.sqrt z) ^ 2 := by ring
      _ = Complex.sqrt w ^ 2 := by rw [ht]
      _ = w := sqrt_square w
  subst w
  have htwo : (2 : ℂ) * Complex.sqrt z = 0 := by
    calc
      (2 : ℂ) * Complex.sqrt z = Complex.sqrt z + Complex.sqrt z := by ring
      _ = 0 := h
  exact sqrt_ne_zero hz ((mul_eq_zero.mp htwo).resolve_left (by norm_num))

private lemma slitPlane_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : z ≠ 0 := by
  intro h
  subst z
  simp at hz

/-- Exchanging the two fermion insertions changes the sign of the prescribed kernel. -/
theorem ramondContraction_skew (z w : ℂ) :
    ramondContraction z w = -ramondContraction w z := by
  have hden : 2 * Complex.sqrt w * Complex.sqrt z * (w - z) =
      -(2 * Complex.sqrt z * Complex.sqrt w * (z - w)) := by ring
  simp only [ramondContraction, hden, div_neg, neg_neg, add_comm w z]

private lemma subtraction_identity (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hsum : s + t ≠ 0) (hsep : s ^ 2 - t ^ 2 ≠ 0) :
    (s ^ 2 + t ^ 2) / (2 * s * t * (s ^ 2 - t ^ 2)) - (s ^ 2 - t ^ 2)⁻¹ =
      (s - t) / (2 * s * t * (s + t)) := by
  field_simp [hs, ht, hsum, hsep]
  ring

/-- The actual kernel subtraction has a regular expression, including at coincidence.

At coincidence the totalized raw kernels and this expression all vanish; the punctured
stress limit below is still proved from the actual derivative.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.9)–(6.10))][ginsparg1988appliedcft]. -/
theorem subtractedContraction_eq_regular {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    subtractedContraction z w = regularContraction z w := by
  by_cases hzw : z = w
  · subst w
    simp [subtractedContraction, ramondContraction, regularContraction]
  · have hsep : Complex.sqrt z ^ 2 - Complex.sqrt w ^ 2 ≠ 0 := by
      simpa only [sqrt_square] using sub_ne_zero.mpr hzw
    simpa only [subtractedContraction, ramondContraction, regularContraction, sqrt_square]
      using subtraction_identity (Complex.sqrt z) (Complex.sqrt w)
        (sqrt_ne_zero hz) (sqrt_ne_zero hw) (sqrt_sum_ne_zero hz) hsep

private lemma hasDerivAt_sqrt_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt w)) w := by
  refine (Complex.hasDerivAt_sqrt hw).congr_deriv ?_
  rw [neg_div, one_div, Complex.cpow_neg]
  change (Complex.sqrt w)⁻¹ / 2 = 1 / (2 * Complex.sqrt w)
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

/-- The regular expression's actual right derivative on the specified branch domain. -/
lemma hasDerivAt_regularContraction {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (regularContraction z) (regularDerivative z w) w := by
  have hs := sqrt_ne_zero hz
  have ht := sqrt_ne_zero (slitPlane_ne_zero hw)
  have hsum : Complex.sqrt z + Complex.sqrt w ≠ 0 := sqrt_sum_ne_zero hz
  have hroot := hasDerivAt_sqrt_half hw
  have hnum := (hasDerivAt_const w (Complex.sqrt z)).sub hroot
  have hden := (hroot.const_mul (2 * Complex.sqrt z)).mul
    ((hasDerivAt_const w (Complex.sqrt z)).add hroot)
  have hnonzero : 2 * Complex.sqrt z * Complex.sqrt w *
      (Complex.sqrt z + Complex.sqrt w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) ht) hsum
  have h := hnum.div hden hnonzero
  change HasDerivAt (regularContraction z) _ w at h
  refine h.congr_deriv ?_
  dsimp [regularDerivative]
  field_simp [hs, ht, hsum]
  ring

/-- Differentiating the actual normal-order subtraction gives the regular derivative.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.9)–(6.10))][ginsparg1988appliedcft]. -/
lemma hasDerivAt_subtractedContraction {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (subtractedContraction z) (regularDerivative z w) w := by
  have heq : subtractedContraction z =ᶠ[𝓝 w] regularContraction z := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with v hv
    exact subtractedContraction_eq_regular hz (slitPlane_ne_zero hv)
  exact (hasDerivAt_regularContraction hz hw).congr_of_eventuallyEq heq

/-- The `deriv` in the stress definition is the derivative just proved, with no assigned value. -/
lemma deriv_subtractedContraction {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Complex.slitPlane) :
    deriv (subtractedContraction z) w = regularDerivative z w :=
  (hasDerivAt_subtractedContraction hz hw).deriv

/-! ## C. The stress point-splitting limit -/

/-- The regular kernel derivative at coincidence is the negative fermion shift. -/
lemma regularDerivative_self {z : ℂ} (hz : z ≠ 0) :
    regularDerivative z z = (-1 / 8 : ℂ) / z ^ 2 := by
  have hs := sqrt_ne_zero hz
  have hval : regularDerivative z z = (-1 / 8 : ℂ) / Complex.sqrt z ^ 4 := by
    dsimp [regularDerivative]
    field_simp [hs]
    ring
  have hfour : Complex.sqrt z ^ 4 = z ^ 2 := by
    calc
      Complex.sqrt z ^ 4 = (Complex.sqrt z ^ 2) ^ 2 := by ring
      _ = z ^ 2 := by rw [sqrt_square]
  rw [hval, hfour]

/-- The actual derivative gives the Ramond stress value at coincidence.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.10), p. 75)][ginsparg1988appliedcft]. -/
theorem splitStress_self {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    splitStress z z = (1 / 16 : ℂ) / z ^ 2 := by
  rw [splitStress, deriv_subtractedContraction (slitPlane_ne_zero hz) hz,
    regularDerivative_self (slitPlane_ne_zero hz)]
  ring

private lemma continuousAt_regularDerivative {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt (regularDerivative z) z := by
  have hs := sqrt_ne_zero (slitPlane_ne_zero hz)
  have hsum : Complex.sqrt z + Complex.sqrt z ≠ 0 :=
    sqrt_sum_ne_zero (slitPlane_ne_zero hz)
  have hroot := (Complex.hasDerivAt_sqrt hz).continuousAt
  have hnum : ContinuousAt (fun w : ℂ => Complex.sqrt z ^ 2 +
      2 * Complex.sqrt z * Complex.sqrt w - Complex.sqrt w ^ 2) z :=
    ((continuousAt_const.pow 2).add
      ((continuousAt_const.mul continuousAt_const).mul hroot)).sub (hroot.pow 2)
  have hden : ContinuousAt (fun w : ℂ => 4 * Complex.sqrt z * Complex.sqrt w ^ 3 *
      (Complex.sqrt z + Complex.sqrt w) ^ 2) z :=
    ((continuousAt_const.mul continuousAt_const).mul (hroot.pow 3)).mul
      ((continuousAt_const.add hroot).pow 2)
  have hnonzero : 4 * Complex.sqrt z * Complex.sqrt z ^ 3 *
      (Complex.sqrt z + Complex.sqrt z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero 3 hs))
      (pow_ne_zero 2 hsum)
  have h := hnum.neg.div hden hnonzero
  change ContinuousAt (regularDerivative z) z at h
  exact h

/-- The actual point-split stress tends to the Ramond value on complex neighborhoods. -/
lemma ramondStress_limit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (splitStress z) (𝓝 z) (𝓝 ((1 / 16 : ℂ) / z ^ 2)) := by
  have hc : ContinuousAt (fun w : ℂ => (-1 / 2 : ℂ) * regularDerivative z w) z :=
    continuousAt_const.mul (continuousAt_regularDerivative hz)
  have h := hc.tendsto
  change Tendsto (fun w => (-1 / 2 : ℂ) * regularDerivative z w) (𝓝 z)
    (𝓝 ((-1 / 2 : ℂ) * regularDerivative z z)) at h
  have hval : (-1 / 2 : ℂ) * regularDerivative z z = (1 / 16 : ℂ) / z ^ 2 := by
    rw [regularDerivative_self (slitPlane_ne_zero hz)]
    ring
  rw [hval] at h
  have heq : splitStress z =ᶠ[𝓝 z] fun w => (-1 / 2 : ℂ) * regularDerivative z w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    rw [splitStress, deriv_subtractedContraction (slitPlane_ne_zero hz) hw]
  exact h.congr' heq.symm

/-- The punctured point-splitting limit gives the chiral Ramond stress `1/(16z²)`.

The result concerns the prescribed kernel; a full twist-field representation is a separate
construction.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.10), p. 75)][ginsparg1988appliedcft]. -/
theorem ramondStress_punctured_limit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (splitStress z) (𝓝[≠] z) (𝓝 ((1 / 16 : ℂ) / z ^ 2)) :=
  (ramondStress_limit hz).mono_left inf_le_left

end ConformalFieldTheory.Ramond
