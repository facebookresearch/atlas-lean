/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/F_EhrhartVolumeInequality.lean`, lines 30–39 (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: `interiorLatticePoints` and `IsLatticeCenteredBody` (the five fields of
`CenteredBody`, with the barycenter re-expressed as a set average `⨍`).
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Lattice-normalized volume and barycenter

On `Fin n → ℝ`, Mathlib's `volume` is product Lebesgue measure. The closed unit cube has
volume one by `Real.volume_Icc_pi_toReal`, including for `n = 0`. The real volume of a body
is `volume.real K`, without a factorial factor, and its barycenter is the set average of
the identity with respect to `volume`.

## References

OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
`ComparatorChallenges/F_EhrhartVolumeInequality.lean`, lines 10–39:
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L10-L39
-/

@[expose] public section

namespace MathlibExt.Geometry.Convex

open MeasureTheory Set

/-- **Interior lattice points.** For any set $K \subseteq \mathbb{R}^n$, take the integer vectors
whose coordinatewise real casts lie in the ambient interior of $K$ (not just in $K$).
See OpenAI, `F_EhrhartVolumeInequality.lean`, lines 30–31. -/
def interiorLatticePoints {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℤ) :=
  (fun z : Fin n → ℤ => fun i => (z i : ℝ)) ⁻¹' interior K

/-- **Membership in the interior lattice points.** An integer vector belongs to
`interiorLatticePoints K` exactly when its coordinatewise real cast lies in the interior of $K$. -/
@[simp] theorem mem_interiorLatticePoints {n : ℕ} {K : Set (Fin n → ℝ)} {z : Fin n → ℤ} :
    z ∈ interiorLatticePoints K ↔ (fun i => (z i : ℝ)) ∈ interior K := Iff.rfl

/-- **Positive real volume.** A compact set $K \subseteq \mathbb{R}^n$ with nonempty interior
has strictly positive real Lebesgue volume. -/
theorem volume_real_pos_of_isCompact_of_nonempty_interior {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hInt : (interior K).Nonempty) : 0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hInt).ne' hK.measure_lt_top.ne

/-- **Coordinate formula for the barycenter.** For a compact set $K \subseteq \mathbb{R}^n$, the
$i$th coordinate of the Lebesgue set average of the identity is $V(K)^{-1}\int_K x_i\,dx$, where
$V(K)$ is the real Lebesgue volume. If $V(K)=0$, the inverse and the resulting coordinate are zero.
See OpenAI, `F_EhrhartVolumeInequality.lean`, lines 24–28. -/
theorem setAverage_id_apply {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K) (i : Fin n) :
    (⨍ x in K, x ∂volume) i = (volume.real K)⁻¹ * ∫ x in K, x i ∂volume := by
  have hint : IntegrableOn (fun x : Fin n → ℝ => x) K volume :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hcoord : (∫ x in K, x ∂volume) i = ∫ x in K, x i ∂volume :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hint).symm
  rw [setAverage_eq]
  change (volume.real K)⁻¹ * (∫ x in K, x ∂volume) i = _
  rw [hcoord]

/-- **Lattice-centered body.** A set $K \subseteq \mathbb{R}^n$ is a lattice-centered body if it
is convex and compact with nonempty ambient interior, the Lebesgue set average of the identity
on $K$ is zero, and its only interior lattice point is the origin. There is no restriction on
boundary lattice points or on $n$. See OpenAI, *Ten Proofs*, `F_EhrhartVolumeInequality.lean`,
lines 24–39. -/
noncomputable def IsLatticeCenteredBody {n : ℕ} (K : Set (Fin n → ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    (⨍ x in K, x ∂volume) = 0 ∧ interiorLatticePoints K = {0}

/-- **Lattice-centered bodies by first moments.** A set in $\mathbb{R}^n$ is a lattice-centered
body exactly when it is convex and compact with nonempty interior, each coordinate integral
$\int_K x_i\,dx$ is zero, and its interior lattice points form the singleton $\{0\}$. -/
theorem isLatticeCenteredBody_iff {n : ℕ} {K : Set (Fin n → ℝ)} :
    IsLatticeCenteredBody K ↔
      Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
        (∀ i, (∫ x in K, x i ∂volume) = 0) ∧ interiorLatticePoints K = {0} := by
  unfold IsLatticeCenteredBody
  constructor
  · rintro ⟨hConv, hComp, hInt, hCenter, hLattice⟩
    refine ⟨hConv, hComp, hInt, fun i => ?_, hLattice⟩
    have hi := congrFun hCenter i
    rw [setAverage_id_apply hComp, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (inv_ne_zero (volume_real_pos_of_isCompact_of_nonempty_interior hComp hInt).ne')
  · rintro ⟨hConv, hComp, hInt, hMoments, hLattice⟩
    refine ⟨hConv, hComp, hInt, funext fun i => ?_, hLattice⟩
    rw [setAverage_id_apply hComp, hMoments i, mul_zero, Pi.zero_apply]

end MathlibExt.Geometry.Convex
