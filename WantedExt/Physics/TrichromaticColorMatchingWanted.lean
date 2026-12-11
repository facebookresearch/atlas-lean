/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import PhyslibExt.Optics.TrichromaticColorMatching

@[expose] public section

set_option autoImplicit false

namespace PhyslibExt.Physics.Colorimetry.TrichromaticModel

open scoped BigOperators

/-- The signed response has an infinite-dimensional kernel, and there are distinct nonnegative
spectra with equal responses. Two defined chromaticities agree exactly when their responses are
positive scalar multiples of each other. The sum of two lights with nonzero responses has
chromaticity given by the convex combination of their chromaticities with weights proportional
to the two component sums. Three lights with linearly independent responses give unique real
coordinates for every response vector; negative coordinates are allowed. After an invertible
linear coordinate change `T`, normalizing by the old component sum pulled back through `T⁻¹`
gives the transformed chromaticity and leaves that sum unchanged.

Feynman, Leighton and Sands, *The Feynman Lectures on Physics*, Vol. I,
[§§35–3 and 35–4](https://www.feynmanlectures.caltech.edu/I_35.html): indistinguishable spectra,
signed primary mixtures, and the chromaticity line segment. The source does not prove the
infinite-dimensional kernel of the `L¹` response, the exact component-sum weights, or the
change-of-coordinates identity. -/
theorem_wanted response_chromaticity_spec {lo hi : ℝ}
    (M : TrichromaticModel lo hi) :
    let total := fun I : Light lo hi => ∑ i, M.response I.val i
    (¬ FiniteDimensional ℝ (LinearMap.ker M.response.toLinearMap)) ∧
    (∃ I J : Light lo hi, I ≠ J ∧ M.Matches I J) ∧
    (∀ (I J : Light lo hi) (u w : Fin 3 → ℝ),
      M.chromaticity I = some u → M.chromaticity J = some w →
      (u = w ↔ ∃ c : ℝ, 0 < c ∧ M.response J.val = c • M.response I.val)) ∧
    (∀ (I J : Light lo hi) (u w : Fin 3 → ℝ),
      M.chromaticity I = some u → M.chromaticity J = some w →
      let s := total I + total J
      0 < total I ∧ 0 < total J ∧
      M.chromaticity (I.add J) = some ((total I / s) • u + (total J / s) • w)) ∧
    (∀ P : Fin 3 → Light lo hi, LinearIndependent ℝ (fun i => M.response (P i).val) →
      ∀ y : Fin 3 → ℝ, ∃! c : Fin 3 → ℝ, (∑ i, c i • M.response (P i).val) = y) ∧
    (∀ (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (I : Light lo hi) (u : Fin 3 → ℝ),
      M.chromaticity I = some u →
      let y := T (M.response I.val)
      let sT := fun y' : Fin 3 → ℝ => ∑ i, T.symm y' i
      sT y = total I ∧ (sT y)⁻¹ • y = T u)

end PhyslibExt.Physics.Colorimetry.TrichromaticModel
