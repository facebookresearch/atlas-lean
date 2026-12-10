/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/Gleason.lean` (leanprover/lean-eval, https://github.com/leanprover/lean-eval),
revision `38361be884302c7edce1908c4aef8296eb2cb27e`, problems `gleason_theorem_finite` and
`gleason_theorem_separable` (submitter Kim Morrison).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
lean-eval ships no `NOTICE` file.
Changes made: the statement and docstring of `gleason_theorem_finite` are moved here from
`WantedExt/Analysis/GleasonWanted.lean` (namespace `MathlibExt.Analysis.GleasonWanted.Analysis`)
unchanged, and proved.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.Gleason.Core
public import MathlibExt.Analysis.InnerProductSpace.Gleason.Transport

/-!
# Gleason's theorem in finite dimensions

This file proves `gleason_theorem_finite`: for a finite-dimensional complex Hilbert space `H` of
dimension at least `3`, every frame function on the projections of `H` is `P ↦ Re tr(ρ P)` for a
unique positive operator `ρ` with `Re tr ρ = 1`.

The proof transports the problem to matrices. An orthonormal basis `b` of `H` indexed by `Fin N`
identifies operators on `H` with `N × N` complex matrices (`toMatrixStarAlgEquiv b`, in
`Gleason/Transport.lean`), turns the frame function into a projection package on `ℂᴺ`
(`ProjectionPackage.ofFrameFunction`), and matches orthogonal projections, positivity and traces
on both sides. Gleason's theorem for `ℂᴺ` (`ProjectionPackage.gleason_representation`, in
`Gleason/Core.lean`) then gives the unique density matrix, and its preimage is the operator `ρ`.

## Main results

* `MathlibExt.Analysis.Gleason.existsUnique_density_of_orthonormalBasis`: the theorem for a
  space with an orthonormal basis indexed by `Fin N`, `3 ≤ N`.
* `MathlibExt.Analysis.GleasonWanted.Analysis.gleason_theorem_finite`: the theorem, with
  `N = Module.finrank ℂ H`.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. **6**
  (1957), 885-893.
-/

@[expose] public section

-- The declaration names are kept from `WantedExt/Analysis/GleasonWanted.lean`.
set_option linter.dupNamespace false

namespace MathlibExt.Analysis.Gleason

open GleasonWanted.Analysis

/-- **Gleason's theorem for a space with an orthonormal basis indexed by `Fin N`, `3 ≤ N`.** Let
`H` be a finite-dimensional complex Hilbert space with an orthonormal basis indexed by `Fin N`,
where `3 ≤ N`, and let `f` be a frame function on `H`. Then there is a unique continuous linear
operator `ρ` on `H` that is positive, satisfies `reTr ρ = 1`, and satisfies
`f.μ P = reTr (ρ * P)` for every orthogonal projection `P` on `H`. -/
theorem existsUnique_density_of_orthonormalBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H] {N : ℕ} (hN : 3 ≤ N)
    (b : OrthonormalBasis (Fin N) ℂ H) (f : FrameFunction H) :
    ∃! ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      reTr ρ = 1 ∧
      ∀ P : H →L[ℂ] H, IsOrthProj P → f.μ P = reTr (ρ * P) := by
  obtain ⟨ρ₀, ⟨hpos, htr, hrep⟩, huniq⟩ :=
    (ProjectionPackage.ofFrameFunction b f).gleason_representation hN
  refine ⟨(toMatrixStarAlgEquiv b).symm ρ₀, ⟨?_, ?_, fun P hP => ?_⟩,
    fun ρ ⟨hρ, hρtr, hρrep⟩ => ?_⟩
  · rw [← posSemidef_toMatrixStarAlgEquiv_iff b]
    simpa using hpos
  · simp [reTr_eq_re_trace b, htr]
  · have := hrep _ ((isStarProjection_toMatrixStarAlgEquiv_iff b).mpr hP)
    rw [ProjectionPackage.ofFrameFunction_p_toMatrixStarAlgEquiv] at this
    rw [this, reTr_eq_re_trace b, map_mul, StarAlgEquiv.apply_symm_apply]
  · have hpos' := (posSemidef_toMatrixStarAlgEquiv_iff b).mpr hρ
    rw [reTr_eq_re_trace b] at hρtr
    have hρ₀ : toMatrixStarAlgEquiv b ρ = ρ₀ := by
      refine huniq _ ⟨hpos', trace_eq_one_of_posSemidef hpos' hρtr, fun P hP => ?_⟩
      change f.μ ((toMatrixStarAlgEquiv b).symm P) = _
      rw [hρrep _ (isOrthProj_symm_toMatrixStarAlgEquiv b hP), reTr_eq_re_trace b, map_mul,
        StarAlgEquiv.apply_symm_apply]
    rw [← hρ₀, StarAlgEquiv.symm_apply_apply]

end MathlibExt.Analysis.Gleason

namespace MathlibExt.Analysis.GleasonWanted
namespace Analysis

/-- **Gleason's theorem in finite dimensions.** Let $H$ be a finite-dimensional complex Hilbert
space of dimension at least $3$, write $\operatorname{tr}$ for the trace of a $\mathbb{C}$-linear
map on $H$, and let $\mu$ be a frame function on the projection lattice of $H$. Then there is a
unique continuous linear operator $\rho$ on $H$ such that $\rho$ is positive,
$\operatorname{Re} \operatorname{tr}(\rho) = 1$, and
$\mu(P) = \operatorname{Re} \operatorname{tr}(\rho P)$ for every orthogonal projection $P$ on $H$.

Source: A. M. Gleason, Measures on the closed subspaces of a Hilbert space, J. Math. Mech. 6 (1957),
885-893. Via leanprover/lean-eval@38361be, problem `gleason_theorem_finite`. -/
theorem gleason_theorem_finite
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    (f : FrameFunction H) :
    ∃! ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      reTr ρ = 1 ∧
      ∀ P : H →L[ℂ] H, IsOrthProj P → f.μ P = reTr (ρ * P) :=
  Gleason.existsUnique_density_of_orthonormalBasis hdim (stdOrthonormalBasis ℂ H) f

end Analysis

end MathlibExt.Analysis.GleasonWanted

end
