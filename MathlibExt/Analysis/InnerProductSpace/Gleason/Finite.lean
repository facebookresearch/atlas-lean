/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/Gleason.lean` (leanprover/lean-eval, https://github.com/leanprover/lean-eval),
revision `38361be884302c7edce1908c4aef8296eb2cb27e`, problem `gleason_theorem_finite` (submitter
Kim Morrison).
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

-- The declaration names are kept from the wanted statements they prove.
set_option linter.dupNamespace false

namespace MathlibExt.Analysis.Gleason

open GleasonWanted.Analysis

/-- **Gleason's theorem with a chosen orthonormal basis.** Let $H$ be a finite-dimensional complex
Hilbert space with an orthonormal basis of $N$ vectors, where $N \ge 3$, write $\operatorname{tr}$
for the trace of a $\mathbb{C}$-linear map on $H$, and let $\mu$ be a frame function on the
projection lattice of $H$: a function $\mu$ from the continuous linear operators on $H$ to
$\mathbb{R}$ with $\mu(P) \ge 0$ for every orthogonal projection $P$ ($P^2 = P$ and $P^* = P$),
$\mu(P + Q) = \mu(P) + \mu(Q)$ for all orthogonal projections $P$, $Q$ with $PQ = 0$, and
$\mu(I) = 1$ for the identity $I$. Then there is exactly one continuous linear operator $\rho$ on
$H$ that is positive (self-adjoint, with $\operatorname{Re} \langle \rho x, x \rangle \ge 0$ for
every $x \in H$), satisfies $\operatorname{Re} \operatorname{tr}(\rho) = 1$, and satisfies
$\mu(P) = \operatorname{Re} \operatorname{tr}(\rho P)$ for every orthogonal projection $P$ on $H$.

Source: A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6
(1957), 885-893, Theorems 3.5 and 4.1, in the finite-dimensional complex case; the uniqueness is
derived here. -/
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
