/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Stoichiometric four-subspace decomposition and conservation pools

For a metabolic network with stoichiometric matrix `S`, the steady-state flux
subspace and the left nullspace of conserved-moiety pools form exact orthogonal
complements across flux and concentration spaces.
-/

@[expose] public section

namespace WantedExt.Biology.StoichiometricFourSubspaceWanted

open Matrix

/-- **Stoichiometric rank–nullity and conservation pools** (Palsson 2015, Part III;
Heinrich–Schuster 1996, Ch. 2, §§2.2–2.3). For a metabolic network of `m ≥ 1`
internal metabolites and `r ≥ 1` reactions with stoichiometric matrix
`S : Matrix (Fin m) (Fin r) ℝ` of rank `ρ = S.rank`: the steady-state flux
subspace `ker S` has dimension `r - ρ`; the left nullspace `ker Sᵀ` of linear
conserved-moiety pools has dimension `m - ρ`; `ker S` and `im Sᵀ` are
complementary orthogonal subspaces of flux space, as are `im S` and `ker Sᵀ`
of concentration space, with orthogonality in the standard Euclidean inner
product (`dotProduct`); and every pool `c ∈ ker Sᵀ` is time-invariant along
every trajectory solving `ẋ = S v` on `[0, T]`, with `x t - x 0 ∈ im S`.
Differentiability is stated componentwise, with one-sided derivatives allowed
at the endpoints (`HasDerivWithinAt` on `Set.Icc 0 T`); `0 ≤ T` fixes the
nonempty-horizon regime.

Sources: B. Ø. Palsson, _Systems Biology: Constraint-based Reconstruction and
Analysis_, Cambridge University Press (2015), Part III,
https://doi.org/10.1017/cbo9781139854610; R. Heinrich and S. Schuster,
_The Regulation of Cellular Systems_, Springer (1996), Ch. 2, §§2.2–2.3,
https://doi.org/10.1007/978-1-4613-1161-4. -/
theorem_wanted stoichiometricFourSubspace_conservationPools
    (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (S : Matrix (Fin m) (Fin r) ℝ) :
    (Module.finrank ℝ (LinearMap.ker S.mulVecLin) = r - S.rank ∧
      Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) = m - S.rank) ∧
    (IsCompl (LinearMap.ker S.mulVecLin) (LinearMap.range Sᵀ.mulVecLin) ∧
      (∀ x ∈ LinearMap.ker S.mulVecLin, ∀ y ∈ LinearMap.range Sᵀ.mulVecLin,
        x ⬝ᵥ y = 0)) ∧
    (IsCompl (LinearMap.range S.mulVecLin) (LinearMap.ker Sᵀ.mulVecLin) ∧
      (∀ u ∈ LinearMap.range S.mulVecLin, ∀ w ∈ LinearMap.ker Sᵀ.mulVecLin,
        u ⬝ᵥ w = 0)) ∧
    ∀ (c : Fin m → ℝ), c ∈ LinearMap.ker Sᵀ.mulVecLin →
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (x : ℝ → Fin m → ℝ) (v : ℝ → Fin r → ℝ),
          (∀ t ∈ Set.Icc 0 T, ∀ i,
            HasDerivWithinAt (fun s => x s i) ((S *ᵥ v t) i) (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T, c ⬝ᵥ x t = c ⬝ᵥ x 0 ∧ x t - x 0 ∈ LinearMap.range S.mulVecLin

end WantedExt.Biology.StoichiometricFourSubspaceWanted
