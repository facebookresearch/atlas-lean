/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Calculus.FDeriv.Defs

@[expose] public section

namespace WantedExt.Biology.MonomolecularNetworksWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Monomolecular networks are not nondegenerately multistationary**
(Gross–Harrington–Meshkat–Shiu 2020, Proposition 5.3). For a reaction network with finitely
many species and reactions, suppose every reactant complex is either zero or a single species
with coefficient one. For any positive rate constants, two positive nondegenerate steady
states in the same stoichiometric compatibility class are equal. Nondegeneracy means that the
image of the derivative restricted to the stoichiometric subspace is that subspace.
The finiteness assumptions express the finite reaction networks of the source.

Source: E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction
networks", Journal of Mathematical Biology (2020), Section 5, Definitions 5.1–5.2 and
Proposition 5.3, https://doi.org/10.1007/s00285-020-01477-y. -/
theorem_wanted eq_of_pos_nondegenerate_steadyState {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ N.stoichiometricSubspace)
    (hxe : N.massActionField k x = 0) (hye : N.massActionField k y = 0)
    (hxnd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) x).toLinearMap =
      N.stoichiometricSubspace)
    (hynd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) y).toLinearMap =
      N.stoichiometricSubspace) :
    x = y

end WantedExt.Biology.MonomolecularNetworksWanted
