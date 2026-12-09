/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

@[expose] public section

namespace WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Minimal siphons from `J_G`**: for a weakly reversible network on finitely many species,
each of which occurs with positive coefficient in some source or product complex, a finite set
`Z` of species is a minimal siphon iff it is inclusion-minimal among the sets `{i : c_i ∈ P}` for
`P` a minimal prime of `J_G + ⟨c_1 ⋯ c_s⟩` in the rational polynomial ring. Here `J_G` is the
ideal of the reaction binomials, and siphons are nonempty by definition.

Source: A. Shiu and B. Sturmfels, "Siphons in chemical reaction networks", Bulletin of
Mathematical Biology 72 (2010), 1448–1463, arXiv:0904.4529, Theorem 3.1, second clause. -/
public theorem_wanted isMinimalSiphon_iff_idealJ {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (hocc : AllSpeciesOccur N)
    (hwr : N.IsWeaklyReversible) (Z : Finset S) :
    IsMinimalSiphon N Z ↔ IsMinimalVarSet (idealJ N) Z

end WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
