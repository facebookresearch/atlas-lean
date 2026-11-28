/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-!
# Siphons of a reaction network

A siphon is a nonempty finite set of species such that every reaction producing any of its
species consumes at least one of its species.

## References

* Anne Shiu and Bernd Sturmfels, *Siphons in Chemical Reaction Networks*, Bulletin of
  Mathematical Biology 72 (2010), 1448–1463, §1.
* David Angeli, Patrick De Leenheer, and Eduardo D. Sontag,
  *A Petri net approach to the study of persistence in chemical reaction networks*, Mathematical
  Biosciences 210 (2007), 598–618, Definition 3.3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*}

/-- `Z` is a **siphon** of `N`: `Z` is nonempty, and for every `z ∈ Z` and every reaction `r` whose
product complex contains `z`, some `a ∈ Z` lies in the reactant complex of `r`. -/
def IsSiphon (N : ReactionNetwork S ρ) (Z : Finset S) : Prop :=
  Z.Nonempty ∧ ∀ z ∈ Z, ∀ r, 0 < N.prod r z → ∃ a ∈ Z, 0 < N.src r a

/-- **Siphon characterization.** `Z` is a siphon exactly when it is nonempty and each reaction
with a product species in `Z` has a reactant species in `Z`. -/
theorem isSiphon_iff (N : ReactionNetwork S ρ) (Z : Finset S) :
    IsSiphon N Z ↔ Z.Nonempty ∧ ∀ z ∈ Z, ∀ r, 0 < N.prod r z → ∃ a ∈ Z, 0 < N.src r a :=
  Iff.rfl

end WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
