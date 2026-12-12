/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Data.Matrix.Mul

/-!
# Common zeros of the reaction–reactant generators

The generator for a pair `(j, i)` puts the `i`-th species current in rate coordinate
`j` and zero in every other coordinate. Thus the common kernel tests precisely the
rows for species that occur as reactants. A species appearing only as a product need
not have zero current on this kernel.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The current of each species at rates `r` in a reaction network with finitely many
reactions is `Γr`, where `Γᵢⱼ` is the product coefficient minus the reactant coefficient.
Sources: M. Ali Al-Radhawi, D. Angeli and E. D. Sontag, *A computational framework for a
Lyapunov-enabled analysis of biochemical reaction networks*, PLoS Comput. Biol. 16 (2020),
Eq. (1) and Methods, “Stoichiometry”, https://doi.org/10.1371/journal.pcbi.1007681. -/
noncomputable def speciesCurrent {S J : Type*} [Fintype J] (N : ReactionNetwork S J)
    (r : J → ℝ) : S → ℝ :=
  Matrix.mulVec (Matrix.of fun i j => (N.prod j i : ℝ) - N.src j i) r

/-- For a reaction network with finitely many reactions, the action of the outer product
`eⱼ γᵢᵀ` at rates `r` puts `(Γr)ᵢ` in coordinate `j` and zero elsewhere. Its restriction
to indices with `N.src j i > 0` gives the reaction–reactant generators.
Sources: Al-Radhawi, Angeli and Sontag (2020), “Characterization of RLFs” and Eq. (19),
https://doi.org/10.1371/journal.pcbi.1007681. -/
noncomputable def rankOneVelocity {S J : Type*} [Fintype J] [DecidableEq J]
    (N : ReactionNetwork S J) (j : J) (i : S) (r : J → ℝ) : J → ℝ :=
  Pi.single j (speciesCurrent N r i)

/-- For any network with finitely many reactions and any real rate vector, all its
reaction–reactant generators annihilate the rate vector if and only if every species
that occurs as a reactant has zero current. No condition is imposed on product-only species.
Sources: Derived here from the outer-product formula preceding Theorem 1 of Al-Radhawi,
Angeli and Sontag (2020), https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem forall_rankOneVelocity_eq_zero_iff {S J : Type*} [Fintype J] [DecidableEq J]
    (N : ReactionNetwork S J) (r : J → ℝ) :
    (∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ↔
      ∀ i, (∃ j, 0 < N.src j i) → speciesCurrent N r i = 0 := by
  constructor
  · rintro h i ⟨j, hj⟩
    simpa [rankOneVelocity] using congrFun (h j i hj) j
  · intro h j i hj
    simp [rankOneVelocity, h i ⟨j, hj⟩]

/-- If every species in a network with finitely many reactions is a reactant of some
reaction, the common kernel of its reaction–reactant generators is exactly `ker Γ`:
for every real rate vector, all generators vanish on it if and only if its current is zero.
Sources: Derived here from Al-Radhawi, Angeli and Sontag (2020), S1 Text, §1.2, proof of
Theorem 1, with the reactant-coverage hypothesis explicit,
https://doi.org/10.1371/journal.pcbi.1007681. -/
theorem forall_rankOneVelocity_eq_zero_iff_of_coverage {S J : Type*} [Fintype J]
    [DecidableEq J] (N : ReactionNetwork S J) (hcov : ∀ i, ∃ j, 0 < N.src j i)
    (r : J → ℝ) :
    (∀ j i, 0 < N.src j i → rankOneVelocity N j i r = 0) ↔ speciesCurrent N r = 0 := by
  rw [forall_rankOneVelocity_eq_zero_iff]
  exact ⟨fun h => funext fun i => h i (hcov i), fun h i _ => congrFun h i⟩

end Domains.Biology.SystemsBiology
