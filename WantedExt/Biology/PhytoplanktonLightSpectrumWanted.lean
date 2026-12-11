/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.PhytoplanktonLightSpectrum

/-!
# Long-time dynamics of the nonlocal water-column problem

Only the nonlinear parabolic conclusions are deferred. Species `false` is species 1. The time
coordinate comes first, and inequalities and uniform convergence concern the closed water column,
not extensions of profiles off it. Initial data need not satisfy a flux condition at time zero.

The regular model specifies positive mortality and the differentiability of the net rates
used in the comparison arguments. Strict cross-shading is *not* imposed for disjoint spectra:
then the two equations decouple. Neither extinction from an initially empty winning species nor
persistence of an initially absent species is asserted.

Sources: Heggerud, Lam and Wang, J. Math. Biol. 86 (2023), 54, doi:10.1007/s00285-023-01890-z;
arXiv:2109.02634, §§2–4. Jiang, Lam, Lou and Wang, SIAM J. Appl. Math. 79 (2019), 716–742,
doi:10.1137/18M1221588, §§1–3.
-/

@[expose] public section

namespace PhytoplanktonLightSpectrum

open MeasureTheory Set Filter
open scoped Topology

/-- For a regular column with negative empty-column principal eigenvalues for both species,
each axis has exactly one nonzero, nonnegative stationary profile (uniqueness on `[0,L]`).
This profile is strictly positive and attracts every solution initially on that axis whose
resident population is nonzero. The all-zero equilibrium is not an exclusion equilibrium.

Hypotheses: the column is regular.
Both species satisfy the negative empty-column eigenvalue condition (P).
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Proposition 3.2; Jiang et al. (2019),
Proposition 3.11. -/
public theorem_wanted Column.monoculture_attractor {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (i : Bool) :
    ∃ v, (∀ x ∈ Icc 0 m.L, 0 < v x) ∧ m.Equilibrium (monoculture i v) ∧
    (∀ w, m.Equilibrium (monoculture i w) → (∃ x ∈ Icc 0 m.L, w x ≠ 0) → EqOn w v (Icc 0 m.L)) ∧
    ∀ u, m.Solution u → (∃ x ∈ Icc 0 m.L, 0 < u 0 i x) → EqOn (u 0 (!i)) 0 (Icc 0 m.L) →
      Approaches m.L u (monoculture i v)

/-- Suppose a regular column satisfies (P); for each species there is a positive monoculture
stationary profile, at which the other species has a strictly negative invasion eigenvalue.
Then both species persist with an initial-data-independent positive integrated biomass bound
from mixed data, and a locally asymptotically stable positive equilibrium exists.

Hypotheses: the column is regular.
Condition (P) holds.
For each resident there is a strictly positive monoculture equilibrium.
At each such equilibrium the other species has a negative invasion eigenvalue.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Propositions 3.4 and 3.6. The local
asymptotic conclusion is as in the preprint; the journal article states stability. -/
public theorem_wanted Column.coexistence_of_mutual_invasion {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hinv : ∀ i, ∃ v μ, (∀ x ∈ Icc 0 m.L, 0 < v x) ∧ m.Equilibrium (monoculture i v) ∧
      m.InvasionRate i v μ ∧ μ < 0) : m.PersistentCoexistence

/-- In a regular column satisfying (P), if the preprint's niche differentiation index is one,
both species persist from mixed data and a locally asymptotically stable positive equilibrium
exists. The cross-shading identity holds almost everywhere; no strictly negative cross-shading
derivative is assumed in the decoupled system.

Hypotheses: the column is regular.
Condition (P) holds.
The preprint’s niche differentiation index equals one.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Corollary 4.2 and Proposition 3.6. -/
public theorem_wanted Column.coexistence_of_separated_spectra {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hsep : nicheIndex (m.absorb false) (m.absorb true) = 1) : m.PersistentCoexistence := by
  apply ❰Column.coexistence_of_mutual_invasion❱ hm hp
  intro i
  obtain ⟨v, hv, he, _⟩ := ❰Column.monoculture_attractor❱ hm hp i
  obtain ⟨μ, hμ, hInv⟩ := Column.mutual_invasion_of_index_one hm hp hsep i v
  exact ⟨v, μ, hv, he, hInv, hμ⟩

/-- In a regular column satisfying (P), suppose the preprint's index is zero, the net growth
functions agree for all physical depths and cumulative biomasses, and mortalities agree at
every depth. If diffusivities agree and the first species' downward drift is smaller, every
solution starting with both species present tends uniformly to the first species' monoculture.
If instead the second species diffuses faster, both drifts equal a common value at least
`L f₁(0,0,0)`, and the common death rate is nondecreasing in depth, the solution tends uniformly
to the second species' monoculture. At equal nonpositive drift with the second diffusion larger,
the first (slower) diffuser wins instead. The winner does not depend on the initial profiles.
The strong-sinking bound uses the net rate (mortality already subtracted).

Hypotheses: the column is regular and both species satisfy (P).
The preprint’s spectral index vanishes.
The net growth functions agree on their physical domain and the depth-dependent death rates agree.
Either species 1 has smaller drift at equal diffusion, or species 2 has greater diffusion
at equal drift with `α ≥ L f₁(0,0,0)` and nondecreasing mortality, or species 1 diffuses more
slowly at equal nonpositive drift.
Sources: Heggerud, Lam and Wang, arXiv:2109.02634, Theorem 4.3 and proof of Theorem 4.4,
Lemma A.2(c); published Theorem 4.5; Jiang et al. (2019), Theorems 2.2–2.4. -/
public theorem_wanted Column.exclusion_of_identical_spectra {m : Column}
    (hm : m.Regular) (hp : m.Viable)
    (hs : nicheIndex (m.absorb false) (m.absorb true) = 0)
    (hf : ∀ x ∈ Icc 0 m.L, ∀ p ≥ 0, m.netGrowth false x p = m.netGrowth true x p)
    (hd : EqOn (m.death false) (m.death true) (Icc 0 m.L)) (i : Bool)
    (hwin : (i = false ∧ m.diffusion false = m.diffusion true ∧ m.drift false < m.drift true) ∨
      (i = true ∧ m.diffusion false < m.diffusion true ∧ m.drift false = m.drift true ∧
       m.netGrowth false 0 0 * m.L ≤ m.drift false ∧ MonotoneOn (m.death false) (Icc 0 m.L)) ∨
      (i = false ∧ m.diffusion false < m.diffusion true ∧ m.drift false = m.drift true ∧
       m.drift false ≤ 0)) :
    ∃ v, (∀ x ∈ Icc 0 m.L, 0 < v x) ∧ m.Equilibrium (monoculture i v) ∧
      ∀ u, m.Solution u → (∀ j, ∃ x ∈ Icc 0 m.L, 0 < u 0 j x) → Approaches m.L u (monoculture i v)

end PhytoplanktonLightSpectrum
