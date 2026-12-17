/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

@[expose] public section

namespace WantedExt.Biology.PositiveParameterizationRegionsWanted

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

/-- **Parameter regions via positive parameterizations** (Corollary 2): for a finite reaction
system with admissible rates, a row-reduced conservation matrix `W` with pivots `piv`, and a
surjective parameterization `Φ` of all positive equilibria by `m < n` positive coordinates,
put `s = rank(N)` and `a(u) = det M(Φ(u))`. Assume dissipativity and absence of boundary
equilibria in every class with a nonempty positive part. If `sign a(u) = (-1)^s` everywhere,
every such class has exactly one positive equilibrium, which is nondegenerate. If
`sign a(u) = (-1)^(s+1)` at a parameter `u`, its class `c = W Φ(u)` has two distinct positive
equilibria and at least one nondegenerate positive equilibrium; if all its positive equilibria
are nondegenerate, their set is finite with odd cardinality at least three.

Admissibility means globally `C¹` rates, nonnegative on the nonnegative orthant and vanishing
when a required reactant is absent, as in the source's degree criterion. Conservation rows
form a basis of the stoichiometric orthogonal complement, with normalized increasing pivots.
Dissipativity includes existence of trajectories from every point of each class with a
nonempty positive part and eventual entry of every such trajectory into a fixed compact
subset of that class. Nondegeneracy means no nonzero stoichiometric vector is in the
Jacobian kernel. The parameterization need not be injective or algebraic, and `m = d` is
not required.

Source: C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
multistationarity", PLoS Computational Biology 13 (2017), e1005751, Eqs. (7)-(10), Corollary 2,
https://doi.org/10.1371/journal.pcbi.1005751. -/
public theorem_wanted equilibrium_regions_of_positive_parameterization {n ℓ d m : ℕ}
    (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv)
    (Φ : {u : Fin m → ℝ // ∀ i, 0 < u i} →
      {x : Fin n → ℝ // (∀ i, 0 < x i) ∧ G.f x = 0})
    (hm : m < n) (hΦ : Function.Surjective Φ)
    (hdiss : G.Dissipative W)
    (hbd : ∀ c : Fin d → ℝ, (posClassSet W c).Nonempty →
      ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0) :
    let a := fun u : {u : Fin m → ℝ // ∀ i, 0 < u i} => (G.M W piv (Φ u).val).det
    ((∀ u, SignType.sign (a u) = (-1) ^ G.N.rank) →
      ∀ c : Fin d → ℝ, (posClassSet W c).Nonempty →
        (∃! x, x ∈ posClassSet W c ∧ G.f x = 0) ∧
          ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x) ∧
    (∀ u, SignType.sign (a u) = (-1) ^ (G.N.rank + 1) →
      let c := W.mulVec (Φ u).val
      (∃ x ∈ posClassSet W c, ∃ y ∈ posClassSet W c,
        x ≠ y ∧ G.f x = 0 ∧ G.f y = 0) ∧
      (∃ x ∈ posClassSet W c, G.f x = 0 ∧ G.Nondegenerate x) ∧
      ((∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x) →
        ∃ E : Finset (Fin n → ℝ),
          (∀ x, x ∈ E ↔ x ∈ posClassSet W c ∧ G.f x = 0) ∧
            3 ≤ E.card ∧ Odd E.card))

end WantedExt.Biology.PositiveParameterizationRegionsWanted
