/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.SupIndep

/-!
# Network translation and positive dependence of reaction vectors

Talabis and Mendoza compare a chemical reaction network with its *translates*: kinetic systems
on the same species whose reactions carry the same total kinetics for each reaction vector.
Writing `reactionVector` for `y' - y` over the reals and `intReactionVector` for it over the
integers, a kinetic system `(Nt, Kt)` is a translation of `(N, K)` when, for every integer
vector `ζ` and every nonnegative state `x`,

`∑_{q : y' - y = ζ} K q x = ∑_{q̃ : z' - z = ζ} Kt q̃ x`,

which is `IsTranslation`. The source shows that such a system has the same reaction vectors
and the same stoichiometric subspace, and is dynamically equivalent to the original.

The network is *positively dependent*, `IsPositivelyDependent`, when some strictly positive
combination of its reaction vectors vanishes, and its *stoichiometric cone*,
`stoichiometricCone`, is the set of nonnegative combinations of them. The networks here are
those of `MathlibExt.Dynamics.PolynomialNetworks.Deficiency`, with its `stoichiometricSubspace`,
`massActionField` and `IsWeaklyReversible`; `massActionKinetics` is the mass-action kinetics
`k q ∏ x^y` of a rate vector.

## Main statements

* `tfae_isPositivelyDependent`: the page's theorem, the equivalence, for a mass-action system
  with positive rate constants, of positive dependence, a strictly positive vector in the
  kernel of the stoichiometric matrix, the cone filling the stoichiometric subspace, a
  positive equilibrium for some positive rate constants, and a weakly reversible translate.
* `isPositivelyDependent_of_isWeaklyReversible`: every weakly reversible network is positively
  dependent (the source's Corollary 2).
* `isPositivelyDependent_iff_forall_subnetwork`: for an independent decomposition, the network
  is positively dependent exactly when each part is.

Source: Dylan Antonio Talabis and Eduardo Mendoza, "Network transformation-based analysis of
biochemical systems", Journal of Mathematical Biology 89 (2024), 62, Definitions 1 and 3,
Propositions 1-3, Corollaries 1-3 and Theorem 1,
https://doi.org/10.1007/s00285-024-02152-2 (preprint arXiv:2308.12586).
-/

@[expose] public section

namespace WantedExt.Biology.SystemsBiology.NetworkTranslationWanted

open Finset MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ rho' ι : Type*}

/-- The reaction vector `y' - y` of reaction `r`, over the reals.

Source: Talabis and Mendoza (2024), the stoichiometric matrix of a network. -/
def reactionVector (N : ReactionNetwork S ρ) (r : ρ) : S → ℝ :=
  fun s => (N.prod r s : ℝ) - N.src r s

/-- The reaction vector `y' - y` of reaction `r`, over the integers, along which the reactions
of a translation are matched.

Source: Talabis and Mendoza (2024), Definition 1. -/
def intReactionVector (N : ReactionNetwork S ρ) (r : ρ) : S → ℤ :=
  fun s => (N.prod r s : ℤ) - N.src r s

/-- The mass-action kinetics `K q x = k q ∏_s x_s ^ y_{q,s}` of a rate vector `k`.

Source: Talabis and Mendoza (2024), mass-action kinetic systems. -/
noncomputable def massActionKinetics [Fintype S] (N : ReactionNetwork S ρ) (k : ρ → ℝ)
    (r : ρ) (x : S → ℝ) : ℝ :=
  k r * ∏ s, x s ^ N.src r s

/-- The **stoichiometric map** `a ↦ ∑_r a_r (y'_r - y_r)`, the linear map whose matrix is the
stoichiometric matrix `N` and whose image is the stoichiometric subspace.

Source: Talabis and Mendoza (2024), the stoichiometric matrix of a network. -/
noncomputable def stoichiometricMap [Fintype ρ] (N : ReactionNetwork S ρ) :
    (ρ → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun a := ∑ r, a r • reactionVector N r
  map_add' a b := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [smul_smul, Finset.smul_sum]

/-- The network is **positively dependent**: some strictly positive combination of its
reaction vectors vanishes.

Source: Talabis and Mendoza (2024), Definition 3. -/
def IsPositivelyDependent [Fintype ρ] (N : ReactionNetwork S ρ) : Prop :=
  ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∑ r, k r • reactionVector N r = 0

/-- The **stoichiometric cone**: the nonnegative combinations of the reaction vectors.

Source: Talabis and Mendoza (2024), Definition 4. -/
def stoichiometricCone [Fintype ρ] (N : ReactionNetwork S ρ) : Set (S → ℝ) :=
  {v | ∃ α : ρ → ℝ, (∀ r, 0 ≤ α r) ∧ v = ∑ r, α r • reactionVector N r}

/-- The part of `N` carrying the reactions that `part` sends to `i`.

Source: Talabis and Mendoza (2024), decompositions of a network. -/
def subnetwork (N : ReactionNetwork S ρ) (part : ρ → ι) (i : ι) :
    ReactionNetwork S {r : ρ // part r = i} where
  src r := N.src r.1
  prod r := N.prod r.1

/-- The decomposition of `N` given by `part` is **independent**: the stoichiometric subspaces
of its parts are independent and together span that of `N`.

Source: Talabis and Mendoza (2024), independent decompositions. -/
def IsIndependentDecomposition (N : ReactionNetwork S ρ) (part : ρ → ι) : Prop :=
  iSupIndep (fun i => (subnetwork N part i).stoichiometricSubspace) ∧
    ⨆ i, (subnetwork N part i).stoichiometricSubspace = N.stoichiometricSubspace

/-- `K` is a **kinetics** on `N`: nonnegative on nonnegative states, and positive at a state
holding every species of the reaction's reactant complex.

Source: Talabis and Mendoza (2024), Section 2, the definition of a kinetics. -/
def IsKinetics (N : ReactionNetwork S ρ) (K : ρ → (S → ℝ) → ℝ) : Prop :=
  ∀ r : ρ, ∀ x : S → ℝ, (∀ s, 0 ≤ x s) →
    0 ≤ K r x ∧ ((∀ s, 0 < N.src r s → 0 < x s) → 0 < K r x)

open scoped Classical in
/-- `(Nt, Kt)` is a **translation** of `(N, K)`: for every integer vector `ζ` and every
nonnegative state, the two systems put the same total kinetics on the reactions of reaction
vector `ζ`.

Source: Talabis and Mendoza (2024), Definition 1 with its equation (1). -/
def IsTranslation [Fintype S] [Fintype ρ] [Fintype rho'] (N : ReactionNetwork S ρ)
    (K : ρ → (S → ℝ) → ℝ) (Nt : ReactionNetwork S rho') (Kt : rho' → (S → ℝ) → ℝ) : Prop :=
  IsKinetics Nt Kt ∧
  ∀ ζ : S → ℤ, ∀ x : S → ℝ, (∀ s, 0 ≤ x s) →
    ∑ r ∈ univ.filter fun r => intReactionVector N r = ζ, K r x =
      ∑ r ∈ univ.filter fun r => intReactionVector Nt r = ζ, Kt r x

/-- **Positive dependence and its equivalent forms** (Talabis and Mendoza, Theorem 1 with
Propositions 1-3). Let `N` be a reaction network on finitely many species with finitely many
reactions, and `k` a strictly positive rate vector, giving the mass-action system `(N, K)`.
The following are equivalent:

1. `N` is positively dependent;
2. the kernel of the stoichiometric map `a ↦ ∑_r a_r (y'_r - y_r)` contains a strictly
   positive vector;
3. the stoichiometric cone is the whole stoichiometric subspace;
4. for some strictly positive rate vector the mass-action system has a positive equilibrium;
5. `(N, K)` has a translation whose network is weakly reversible.

Source: Talabis and Mendoza (2024), Theorem 1, with Propositions 1-3. -/
theorem_wanted tfae_isPositivelyDependent [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) (hk : ∀ r, 0 < k r) :
    [IsPositivelyDependent N,
      ∃ a ∈ LinearMap.ker (stoichiometricMap N), ∀ r, 0 < a r,
      stoichiometricCone N = (N.stoichiometricSubspace : Set (S → ℝ)),
      ∃ k' : ρ → ℝ, (∀ r, 0 < k' r) ∧
        ∃ x : S → ℝ, (∀ s, 0 < x s) ∧ N.massActionField k' x = 0,
      ∃ (rho2 : Type) (_ : Fintype rho2) (Nt : ReactionNetwork S rho2)
          (Kt : rho2 → (S → ℝ) → ℝ),
        IsTranslation N (massActionKinetics N k) Nt Kt ∧ Nt.IsWeaklyReversible].TFAE

/-- **A weakly reversible network is positively dependent** (Talabis and Mendoza,
Corollary 2).

Source: Talabis and Mendoza (2024), Corollary 2. -/
theorem_wanted isPositivelyDependent_of_isWeaklyReversible [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hN : N.IsWeaklyReversible) : IsPositivelyDependent N

/-- **Positive dependence passes to and from an independent decomposition** (Talabis and
Mendoza, Corollary 3). For a decomposition of `N` into finitely many parts whose
stoichiometric subspaces are independent and span that of `N`, the network is positively
dependent exactly when every part is.

Source: Talabis and Mendoza (2024), Corollary 3. -/
theorem_wanted isPositivelyDependent_iff_forall_subnetwork [Fintype S] [Fintype ρ] [Fintype ι]
    [DecidableEq ι] (N : ReactionNetwork S ρ) (part : ρ → ι)
    (hpart : IsIndependentDecomposition N part) :
    IsPositivelyDependent N ↔ ∀ i, IsPositivelyDependent (subnetwork N part i)

end WantedExt.Biology.SystemsBiology.NetworkTranslationWanted
