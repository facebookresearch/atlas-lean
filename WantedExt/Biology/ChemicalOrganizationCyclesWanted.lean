/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

/-!
# Cycles in chemical organizations

A set of species is closed when no reaction it supports produces a species outside it, and
self-maintaining when a strictly positive flux keeps every species from depleting; a closed
self-maintaining set is an organization. A reactive set meets each of its species in some
reaction it supports, and a cycle is a set of species joined in a directed causal loop. A
reactive semi-self-maintaining set strictly above a closed set always holds a new cycle, so
reactive organizations differ by cycles; species-set inclusion of reactive organizations
holds exactly when cycle-set inclusion holds, and every nonminimal reactive organization
contains a cycle.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalOrganizationCyclesWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The support of reaction `r`: the species occurring in its source complex. -/
def Support {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (r : ρ) : Finset S :=
  Finset.univ.filter (fun s => N.src r s ≠ 0)

/-- The product set of reaction `r`: the species occurring in its product complex. -/
def Products {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (r : ρ) : Finset S :=
  Finset.univ.filter (fun s => N.prod r s ≠ 0)

/-- The reactions `R_A`: those whose support is contained in `A`. -/
def ReactionsOn {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Finset ρ :=
  Finset.univ.filter (fun r => Support N r ⊆ A)

/-- `A` is closed: every reaction of `R_A` produces only species of `A`. -/
def IsClosed {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∀ r ∈ ReactionsOn N A, Products N r ⊆ A

/-- `A` is semi-self-maintaining: every species of `A` consumed by some reaction of `R_A`
is produced by some reaction of `R_A`. -/
def IsSemiSelfMaintaining {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∀ s ∈ A, (∃ r ∈ ReactionsOn N A, s ∈ Support N r) →
    ∃ r ∈ ReactionsOn N A, s ∈ Products N r

/-- `A` is self-maintaining: there is a flux vector `v`, strictly positive on `R_A`, under
which no species of `A` is depleted (`S v ≥ 0` for the stoichiometric matrix `S` of `R_A`
restricted to `A`). -/
def IsSelfMaintaining {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∃ v : ρ → ℝ, (∀ r ∈ ReactionsOn N A, 0 < v r) ∧
    ∀ a ∈ A, 0 ≤ ∑ r ∈ ReactionsOn N A, ((N.prod r a : ℝ) - (N.src r a : ℝ)) * v r

/-- `A` is an organization: a closed self-maintaining set. -/
def IsOrganization {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  IsClosed N A ∧ IsSelfMaintaining N A

/-- `A` is reactive: every species of `A` occurs in some reaction of `R_A`. -/
def IsReactive {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ]
    [DecidableEq S] (A : Finset S) : Prop :=
  ∀ s ∈ A, ∃ r ∈ ReactionsOn N A, s ∈ (Support N r ∪ Products N r)

/-- Species `a` is directly causally connected to `b`: some reaction has `a` in its support
and `b` in its product. -/
def CausallyConnected {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S]
    (a b : S) : Prop :=
  ∃ r, a ∈ Support N r ∧ b ∈ Products N r

/-- `C` is a cycle: its species are exactly the vertices of a directed causal loop
`a₁ → a₂ → ⋯ → aₙ → a₁` (`n = 1` allowed, as a self-loop); the `aᵢ` need not be distinct. -/
def IsCycle {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (C : Finset S) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → S),
    (∀ s, s ∈ C ↔ ∃ i, a i = s) ∧
    ∀ i, CausallyConnected N (a i)
      (a ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)

/-- The set of cycles contained in `A`. -/
def CyclesIn {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] (A : Finset S) :
    Set (Finset S) :=
  {C | IsCycle N C ∧ C ⊆ A}

/-- **Cycles are necessary.** If `B` is a reactive semi-self-maintaining set that strictly
contains a closed set `A`, then `B \ A` contains a cycle. **Organizations differ by
cycles.** If `O1 ⊂ O2` are reactive organizations, then `O2` contains a cycle not contained
in `O1`. **Organizations are ordered like their cycle sets.** For reactive organizations,
species-set inclusion holds exactly when cycle-set inclusion holds. **Nonminimal
organizations contain a cycle.** Every reactive organization strictly above some closed set
contains a cycle; this is the paper's "every reactive organization other than the smallest
one", since the smallest organization is the (closed) closure of the inflow.

Species and reactions range over finite types (`[Fintype S]`, `[Fintype ρ]`), and species
have decidable equality (`[DecidableEq S]`).

Source: P. Kreyssig, G. Escuela, B. Reynaert, T. Veloz, B. Ibrahim, P. Dittrich, "Cycles
and the qualitative evolution of chemical systems", PLoS ONE (2012), Methods (closure,
self-maintenance, organizations, reactive sets) and Results (Definition 1, Lemma 1 with
proof, Corollary 1), https://doi.org/10.1371/journal.pone.0045772. -/
public theorem_wanted cycles_necessary_and_organizations_ordered_by_cycles
    {S ρ : Type*} (N : ReactionNetwork S ρ) [Fintype S] [Fintype ρ] [DecidableEq S] :
    (∀ (A B : Finset S), IsReactive N B → IsSemiSelfMaintaining N B → IsClosed N A →
      A ⊂ B → ∃ C, IsCycle N C ∧ C ⊆ (B \ A)) ∧
    (∀ (O1 O2 : Finset S), IsReactive N O1 → IsOrganization N O1 → IsReactive N O2 →
      IsOrganization N O2 → O1 ⊂ O2 → ∃ C, IsCycle N C ∧ C ⊆ O2 ∧ ¬(C ⊆ O1)) ∧
    (∀ (O1 O2 : Finset S), IsReactive N O1 → IsOrganization N O1 → IsReactive N O2 →
      IsOrganization N O2 → (O1 ⊆ O2 ↔ CyclesIn N O1 ⊆ CyclesIn N O2)) ∧
    (∀ (O : Finset S), IsReactive N O → IsOrganization N O →
      (∃ A, IsClosed N A ∧ A ⊂ O) → ∃ C, IsCycle N C ∧ C ⊆ O)

end WantedExt.Biology.ChemicalOrganizationCyclesWanted
