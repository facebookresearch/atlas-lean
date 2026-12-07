/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic

/-!
# Cohomological dimension of a profinite group

Let `G` be a profinite group. A discrete `G`-module is here a topological representation
`A : TopRep ℤ G` with the discrete topology on which `G` acts jointly continuously, and its
cohomology `H^q(G, A)` is Mathlib's `continuousCohomology q A`, as on the blueprint page
"Cohomology of a profinite group with discrete coefficients". Following the blueprint page
"Cohomological dimension of a profinite group":

* `ContinuousCohomology.cohomologicalDimension G` (`cd G`) is the least `n` with `H^q(G, A) = 0`
  for all `q > n` and all torsion discrete `G`-modules `A`, and `⊤` if there is none;
* `ContinuousCohomology.strictCohomologicalDimension G` (`scd G`) is the same over all discrete
  `G`-modules;
* `ContinuousCohomology.cohomologicalPDimension G p` and
  `ContinuousCohomology.strictCohomologicalPDimension G p` (`cd_p G`, `scd_p G`, for a prime `p`)
  ask only that the `p`-primary part of `H^q(G, A)` vanish.

The modules range over the universe of `G`. The definitions make sense for any topological group.

## Main results

* `ContinuousCohomology.cohomologicalDimension_le_iff` and its three companions: `cd G ≤ n` if
  and only if the vanishing condition holds at `n`.
* `ContinuousCohomology.cohomologicalDimension_le_strictCohomologicalDimension`,
  `ContinuousCohomology.cohomologicalPDimension_le_cohomologicalDimension` and their companions.
-/

@[expose] public section

namespace ContinuousCohomology

universe u

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The cohomological dimension `cd G` of `G`, as on the blueprint page "Cohomological dimension
of a profinite group": the least `n` such that `H^q(G, A) = 0` for all `q > n` and all torsion
discrete `G`-modules `A` (in the universe of `G`), and `⊤` if no such `n` exists. -/
noncomputable def cohomologicalDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
      ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat})

/-- The strict cohomological dimension `scd G` of `G`, as on the blueprint page "Cohomological
dimension of a profinite group": the least `n` such that `H^q(G, A) = 0` for all `q > n` and all
discrete `G`-modules `A` (in the universe of `G`), and `⊤` if no such `n` exists. -/
noncomputable def strictCohomologicalDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
      ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat})

variable (p : ℕ)

/-- The cohomological `p`-dimension `cd_p G` of `G` for a prime `p`, as on the blueprint page
"Cohomological dimension of a profinite group": the least `n` such that the `p`-primary part of
`H^q(G, A)` vanishes for all `q > n` and all torsion discrete `G`-modules `A` (in the universe of
`G`), and `⊤` if no such `n` exists. -/
noncomputable def cohomologicalPDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
      ∀ q, n < q → AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥})

/-- The strict cohomological `p`-dimension `scd_p G` of `G` for a prime `p`, as on the blueprint
page "Cohomological dimension of a profinite group": the least `n` such that the `p`-primary part
of `H^q(G, A)` vanishes for all `q > n` and all discrete `G`-modules `A` (in the universe of `G`),
and `⊤` if no such `n` exists. -/
noncomputable def strictCohomologicalPDimension : ℕ∞ :=
  sInf ((↑) '' {n : ℕ | ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
    Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
      ∀ q, n < q → AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥})

-- For an upward-closed set `S` of natural numbers, `sInf S ≤ n` in `ℕ∞` exactly when `n ∈ S`.
private lemma sInf_image_natCast_le_iff {S : Set ℕ} (hS : ∀ m n, m ≤ n → m ∈ S → n ∈ S)
    (n : ℕ) : sInf (((↑) : ℕ → ℕ∞) '' S) ≤ n ↔ n ∈ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨n, h, rfl⟩⟩
  rcases S.eq_empty_or_nonempty with hS0 | hS0
  · simp [hS0] at h
  · rw [sInf_image, ← ENat.natCast_sInf hS0, Nat.cast_le] at h
    exact hS _ _ h (Nat.sInf_mem hS0)

-- The `p`-primary part of a trivial group vanishes.
private lemma primaryComponent_eq_bot_of_subsingleton (M : Type*) [AddCommMonoid M]
    [Subsingleton M] : AddCommMonoid.primaryComponent M p = ⊥ :=
  eq_bot_iff.2 fun x _ ↦ (AddSubmonoid.mem_bot).2 (Subsingleton.elim x 0)

lemma cohomologicalDimension_le_iff (n : ℕ) :
    cohomologicalDimension G ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
        ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc ht q hq
  exact hm A hc ht q (hmk.trans_lt hq)

lemma strictCohomologicalDimension_le_iff (n : ℕ) :
    strictCohomologicalDimension G ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
        ∀ q, n < q → Subsingleton (continuousCohomology q A).toModuleCat := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc q hq
  exact hm A hc q (hmk.trans_lt hq)

lemma cohomologicalPDimension_le_iff (n : ℕ) :
    cohomologicalPDimension G p ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) → IsAddTorsion A →
        ∀ q, n < q →
          AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥ := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc ht q hq
  exact hm A hc ht q (hmk.trans_lt hq)

lemma strictCohomologicalPDimension_le_iff (n : ℕ) :
    strictCohomologicalPDimension G p ≤ n ↔ ∀ (A : TopRep.{u} ℤ G) [DiscreteTopology A],
      Continuous (fun x : G × A ↦ A.ρ x.1 x.2) →
        ∀ q, n < q →
          AddCommMonoid.primaryComponent (continuousCohomology q A).toModuleCat p = ⊥ := by
  refine sInf_image_natCast_le_iff (fun m k hmk hm ↦ ?_) n
  intro A _ hc q hq
  exact hm A hc q (hmk.trans_lt hq)

/-- `cd G ≤ scd G`. -/
lemma cohomologicalDimension_le_strictCohomologicalDimension :
    cohomologicalDimension G ≤ strictCohomologicalDimension G := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc _ q hq
  exact hn A hc q hq

/-- `cd_p G ≤ scd_p G`. -/
lemma cohomologicalPDimension_le_strictCohomologicalPDimension :
    cohomologicalPDimension G p ≤ strictCohomologicalPDimension G p := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc _ q hq
  exact hn A hc q hq

/-- `cd_p G ≤ cd G`. -/
lemma cohomologicalPDimension_le_cohomologicalDimension :
    cohomologicalPDimension G p ≤ cohomologicalDimension G := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc ht q hq
  have := hn A hc ht q hq
  exact primaryComponent_eq_bot_of_subsingleton p _

/-- `scd_p G ≤ scd G`. -/
lemma strictCohomologicalPDimension_le_strictCohomologicalDimension :
    strictCohomologicalPDimension G p ≤ strictCohomologicalDimension G := by
  refine sInf_le_sInf (Set.image_mono fun n hn ↦ ?_)
  intro A _ hc q hq
  have := hn A hc q hq
  exact primaryComponent_eq_bot_of_subsingleton p _

end ContinuousCohomology
