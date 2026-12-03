/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Modal.Unary.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Modal logic of the RCC8 region relations

A region is a nonempty regular closed subset of a topological space. The eight RCC8
relations compare regions by their sets and interiors. We use one unary modal operator for
each relation, with valuations on the chosen family of regions. We also define validity
for full regular closed families and for their convex and rectangular Euclidean variants.

See [Lutz and Wolter, *Modal logics of topological relations*, §§2–4][rcc8].

[rcc8]: https://arxiv.org/abs/cs/0605064v2
-/

@[expose] public section

namespace Cslib.Modal.RCC8

open Logic.Modal
open scoped Logic.Modal.Proposition

universe u

/-- A region is a nonempty subset equal to the closure of its interior. -/
structure Region (X : Type*) [TopologicalSpace X] where
  /-- The subset represented by the region. -/
  carrier : Set X
  /-- The region is nonempty. -/
  nonempty : carrier.Nonempty
  /-- The region is regular closed. -/
  closure_interior : closure (interior carrier) = carrier

/-- The eight Egenhofer–Franzosa relations. The last two are the converses of the two
proper-part relations. -/
inductive Rel where
  | dc
  | ec
  | po
  | eq
  | tpp
  | ntpp
  | tppi
  | ntppi
  deriving DecidableEq

variable {X Atom : Type*} [TopologicalSpace X]

/-- The RCC8 relation indexed by `r`, comparing two nonempty regular closed regions.
Tangential proper parts are strict subsets not contained in the larger interior;
non-tangential proper parts are strict subsets that are contained in that interior. -/
def Rel.Holds (r : Rel) (s t : Region X) : Prop :=
  match r with
  | .dc => Disjoint s.carrier t.carrier
  | .ec => Disjoint (interior s.carrier) (interior t.carrier) ∧ ¬ Disjoint s.carrier t.carrier
  | .po => ¬ Disjoint (interior s.carrier) (interior t.carrier) ∧
      ¬ s.carrier ⊆ t.carrier ∧ ¬ t.carrier ⊆ s.carrier
  | .eq => s.carrier = t.carrier
  | .tpp => s.carrier ⊆ t.carrier ∧ ¬ s.carrier ⊆ interior t.carrier ∧ s.carrier ≠ t.carrier
  | .ntpp => s.carrier ⊆ interior t.carrier ∧ s.carrier ≠ t.carrier
  | .tppi => t.carrier ⊆ s.carrier ∧ ¬ t.carrier ⊆ interior s.carrier ∧ t.carrier ≠ s.carrier
  | .ntppi => t.carrier ⊆ interior s.carrier ∧ t.carrier ≠ s.carrier

/-- Equality of underlying sets is equality of regions. -/
theorem holds_eq_iff (s t : Region X) : Rel.eq.Holds s t ↔ s = t := by
  constructor
  · cases s
    cases t
    intro h
    cases h
    rfl
  · rintro rfl
    rfl

/-- Some RCC8 relation holds between each pair of regions. -/
theorem exists_rel (s t : Region X) : ∃ r : Rel, r.Holds s t := by
  classical
  by_cases he : s.carrier = t.carrier
  · exact ⟨.eq, he⟩
  by_cases hd : Disjoint s.carrier t.carrier
  · exact ⟨.dc, hd⟩
  by_cases hi : Disjoint (interior s.carrier) (interior t.carrier)
  · exact ⟨.ec, hi, hd⟩
  by_cases hs : s.carrier ⊆ t.carrier
  · by_cases h : s.carrier ⊆ interior t.carrier
    · exact ⟨.ntpp, h, he⟩
    · exact ⟨.tpp, hs, h, he⟩
  by_cases ht : t.carrier ⊆ s.carrier
  · by_cases h : t.carrier ⊆ interior s.carrier
    · exact ⟨.ntppi, h, Ne.symm he⟩
    · exact ⟨.tppi, ht, h, Ne.symm he⟩
  · exact ⟨.po, hi, hs, ht⟩

/-- The modal signature has one unary operator for each RCC8 relation. -/
abbrev Signature := PFunctor.linear.{0, 0} Rel

/-- RCC8 formulas are indexed unary modal propositions in the RCC8 signature. -/
abbrev Formula (Atom : Type*) := Logic.Modal.Proposition Signature Atom

/-- The concrete frame induced by a family of regions. Each label selects one RCC8 relation. -/
def frame (W : Set (Region X)) : Cslib.Frame W Signature :=
  Cslib.Frame.ofRelations fun r s t ↦ r.Holds s.val t.val

/-- Equip a concrete region frame with a valuation of its propositional atoms. -/
def model (W : Set (Region X)) (valuation : W → Atom → Prop) :
    Logic.Modal.Model W Signature Atom :=
  ⟨frame W, valuation⟩

/-- A box for relation `r` is true at `s` exactly when its argument is true at every region
of the family related to `s` by `r`. -/
theorem satisfies_box_iff {W : Set (Region X)} (v : W → Atom → Prop)
    (r : Rel) (s : W) (φ : Formula Atom) :
    Logic.Modal.Satisfies (model W v) s (Logic.HasDynamicBox.dynBox r φ) ↔
      ∀ t : W, r.Holds s.val t.val → Logic.Modal.Satisfies (model W v) t φ :=
  Logic.Modal.Satisfies.dynBox_iff_forall

/-- A formula is valid on a concrete region family if it is true at every region for every
valuation of its atoms. -/
def ValidOn (W : Set (Region X)) (φ : Formula Atom) : Prop :=
  Logic.InferenceSystem.derivation (Logic.Modal.Axiom (frame W)) φ

/-- A concrete region structure bundles its own ambient space, topology and region family. -/
structure RegionStructure where
  /-- The ambient carrier in which regions live. -/
  Space : Type u
  /-- The topology of this particular space. -/
  topology : TopologicalSpace Space
  /-- The worlds of the structure, chosen from the regular closed regions in its topology. -/
  regions : Set (@Region Space topology)

/-- Bundle the family on the given topological space as a concrete region structure. -/
def RegionStructure.ofFamily (W : Set (Region X)) : RegionStructure :=
  ⟨X, inferInstance, W⟩

/-- Validity on a concrete structure uses that structure's topology and family. -/
def RegionStructure.Valid (S : RegionStructure) (φ : Formula Atom) : Prop :=
  letI := S.topology
  ValidOn S.regions φ

/-- Validity of a formula in a class of concrete region structures. Neither the space
nor its topology is fixed across structures. -/
def ValidIn (structures : Set RegionStructure) (φ : Formula Atom) : Prop :=
  ∀ S ∈ structures, S.Valid φ

/-- The RCC8 modal logic of a class of concrete region structures is its set of valid formulas. -/
def logicOf (structures : Set RegionStructure) (Atom : Type*) : Set (Formula Atom) :=
  {φ | ValidIn structures φ}

/-- The full regular closed structures on all nonempty spaces in universe `u`. -/
def topStructures : Set RegionStructure.{u} :=
  {S | Nonempty S.Space ∧ S.regions = Set.univ}

/-- The modal logic of all full regular closed region structures on nonempty topological
spaces. The ambient space is taken in the universe of the type of atoms. -/
def ValidTop {Atom : Type u} (φ : Formula Atom) : Prop :=
  ValidIn topStructures.{u} φ

/-- TOP validity reduces to validity on the full family of each nonempty space. -/
theorem validTop_iff {Atom : Type u} (φ : Formula Atom) :
    ValidTop φ ↔ ∀ (X : Type u) (t : TopologicalSpace X) (_ : Nonempty X),
      letI := t
      ValidOn (Set.univ : Set (Region X)) φ := by
  constructor
  · intro h X t hX
    exact h ⟨X, t, Set.univ⟩ ⟨hX, rfl⟩
  · intro h S hS
    rcases S with ⟨X, t, W⟩
    rcases hS with ⟨hX, hW⟩
    change W = Set.univ at hW
    subst W
    exact h X t hX

/-- In Euclidean dimension `n`, the full convex family consists of all convex regions. -/
def convexFamily (n : ℕ) : Set (Region (Fin n → ℝ)) := {s | Convex ℝ s.carrier}

/-- The full rectangular family in dimension `n`: products of non-singleton closed intervals.
Each interval may be bounded, a closed ray, or the whole real line. -/
def rectangularFamily (n : ℕ) : Set (Region (Fin n → ℝ)) :=
  {s | ∃ intervals : Fin n → Set ℝ,
    (∀ i, IsClosed (intervals i) ∧ (intervals i).OrdConnected ∧ (intervals i).Nontrivial) ∧
      s.carrier = Set.univ.pi intervals}

/-- The three full families of regions in a Euclidean space. -/
inductive EuclideanFamily where
  | regularClosed
  | convex
  | rectangular

/-- The selected region family in positive dimension `n + 1`. -/
def euclideanRegions (n : ℕ) : EuclideanFamily → Set (Region (Fin (n + 1) → ℝ))
  | .regularClosed => Set.univ
  | .convex => convexFamily (n + 1)
  | .rectangular => rectangularFamily (n + 1)

/-- The concrete structure on the chosen Euclidean family. -/
def euclideanStructure (n : ℕ) (family : EuclideanFamily) : RegionStructure :=
  RegionStructure.ofFamily (euclideanRegions n family)

/-- Validity of `φ` on the chosen full family in dimension `n + 1`. -/
def ValidEuclidean (n : ℕ) (family : EuclideanFamily) (φ : Formula Atom) : Prop :=
  ValidOn (euclideanRegions n family) φ

/-- Each full Euclidean family gives validity in a singleton class. -/
theorem validEuclidean_iff_validIn (n : ℕ) (family : EuclideanFamily) (φ : Formula Atom) :
    ValidEuclidean n family φ ↔ ValidIn {euclideanStructure n family} φ := by
  constructor
  · intro h S hS
    rcases Set.mem_singleton_iff.mp hS with rfl
    exact h
  · intro h
    exact h (euclideanStructure n family) (by simp)

end Cslib.Modal.RCC8
