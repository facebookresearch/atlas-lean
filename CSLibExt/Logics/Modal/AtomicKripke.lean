/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.Support
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Atomic Kripke models

States form a supported subset of an ambient action. Each state and each basic
proposition has finite support, and the transition and labelling relations
have a common finite support with the state set. A vocabulary is a whole
carrier with an action, hence equivariant as a set. The action-based presentation
uses finitely supported elements as the carrier data rather than constructing the
set-theoretic universe of sets with atoms. It allows a supported state set that is
not equivariant under the whole group.

See [Klin and Łełyk, §§3.1–3.2 and Definition 4.4](https://arxiv.org/abs/1803.06752v3).
The equality symmetry allows all permutations; the ordered symmetry allows just
order automorphisms. Only the ordinary modal model obtained by forgetting supports
is used here; the atomic fixed-point calculi are not formalized.
-/

public section

namespace Cslib.Modal.Atomic

universe u v w

variable {A : Type u}

/-- For equality atoms, every permutation is an automorphism. -/
abbrev equalitySymmetry (A : Type u) : Subgroup (Equiv.Perm A) := ⊤

/-- For ordered atoms, the automorphisms preserve and reflect the strict order. -/
def orderedSymmetry (A : Type u) [Preorder A] : Subgroup (Equiv.Perm A) where
  carrier := {σ | ∀ a b, σ a < σ b ↔ a < b}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro σ τ hs ht a b
    change σ (τ a) < σ (τ b) ↔ a < b
    exact (hs (τ a) (τ b)).trans (ht a b)
  inv_mem' := by
    intro σ hs a b
    change σ.symm a < σ.symm b ↔ a < b
    simpa only [Equiv.apply_symm_apply] using (hs (σ.symm a) (σ.symm b)).symm

/-- Membership in the ordered symmetry group is preservation and reflection of `<`. -/
theorem mem_orderedSymmetry [Preorder A] {σ : Equiv.Perm A} :
    σ ∈ orderedSymmetry A ↔ ∀ a b, σ a < σ b ↔ a < b := by
  rfl

open scoped Pointwise

variable {G : Subgroup (Equiv.Perm A)} {X : Type v} {P : Type w}

/-- For a set in an action, Mathlib's support condition is membership invariance under the
pointwise stabilizer of the atoms. This does not require invariance under the whole group. -/
theorem set_support_iff [MulAction G X] {S : Finset A} {K : Set X} :
    MulAction.Supports G (S : Set A) K ↔
      ∀ (g : fixingSubgroup G (S : Set A)) x, g • x ∈ K ↔ x ∈ K := by
  constructor
  · intro hs g x
    have hK : (g : G) • K = K :=
      hs g (fun {a} ha => (mem_fixingSubgroup_iff G).mp g.property a ha)
    change (g : G) • x ∈ K ↔ x ∈ K
    calc
      (g : G) • x ∈ K ↔ (g : G) • x ∈ (g : G) • K := by rw [hK]
      _ ↔ x ∈ K := Set.smul_mem_smul_set_iff
  · intro hs g hg
    let g' : fixingSubgroup G (S : Set A) := ⟨g, (mem_fixingSubgroup_iff G).mpr fun _ ha => hg ha⟩
    ext z
    let x := g⁻¹ • z
    have he : g • x = z := smul_inv_smul g z
    rw [← he, Set.smul_mem_smul_set_iff]
    exact (hs g' x).symm

/-- A binary relation has support `S` when its graph has Mathlib support for the diagonal action
on pairs. -/
def SupportsRelation [MulAction G X] [MulAction G P] (S : Finset A) (R : X → P → Prop) : Prop :=
  MulAction.Supports G (S : Set A) {p : X × P | R p.1 p.2}

/-- A relational support compares both arguments under the same element of the pointwise
stabilizer. -/
theorem supportsRelation_iff [MulAction G X] [MulAction G P] {S : Finset A} {R : X → P → Prop} :
    SupportsRelation (G := G) S R ↔
      ∀ (g : fixingSubgroup G (S : Set A)) x p, R (g • x) (g • p) ↔ R x p := by
  rw [SupportsRelation, set_support_iff (X := X × P)]
  exact ⟨fun h g x p => h g (x, p), fun h g ⟨x, p⟩ => h g x p⟩

/-- A state set is orbit-finite if some finite support admits a finite cover of the states
by Mathlib orbits of its pointwise stabilizer. -/
def OrbitFinite [MulAction G X] (K : Set X) : Prop :=
  ∃ S : Finset A, MulAction.Supports G (S : Set A) K ∧
    ∃ reps : Set X, reps.Finite ∧ reps ⊆ K ∧
      ∀ x ∈ K, ∃ y ∈ reps, x ∈ MulAction.orbit (fixingSubgroup G (S : Set A)) y

/-- The support and the finite cover by its stabilizer's orbits witness orbit-finiteness. -/
theorem orbitFinite_iff [MulAction G X] {K : Set X} : OrbitFinite (G := G) K ↔
    ∃ S : Finset A, MulAction.Supports G (S : Set A) K ∧
      ∃ reps : Set X, reps.Finite ∧ reps ⊆ K ∧
        ∀ x ∈ K, ∃ y ∈ reps, x ∈ MulAction.orbit (fixingSubgroup G (S : Set A)) y := by
  simp only [OrbitFinite]

/-- Every finite supported set of states is orbit-finite, taking each state as a representative. -/
theorem orbitFinite_of_finite [MulAction G X] {S : Finset A} {K : Set X}
    (hS : MulAction.Supports G (S : Set A) K) (hK : K.Finite) : OrbitFinite (G := G) K :=
  ⟨S, hS, K, hK, Set.Subset.rfl, fun x hx => ⟨x, hx, MulAction.mem_orbit_self x⟩⟩

/-- With the trivial state action, orbit-finiteness is equivalent to ordinary finiteness. -/
theorem orbitFinite_iff_finite_of_trivial [MulAction G X] (h : ∀ (g : G) (x : X), g • x = x)
    {K : Set X} : OrbitFinite (G := G) K ↔ K.Finite := by
  constructor
  · rintro ⟨S, _, reps, hr, _, hcover⟩
    apply hr.subset
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    change (g : G) • y = x at hg
    rw [h g y] at hg
    exact hg ▸ hy
  · intro hK
    apply orbitFinite_of_finite (S := ∅) _ hK
    apply set_support_iff.mpr
    intro g x
    change (g : G) • x ∈ K ↔ x ∈ K
    rw [h g x]

/-- An atomic Kripke model consists of a finitely supported state set and finitely supported
transition and basic-proposition labelling relations. Each state and each basic proposition
must itself have a finite support. The ambient actions keep the support laws well typed
without demanding that states form a sub-action under arbitrary automorphisms. -/
structure AtomicKripkeModel (G : Subgroup (Equiv.Perm A)) (X : Type v) (P : Type w)
    [MulAction G X] [MulAction G P] where
  /-- The actual states, a possibly non-equivariant subset of the ambient carrier. -/
  states : Set X
  /-- A transition between states. -/
  rel : X → X → Prop
  /-- The basic propositions true at each state. -/
  label : X → P → Prop
  /-- Every transition stays in the state set. -/
  rel_states : ∀ {x y}, rel x y → x ∈ states ∧ y ∈ states
  /-- Labels are assigned only at states. -/
  label_state : ∀ {x p}, label x p → x ∈ states
  /-- Each individual state has finite support. -/
  state_finite_support : ∀ x ∈ states, ∃ S : Finset A, MulAction.Supports G (S : Set A) x
  /-- Each proposition in the equivariant vocabulary has finite support. -/
  proposition_finite_support : ∀ p : P, ∃ S : Finset A, MulAction.Supports G (S : Set A) p
  /-- One common finite support for the state set and the two relations. -/
  supported : ∃ S : Finset A, MulAction.Supports G (S : Set A) states ∧
    SupportsRelation (G := G) S rel ∧ SupportsRelation (G := G) S label

namespace AtomicKripkeModel

variable [MulAction G X] [MulAction G P]

/-- Orbit-finiteness of an atomic Kripke model concerns its states, not its vocabulary. -/
def IsOrbitFinite (M : AtomicKripkeModel G X P) : Prop := OrbitFinite (G := G) M.states

/-- A model is deterministic if each state has exactly one successor. -/
def IsDeterministic (M : AtomicKripkeModel G X P) : Prop :=
  ∀ x ∈ M.states, ∃! y, y ∈ M.states ∧ M.rel x y

/-- Determinism asks for a unique successor in the state carrier at each state. -/
theorem isDeterministic_iff {M : AtomicKripkeModel G X P} :
    M.IsDeterministic ↔ ∀ x ∈ M.states, ∃! y, y ∈ M.states ∧ M.rel x y := by
  simp only [IsDeterministic]

/-- Forget supports and restrict to the actual states to obtain the existing Kripke model,
provided the state set is nonempty as that interface requires. -/
def toKripkeModel (M : AtomicKripkeModel G X P) (h : M.states.Nonempty) :
    KripkeModel M.states P where
  nonempty_world := by
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, hx⟩⟩
  rel x y := M.rel x.val y.val
  valuation x p := M.label x.val p

/-- The forgetful Kripke model has exactly the same edges on its restricted state carrier. -/
theorem toKripkeModel_rel (M : AtomicKripkeModel G X P) (h : M.states.Nonempty)
    (x y : M.states) : (M.toKripkeModel h).rel x y ↔ M.rel x.val y.val := by
  simp only [toKripkeModel]

/-- Truth of an ordinary Kripke atom in the forgetful model is the original label. -/
theorem toKripkeModel_atom (M : AtomicKripkeModel G X P) (h : M.states.Nonempty)
    (x : M.states) (p : P) : (M.toKripkeModel h).Satisfies x (.atom p) ↔ M.label x.val p := by
  rw [KripkeModel.satisfies_atom]
  simp only [toKripkeModel]

/-- An ordinary Kripke model is an atomic one when both actions are trivial. -/
def ofClassical (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) : AtomicKripkeModel G X P where
  states := Set.univ
  rel := M.rel
  label := M.valuation
  rel_states := fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  label_state := fun _ => Set.mem_univ _
  state_finite_support := fun x _ => ⟨∅, fun g _ => hx g x⟩
  proposition_finite_support := fun p => ⟨∅, fun g _ => hp g p⟩
  supported := by
    refine ⟨∅, set_support_iff.mpr (fun _ _ => Iff.rfl),
      supportsRelation_iff.mpr ?_, supportsRelation_iff.mpr ?_⟩
    · intro g x y
      change M.rel ((g : G) • x) ((g : G) • y) ↔ M.rel x y
      rw [hx g x, hx g y]
    · intro g x p
      change M.valuation ((g : G) • x) ((g : G) • p) ↔ M.valuation x p
      rw [hx g x, hp g p]

/-- The classical lift preserves every edge, including the direction of the transition. -/
theorem ofClassical_rel (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) (x y : X) :
    (ofClassical M hx hp).rel x y ↔ M.rel x y := by
  simp only [ofClassical]

/-- The classical lift preserves each proposition true at each world. -/
theorem ofClassical_label (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) (x : X) (p : P) :
    (ofClassical M hx hp).label x p ↔ M.valuation x p := by
  simp only [ofClassical]

/-- A classical model lifted with trivial actions is orbit-finite exactly when its world type
is finite. -/
theorem ofClassical_orbitFinite_iff (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) : (ofClassical M hx hp).IsOrbitFinite ↔ Finite X := by
  simp only [IsOrbitFinite, ofClassical, orbitFinite_iff_finite_of_trivial hx, Set.finite_univ_iff]

end AtomicKripkeModel

end Cslib.Modal.Atomic
