/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.OrbitFinite
public import CSLibExt.Logics.Modal.Kripke

/-!
# Atomic Kripke models

An atomic Kripke model has a supported set of states, a supported transition relation, and a
supported labelling relation over a vocabulary of finitely supported basic propositions. The
state set need not be invariant under the entire symmetry group.

The group can act on any atom type. The equality atoms use all permutations of a countably
infinite set, and the ordered atoms use order automorphisms of the rationals. See [Klin and Łełyk,
§§2–3 and Definition 4.4](https://arxiv.org/abs/1803.06752v3).
-/

public section

namespace Cslib.Modal.Atomic

open Cslib.Nominal
open scoped Pointwise

/-- An atomic Kripke model over an atom type `A` and a symmetry group `G` acting on `A`.
The state set, transition relation and labelling relation share a finite support; each state and
basic proposition also has finite support. The source's equality and ordered atoms are instances. -/
structure AtomicKripkeModel (G A X P : Type*) [Group G] [MulAction G A]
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

variable {G A X P : Type*} [Group G] [MulAction G A] [MulAction G X] [MulAction G P]

/-- An atomic Kripke model is orbit-finite when its set of states is orbit-finite. -/
def IsOrbitFinite (M : AtomicKripkeModel G A X P) : Prop := OrbitFinite (G := G) (A := A) M.states

/-- A model is deterministic if each state has exactly one successor in the state set. -/
@[expose] def IsDeterministic (M : AtomicKripkeModel G A X P) : Prop :=
  ∀ x ∈ M.states, ∃! y, y ∈ M.states ∧ M.rel x y

/-- The Kripke model on the states of `M`, assumed nonempty, with its transitions and labelling. -/
def toKripkeModel (M : AtomicKripkeModel G A X P) (h : M.states.Nonempty) :
    KripkeModel M.states P where
  nonempty_world := by
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, hx⟩⟩
  rel x y := M.rel x.val y.val
  valuation x p := M.label x.val p

/-- The forgetful Kripke model has exactly the same edges on its restricted state carrier. -/
theorem toKripkeModel_rel (M : AtomicKripkeModel G A X P) (h : M.states.Nonempty)
    (x y : M.states) : (M.toKripkeModel h).rel x y ↔ M.rel x.val y.val := by
  simp only [toKripkeModel]

/-- Truth of an ordinary Kripke atom in the forgetful model is the original label. -/
theorem toKripkeModel_atom (M : AtomicKripkeModel G A X P) (h : M.states.Nonempty)
    (x : M.states) (p : P) : (M.toKripkeModel h).Satisfies x (.atom p) ↔ M.label x.val p := by
  rw [KripkeModel.satisfies_atom]
  simp only [toKripkeModel]

/-- An ordinary Kripke model is an atomic one when the state and proposition actions are trivial. -/
def ofClassical (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) : AtomicKripkeModel G A X P where
  states := Set.univ
  rel := M.rel
  label := M.valuation
  rel_states := fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  label_state := fun _ => Set.mem_univ _
  state_finite_support := fun x _ => ⟨∅, fun g _ => hx g x⟩
  proposition_finite_support := fun p => ⟨∅, fun g _ => hp g p⟩
  supported := by
    refine ⟨∅, set_support_iff.mpr (fun _ _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩),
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
    (ofClassical (A := A) M hx hp).rel x y ↔ M.rel x y := by
  simp only [ofClassical]

/-- The classical lift preserves each proposition true at each world. -/
theorem ofClassical_label (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) (x : X) (p : P) :
    (ofClassical (A := A) M hx hp).label x p ↔ M.valuation x p := by
  simp only [ofClassical]

/-- A classical model lifted with trivial actions is orbit-finite exactly when its world type
is finite. -/
theorem ofClassical_orbitFinite_iff (M : KripkeModel X P) (hx : ∀ (g : G) (x : X), g • x = x)
    (hp : ∀ (g : G) (p : P), g • p = p) :
    (ofClassical (A := A) M hx hp).IsOrbitFinite ↔ Finite X := by
  simp only [IsOrbitFinite, ofClassical, orbitFinite_iff_finite_of_trivial hx, Set.finite_univ_iff]

end AtomicKripkeModel
end Cslib.Modal.Atomic
