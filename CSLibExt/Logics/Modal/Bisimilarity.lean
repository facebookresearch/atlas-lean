/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Bisimulation

/-!
# Composition and maximality of Kripke bisimulations

Reversing or composing bisimulation relations gives a bisimulation. Relating two worlds
whenever some bisimulation relates them gives the largest bisimulation between the models.
In particular, bisimilarity is an equivalence relation on the worlds of any one model.
-/

@[expose] public section

namespace Cslib.Modal.Bisimulation

universe u v w x

variable {Atom : Type u} {W : Type v} {V : Type w} {U : Type x}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} {P : KripkeModel U Atom}
variable {R : W → V → Prop} {S : V → U → Prop}

/-- Equality is a bisimulation from a model to itself. -/
theorem diagonal (M : KripkeModel W Atom) : Bisimulation M M Eq where
  atom_iff := by
    rintro _ _ rfl _
    exact Iff.rfl
  forth := by
    rintro _ _ w' rfl h
    exact ⟨w', h, rfl⟩
  back := by
    rintro _ _ w' rfl h
    exact ⟨w', h, rfl⟩

/-- A bisimulation with its two coordinates reversed is a bisimulation in the other direction. -/
theorem flip (h : Bisimulation M N R) : Bisimulation N M (fun v w => R w v) where
  atom_iff hR a := (h.atom_iff hR a).symm
  forth := h.back
  back := h.forth

/-- Compose two bisimulations by taking a common intermediate world. It need not be unique. -/
theorem comp (h : Bisimulation M N R) (k : Bisimulation N P S) :
    Bisimulation M P (fun w u => ∃ v, R w v ∧ S v u) where
  atom_iff := by
    rintro _ _ ⟨_, hwv, hvu⟩ a
    exact (h.atom_iff hwv a).trans (k.atom_iff hvu a)
  forth := by
    rintro _ _ _ ⟨_, hwv, hvu⟩ edge
    obtain ⟨v', hv', hR⟩ := h.forth hwv edge
    obtain ⟨u', hu', hS⟩ := k.forth hvu hv'
    exact ⟨u', hu', v', hR, hS⟩
  back := by
    rintro _ _ _ ⟨_, hwv, hvu⟩ edge
    obtain ⟨v', hv', hS⟩ := k.back hvu edge
    obtain ⟨w', hw', hR⟩ := h.back hwv hv'
    exact ⟨w', hw', v', hR, hS⟩

/-- Every bisimulation relation is contained in bisimilarity. -/
theorem to_bisimilar (h : Bisimulation M N R) {w : W} {v : V} (hR : R w v) :
    Bisimilar M N w v :=
  ⟨R, h, hR⟩

/-- The relation of bisimilarity is itself a bisimulation. Together with `to_bisimilar`,
this makes it the largest bisimulation between the two models. -/
theorem Bisimilar.isBisimulation (M : KripkeModel W Atom) (N : KripkeModel V Atom) :
    Bisimulation M N (Bisimilar M N) where
  atom_iff := by
    rintro _ _ ⟨R, h, hR⟩ a
    exact h.atom_iff hR a
  forth := by
    rintro _ _ _ ⟨R, h, hR⟩ edge
    obtain ⟨v', hv', hR'⟩ := h.forth hR edge
    exact ⟨v', hv', h.to_bisimilar hR'⟩
  back := by
    rintro _ _ _ ⟨R, h, hR⟩ edge
    obtain ⟨w', hw', hR'⟩ := h.back hR edge
    exact ⟨w', hw', h.to_bisimilar hR'⟩

/-- Every pointed model is bisimilar to itself. -/
theorem Bisimilar.refl (M : KripkeModel W Atom) (w : W) : Bisimilar M M w w :=
  (diagonal M).to_bisimilar (Eq.refl w)

/-- Bisimilarity is symmetric, including between different world types. -/
theorem Bisimilar.symm {w : W} {v : V} (h : Bisimilar M N w v) : Bisimilar N M v w :=
  ((Bisimilar.isBisimulation M N).flip).to_bisimilar h

/-- Bisimilarity is transitive, including between three different world types. -/
theorem Bisimilar.trans {w : W} {v : V} {u : U}
    (h : Bisimilar M N w v) (k : Bisimilar N P v u) : Bisimilar M P w u :=
  ((Bisimilar.isBisimulation M N).comp (Bisimilar.isBisimulation N P)).to_bisimilar ⟨v, h, k⟩

/-- Bisimilarity within a model is an equivalence relation on its worlds. -/
theorem Bisimilar.equivalence (M : KripkeModel W Atom) : Equivalence (Bisimilar M M) :=
  ⟨Bisimilar.refl M, Bisimilar.symm, Bisimilar.trans⟩

end Cslib.Modal.Bisimulation
