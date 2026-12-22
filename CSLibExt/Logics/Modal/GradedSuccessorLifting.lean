/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Graded successor counts under bounded morphisms

A bounded morphism maps the successors satisfying a pulled-back predicate
onto the target successors satisfying that predicate. Injectivity on each
successor set upgrades the map to an equivalence, preserving and reflecting
every finite lower bound on the number of distinct successors. Conversely,
preserving the threshold two on singleton target predicates already forces
that local injectivity, with no finiteness assumption on either model.
-/

public section

namespace Cslib.Modal

universe u v a

variable {W : Type u} {V : Type v} {Atom : Type a}

/-- At least `n` distinct successors of `x` satisfy `P`. -/
@[expose] def KripkeModel.HasAtLeastSuccessors (M : KripkeModel W Atom)
    (x : W) (P : W → Prop) (n : Nat) : Prop :=
  Nonempty (Function.Embedding (Fin n) {y // M.rel x y ∧ P y})

private def twoEmbedding {A : Type*} (a b : A) (distinct : a ≠ b) :
    Function.Embedding (Fin 2) A where
  toFun i := if i = 0 then a else b
  inj' := by
    intro i j eq
    have casesTwo (k : Fin 2) : k = 0 ∨ k = 1 := by
      have hk := k.isLt
      have casesVal : k.val = 0 ∨ k.val = 1 := by omega
      exact casesVal.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))
    have ne : (1 : Fin 2) ≠ 0 := by decide
    rcases casesTwo i with rfl | rfl <;> rcases casesTwo j with rfl | rfl
    · rfl
    · exact (distinct (by simpa [ne] using eq)).elim
    · exact (distinct ((show b = a by simpa [ne] using eq).symm)).elim
    · rfl

/-- The threshold two is equivalent to having a pair of unequal witnesses. -/
theorem KripkeModel.hasAtLeastSuccessors_two_iff (M : KripkeModel W Atom) (x : W) (P : W → Prop) :
    M.HasAtLeastSuccessors x P 2 ↔ ∃ y z, M.rel x y ∧ P y ∧ M.rel x z ∧ P z ∧ y ≠ z := by
  constructor
  · rintro ⟨e⟩
    refine ⟨(e 0).val, (e 1).val, (e 0).property.1, (e 0).property.2,
      (e 1).property.1, (e 1).property.2, ?_⟩
    intro same
    exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (Subtype.ext same))
  · rintro ⟨y, z, hy, py, hz, pz, ne⟩
    exact ⟨twoEmbedding ⟨y, hy, py⟩ ⟨z, hz, pz⟩ (fun e ↦ ne (congrArg Subtype.val e))⟩

namespace BoundedMorphism

variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} (f : BoundedMorphism M N)

/-- Apply a bounded morphism to successors having the specified target property. -/
@[expose] def filteredSuccessorMap (x : W) (P : V → Prop) :
    {y // M.rel x y ∧ P (f y)} → {v // N.rel (f x) v ∧ P v} :=
  fun y ↦ ⟨f y.val, f.forth y.property.1, y.property.2⟩

/-- Back lifts every target successor without changing the specified property. -/
theorem filteredSuccessorMap_surjective (x : W) (P : V → Prop) :
    Function.Surjective (f.filteredSuccessorMap x P) := by
  rintro ⟨v, edge, prop⟩
  obtain ⟨y, hy, same⟩ := f.back edge
  exact ⟨⟨y, hy, same.symm ▸ prop⟩, Subtype.ext same⟩

/-- Injectivity on successors gives an equivalence of the filtered successor sets. -/
noncomputable def filteredSuccessorEquiv (x : W) (P : V → Prop)
    (inj : ∀ y z, M.rel x y → M.rel x z → f y = f z → y = z) :
    {y // M.rel x y ∧ P (f y)} ≃ {v // N.rel (f x) v ∧ P v} :=
  Equiv.ofBijective (f.filteredSuccessorMap x P)
    ⟨fun {y z} h ↦ Subtype.ext (inj y.val z.val y.property.1 z.property.1 (congrArg Subtype.val h)),
      f.filteredSuccessorMap_surjective x P⟩

/-- When successors lift uniquely, finite lower bounds agree on any target predicate. -/
theorem hasAtLeastSuccessors_iff (x : W) (P : V → Prop) (n : Nat)
    (inj : ∀ y z, M.rel x y → M.rel x z → f y = f z → y = z) :
    M.HasAtLeastSuccessors x (fun y ↦ P (f y)) n ↔ N.HasAtLeastSuccessors (f x) P n := by
  let e := f.filteredSuccessorEquiv x P inj
  constructor
  · rintro ⟨g⟩
    exact ⟨g.trans e.toEmbedding⟩
  · rintro ⟨g⟩
    exact ⟨g.trans e.symm.toEmbedding⟩

/-- If testing a target singleton at threshold two never loses witnesses,
then the map is injective on each source successor set, and conversely. -/
theorem successorInjectivity_iff_preserves_two_singletons :
    (∀ x y z, M.rel x y → M.rel x z → f y = f z → y = z) ↔
      ∀ x v, M.HasAtLeastSuccessors x (fun y ↦ f y = v) 2 →
        N.HasAtLeastSuccessors (f x) (fun w ↦ w = v) 2 := by
  constructor
  · intro inj x v
    exact (f.hasAtLeastSuccessors_iff x (fun w ↦ w = v) 2 (inj x)).mp
  · intro preserves x y z hy hz same
    by_contra different
    have src := (M.hasAtLeastSuccessors_two_iff x (fun w ↦ f w = f y)).mpr
      ⟨y, z, hy, rfl, hz, same.symm, different⟩
    obtain ⟨b, c, _, hb, _, hc, ne⟩ :=
      (N.hasAtLeastSuccessors_two_iff (f x) (fun w ↦ w = f y)).mp (preserves x (f y) src)
    exact ne (hb.trans hc.symm)

end BoundedMorphism
end Cslib.Modal
