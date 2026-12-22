/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Left cancellation for bounded Kripke morphisms

An injective bounded morphism can be cancelled on the left. Conversely,
two distinct worlds with the same image give a witness against cancellation.
Use pairs of worlds with equal images and coordinatewise accessibility.
Each projection is bounded: the back condition matches a step of one
coordinate with a step of the other coordinate to the same image.
The projections agree after postcomposition but disagree at the given pair.
-/

public section

namespace Cslib.Modal.BoundedMorphism

universe u v w a

variable {W : Type u} {V : Type v} {Atom : Type a}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom}

private def EqualImageWorld (f : BoundedMorphism M N) :=
  {p : W × W // f p.1 = f p.2}

private def equalImageModel (f : BoundedMorphism M N) :
    KripkeModel (EqualImageWorld f) Atom where
  nonempty_world := by
    obtain ⟨x⟩ := M.nonempty_world
    exact ⟨⟨(x, x), rfl⟩⟩
  rel p q := M.rel p.val.1 q.val.1 ∧ M.rel p.val.2 q.val.2
  valuation p atom := M.valuation p.val.1 atom

private def firstProjection (f : BoundedMorphism M N) :
    BoundedMorphism (equalImageModel f) M where
  toFun p := p.val.1
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := fun edge ↦ edge.1
  back := by
    intro p x edge
    have step : N.rel (f p.val.2) (f x) := p.property ▸ f.forth edge
    obtain ⟨y, hy, eq⟩ := f.back step
    exact ⟨⟨(x, y), eq.symm⟩, ⟨edge, hy⟩, rfl⟩

private def secondProjection (f : BoundedMorphism M N) :
    BoundedMorphism (equalImageModel f) M where
  toFun p := p.val.2
  atom_iff := by
    intro p atom
    change M.valuation p.val.1 atom ↔ M.valuation p.val.2 atom
    calc
      M.valuation p.val.1 atom ↔ N.valuation (f p.val.1) atom := f.atom_iff _ _
      _ ↔ N.valuation (f p.val.2) atom := p.property ▸ Iff.rfl
      _ ↔ M.valuation p.val.2 atom := (f.atom_iff _ _).symm
  forth := fun edge ↦ edge.2
  back := by
    intro p y edge
    have step : N.rel (f p.val.1) (f y) := p.property.symm ▸ f.forth edge
    obtain ⟨x, hx, eq⟩ := f.back step
    exact ⟨⟨(x, y), eq⟩, ⟨hx, edge⟩, rfl⟩

/-- A pair of distinct worlds with equal images yields bounded precompositions
that agree after applying `f` but take the specified values at one world. -/
theorem exists_separatingPrecompositions (f : BoundedMorphism M N) {x y : W}
    (same : f x = f y) (different : x ≠ y) :
    ∃ (Z : Type u) (S : KripkeModel Z Atom) (g h : BoundedMorphism S M) (z : Z),
      f.comp g = f.comp h ∧ g z = x ∧ h z = y ∧ g z ≠ h z := by
  refine ⟨EqualImageWorld f, equalImageModel f, firstProjection f, secondProjection f,
    ⟨(x, y), same⟩, ?_, rfl, rfl, different⟩
  apply BoundedMorphism.ext
  exact fun p ↦ p.property

/-- Injectivity gives left cancellation for precompositions in any world universe. -/
theorem cancel_left_of_injective (f : BoundedMorphism M N) (inj : Function.Injective f)
    {Z : Type w} {S : KripkeModel Z Atom} (g h : BoundedMorphism S M)
    (same : f.comp g = f.comp h) : g = h := by
  apply BoundedMorphism.ext
  intro z
  apply inj
  exact congrArg (fun k : BoundedMorphism S N ↦ k z) same

/-- Left cancellation characterizes injectivity. It suffices to test bounded
precompositions from models in the original source world's universe. -/
theorem leftCancellable_iff_injective (f : BoundedMorphism M N) :
    (∀ {Z : Type u} {S : KripkeModel Z Atom} (g h : BoundedMorphism S M),
      f.comp g = f.comp h → g = h) ↔ Function.Injective f := by
  constructor
  · intro cancel x y same
    apply Classical.byContradiction
    intro different
    obtain ⟨Z, S, g, h, z, eq, _, _, separated⟩ :=
      exists_separatingPrecompositions f same different
    exact separated (congrArg (fun k : BoundedMorphism S M ↦ k z) (cancel g h eq))
  · intro inj _ _ g h same
    exact cancel_left_of_injective f inj g h same

end Cslib.Modal.BoundedMorphism
