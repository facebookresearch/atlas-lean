/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.List.Chain

/-!
# Lifting finite Kripke paths along bounded morphisms

Represent a finite path by a list whose consecutive entries are related. A bounded morphism
maps such a path to a path. Conversely, a target path can be lifted from any specified source
world over its first entry. The lift matches every target vertex in order, not only the endpoint.
It has the same length but need not be unique.
-/

@[expose] public section

namespace Cslib.Modal.BoundedMorphism

universe u v w

variable {Atom : Type u} {W : Type v} {V : Type w}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom}

/-- Mapping the vertices of a source path preserves its consecutive edges. -/
theorem isChain_map (f : BoundedMorphism M N) {xs : List W} (h : List.IsChain M.rel xs) :
    List.IsChain N.rel (xs.map f) :=
  (List.isChain_map f).mpr (List.IsChain.imp (fun ⦃_ _⦄ hEdge => f.forth hEdge) h)

/-- A path starting at `f x` lifts from the given `x`, with all remaining vertices matched in
order. The back condition supplies the next lift at each step; surjectivity is not needed. -/
theorem exists_lift_chain (f : BoundedMorphism M N) (x : W) (ys : List V)
    (h : List.IsChain N.rel (f x :: ys)) :
    ∃ xs : List W, List.IsChain M.rel (x :: xs) ∧ xs.map f = ys := by
  induction ys generalizing x with
  | nil => exact ⟨[], List.isChain_singleton x, rfl⟩
  | cons y ys ih =>
    obtain ⟨hy, htail⟩ := List.isChain_cons_cons.mp h
    obtain ⟨x', hx', himage⟩ := f.back hy
    have htail' : List.IsChain N.rel (f x' :: ys) := himage.symm ▸ htail
    obtain ⟨xs, hxs, hmap⟩ := ih x' htail'
    exact ⟨x' :: xs, List.isChain_cons_cons.mpr ⟨hx', hxs⟩, by rw [List.map_cons, himage, hmap]⟩

/-- The target list is a path exactly when it is the image of a path from the specified start. -/
theorem isChain_cons_iff_exists_lift (f : BoundedMorphism M N) (x : W) (ys : List V) :
    List.IsChain N.rel (f x :: ys) ↔
      ∃ xs : List W, List.IsChain M.rel (x :: xs) ∧ xs.map f = ys := by
  refine ⟨f.exists_lift_chain x ys, ?_⟩
  rintro ⟨xs, h, rfl⟩
  exact f.isChain_map h

/-- If the target path ends at `y`, a lift from `x` ends at a vertex over `y`.
The statement includes the path whose only vertex is the starting world. -/
theorem exists_lift_chain_ending (f : BoundedMorphism M N) (x : W) (ys : List V) {y : V}
    (h : List.IsChain N.rel (f x :: ys)) (hend : (f x :: ys).getLast? = some y) :
    ∃ (xs : List W) (z : W), List.IsChain M.rel (x :: xs) ∧ xs.map f = ys ∧
      (x :: xs).getLast? = some z ∧ f z = y := by
  obtain ⟨xs, hxs, hmap⟩ := f.exists_lift_chain x ys h
  have hfull : (x :: xs).map f = f x :: ys := congrArg (List.cons (f x)) hmap
  rw [← hfull, List.getLast?_map] at hend
  cases hlast : (x :: xs).getLast? with
  | none => simp only [hlast, Option.map_none, reduceCtorEq] at hend
  | some z =>
    have hz : f z = y := by simpa only [hlast, Option.map_some, Option.some.injEq] using hend
    exact ⟨xs, z, hxs, hmap, hlast, hz⟩

end Cslib.Modal.BoundedMorphism
