/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Right cancellation for bounded Kripke morphisms

A surjective bounded morphism can be cancelled on the right. Conversely,
to separate two maps after a nonsurjective bounded morphism, take two copies
of the middle model that share precisely the image of the morphism. The
back condition ensures that the shared worlds cannot lead out of the image.
Thus each copy embeds by a bounded morphism, and the copies disagree at any
prescribed missing world while agreeing after composition with the given map.
-/

public section

namespace Cslib.Modal.BoundedMorphism

universe u v w a

variable {W : Type u} {V : Type v} {Atom : Type a}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom}

private def SplitWorld (P : V → Prop) := {p : V × Bool // P p.1 → p.2 = false}

private noncomputable def copyWorld (P : V → Prop) (b : Bool) (x : V) : SplitWorld P := by
  classical
  exact ⟨(x, if P x then false else b), fun h ↦ by simp [h]⟩

private noncomputable def splitModel (N : KripkeModel V Atom) (P : V → Prop) :
    KripkeModel (SplitWorld P) Atom where
  nonempty_world := by
    obtain ⟨x⟩ := N.nonempty_world
    exact ⟨copyWorld P false x⟩
  rel x y := N.rel x.val.1 y.val.1 ∧ (¬ P y.val.1 → y.val.2 = x.val.2)
  valuation x p := N.valuation x.val.1 p

private noncomputable def copyMorphism (N : KripkeModel V Atom) (P : V → Prop)
    (closed : ∀ x y, P x → N.rel x y → P y) (b : Bool) :
    BoundedMorphism N (splitModel N P) where
  toFun := copyWorld P b
  atom_iff := fun _ _ ↦ Iff.rfl
  forth := by
    classical
    intro x y edge
    refine ⟨edge, ?_⟩
    intro hy
    change ¬ P y at hy
    have hx : ¬ P x := fun known ↦ hy (closed x y known edge)
    change (if P y then false else b) = (if P x then false else b)
    simp [hy, hx]
  back := by
    classical
    intro x y edge
    refine ⟨y.val.1, edge.1, Subtype.ext (Prod.ext rfl ?_)⟩
    change (if P y.val.1 then false else b) = y.val.2
    by_cases hy : P y.val.1
    · simpa [hy] using (y.property hy).symm
    · have hx : ¬ P x := fun known ↦ hy (closed x y.val.1 known edge.1)
      have tag := edge.2 hy
      change y.val.2 = (if P x then false else b) at tag
      simpa [hy, hx] using tag.symm

/-- Two bounded postcompositions can separate any world not hit by the given morphism. -/
theorem exists_separatingPostcompositions (f : BoundedMorphism M N) (v : V)
    (missing : ¬ ∃ x, f x = v) :
    ∃ (Z : Type v) (T : KripkeModel Z Atom) (g h : BoundedMorphism N T),
      g.comp f = h.comp f ∧ g v ≠ h v := by
  classical
  let P (y : V) := ∃ x, f x = y
  have closed (x y : V) (hx : P x) (edge : N.rel x y) : P y := by
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨next, _, eq⟩ := f.back edge
    exact ⟨next, eq⟩
  refine ⟨SplitWorld P, splitModel N P, copyMorphism N P closed false,
    copyMorphism N P closed true, ?_, ?_⟩
  · apply BoundedMorphism.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hx : P (f x) := ⟨x, rfl⟩
      change (if P (f x) then false else false) = (if P (f x) then false else true)
      simp [hx]
  · intro eq
    have tag := congrArg (fun p : SplitWorld P ↦ p.val.2) eq
    change (if P v then false else false) = (if P v then false else true) at tag
    have hv : ¬ P v := missing
    simp [hv] at tag

/-- Surjectivity gives right cancellation for postcompositions in any world universe. -/
theorem cancel_right_of_surjective (f : BoundedMorphism M N) (onto : Function.Surjective f)
    {Z : Type w} {T : KripkeModel Z Atom} (g h : BoundedMorphism N T)
    (same : g.comp f = h.comp f) : g = h := by
  apply BoundedMorphism.ext
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact congrArg (fun k : BoundedMorphism M T ↦ k x) same

/-- Right cancellation characterizes surjectivity. Testing postcompositions
whose target uses the middle world's universe already suffices. -/
theorem rightCancellable_iff_surjective (f : BoundedMorphism M N) :
    (∀ {Z : Type v} {T : KripkeModel Z Atom} (g h : BoundedMorphism N T),
      g.comp f = h.comp f → g = h) ↔ Function.Surjective f := by
  constructor
  · intro cancel y
    apply Classical.byContradiction
    intro missing
    obtain ⟨Z, T, g, h, same, different⟩ := exists_separatingPostcompositions f y missing
    exact different (congrArg (fun k : BoundedMorphism N T ↦ k y) (cancel g h same))
  · intro onto _ _ g h same
    exact cancel_right_of_surjective f onto g h same

end Cslib.Modal.BoundedMorphism
