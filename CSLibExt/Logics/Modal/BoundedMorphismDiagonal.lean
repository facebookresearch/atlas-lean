/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Diagonal lifting for bounded morphisms

A bounded morphism constant on the fibers of a surjective bounded morphism
factors uniquely across that surjection. The edge lifting clauses matter:
representatives alone define a function, but the source morphisms' forth
and back properties make that function bounded. Consequently a commuting
square with a surjective left edge and an injective right edge admits a
unique bounded diagonal filler.
-/

public section

namespace Cslib.Modal.BoundedMorphism

universe u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄} {Atom : Type u₅}
variable {M : KripkeModel A Atom} {N : KripkeModel B Atom}
variable {P : KripkeModel C Atom} {Q : KripkeModel D Atom}

/-- A bounded morphism constant on the fibers of a surjective bounded
morphism descends uniquely across it. -/
theorem existsUnique_descendOfSurjective (e : BoundedMorphism M N) (surj : Function.Surjective e)
    (u : BoundedMorphism M P) (fiber : ∀ a a', e a = e a' → u a = u a') :
    ∃ d : BoundedMorphism N P, d.comp e = u ∧
      ∀ other : BoundedMorphism N P, other.comp e = u → other = d := by
  let rep (b : B) : A := Classical.choose (surj b)
  have rep_image (b : B) : e (rep b) = b := Classical.choose_spec (surj b)
  let desc (b : B) := u (rep b)
  have descend_apply (a : A) : desc (e a) = u a := fiber (rep (e a)) a (rep_image (e a))
  let d : BoundedMorphism N P := {
    toFun := desc
    atom_iff := by
      intro b atom
      have h := (e.atom_iff (rep b) atom).symm.trans (u.atom_iff (rep b) atom)
      rw [rep_image b] at h
      exact h
    forth := by
      intro b b' edge
      have liftEdge : N.rel (e (rep b)) b' := by simpa only [rep_image b] using edge
      obtain ⟨a', next, image⟩ := e.back liftEdge
      have result : P.rel (desc b) (u a') := u.forth next
      have hImage : desc b' = u a' := by rw [← image, descend_apply]
      rw [hImage]
      exact result
    back := by
      intro b c edge
      obtain ⟨a', next, image⟩ := u.back (show P.rel (u (rep b)) c from edge)
      refine ⟨e a', ?_, (descend_apply a').trans image⟩
      simpa only [rep_image b] using e.forth next }
  refine ⟨d, BoundedMorphism.ext _ _ descend_apply, ?_⟩
  intro other commutes
  apply BoundedMorphism.ext
  intro b
  obtain ⟨a, rfl⟩ := surj b
  exact (congrArg (fun m : BoundedMorphism M P ↦ m a) commutes).trans (descend_apply a).symm

/-- Every commuting square with surjective left edge and injective right
edge has a unique bounded diagonal. The left triangle already determines it. -/
theorem existsUnique_boundedDiagonal (e : BoundedMorphism M N) (m : BoundedMorphism P Q)
    (u : BoundedMorphism M P) (v : BoundedMorphism N Q)
    (surj : Function.Surjective e) (inj : Function.Injective m) (square : m.comp u = v.comp e) :
    ∃ d : BoundedMorphism N P, d.comp e = u ∧ m.comp d = v ∧
      ∀ other : BoundedMorphism N P, other.comp e = u → m.comp other = v → other = d := by
  have commute (a : A) : m (u a) = v (e a) :=
    congrArg (fun k : BoundedMorphism M Q ↦ k a) square
  have fiber (a a' : A) (same : e a = e a') : u a = u a' := by
    apply inj
    rw [commute a, commute a', same]
  obtain ⟨d, left, unique⟩ := existsUnique_descendOfSurjective e surj u fiber
  refine ⟨d, left, ?_, fun other l _ ↦ unique other l⟩
  apply BoundedMorphism.ext
  intro b
  obtain ⟨a, rfl⟩ := surj b
  have dApply : d (e a) = u a := congrArg (fun k : BoundedMorphism M P ↦ k a) left
  exact (congrArg (m : C → D) dApply).trans (commute a)

end Cslib.Modal.BoundedMorphism
