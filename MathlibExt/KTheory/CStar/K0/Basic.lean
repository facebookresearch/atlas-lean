/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroupConcrete
public import MathlibExt.KTheory.CStar.Projection.Monoid

/-!
# The Grothendieck group of finite projection classes

The projection group `ProjectionK0 A` is the Grothendieck additive group of
the commutative monoid of finite matrix star projections modulo rectangular
Murray--von Neumann equivalence. Every group element is a difference of two
finite projection classes.

Two positive generators agree exactly after a common stabilization. In terms
of finite projections, this means adding the same projection by block sum to
both representatives. No cancellation property of the projection monoid is
assumed, and the coefficient involutive ring may be nonunital or zero.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarKTheory

noncomputable section

universe u v

/-- **The Grothendieck additive group of stable finite-projection classes.** -/
abbrev ProjectionK0 (A : Type u) [NonUnitalRing A] [StarRing A] :=
  Algebra.GrothendieckAddGroup (ProjectionV A)

namespace ProjectionK0

variable {A : Type u} [NonUnitalRing A] [StarRing A]

/-- **The canonical positive map from stable projection classes to projection `K0`.** -/
abbrev of : ProjectionV A →+ ProjectionK0 A :=
  Algebra.GrothendieckAddGroup.of

/-- **The projection `K0` class of a finite matrix projection.** -/
def mk (p : MatrixProjection A) : ProjectionK0 A :=
  of (ProjectionV.mk p)

/-- **The positive class of the zero stable projection class is zero.** -/
@[simp]
theorem of_zero : of (0 : ProjectionV A) = (0 : ProjectionK0 A) :=
  map_zero of

/-- **The positive-class map sends monoid addition to group addition.** -/
@[simp]
theorem of_add (x y : ProjectionV A) :
    of (x + y) = of x + of y :=
  map_add of x y

/-- **A zero matrix projection of any finite size has zero projection `K0` class.** -/
@[simp]
theorem mk_zero (n : ℕ) :
    mk (MatrixProjection.zero A n) = (0 : ProjectionK0 A) := by
  change of (ProjectionV.mk (MatrixProjection.zero A n)) = 0
  rw [ProjectionV.mk_zero, of_zero]

/-- **Block sum of matrix projections represents addition in projection `K0`.** -/
@[simp]
theorem mk_blockSum (p q : MatrixProjection A) :
    mk (MatrixProjection.blockSum p q) = mk p + mk q := by
  change of (ProjectionV.mk (MatrixProjection.blockSum p q)) =
    of (ProjectionV.mk p) + of (ProjectionV.mk q)
  rw [← ProjectionV.mk_add, of_add]

/-- **Every projection `K0` element is a difference of two positive stable projection classes.** -/
theorem exists_eq_of_sub_of (x : ProjectionK0 A) :
    ∃ a b : ProjectionV A, x = of a - of b :=
  Algebra.GrothendieckAddGroup.exists_eq_of_sub_of x

/-- **Every projection `K0` element is a difference of the classes of two finite matrix
projections.** -/
theorem exists_eq_mk_sub_mk (x : ProjectionK0 A) :
    ∃ p q : MatrixProjection A, x = mk p - mk q := by
  obtain ⟨a, b, hx⟩ := exists_eq_of_sub_of x
  obtain ⟨p, rfl⟩ := ProjectionV.mk_surjective a
  obtain ⟨q, rfl⟩ := ProjectionV.mk_surjective b
  exact ⟨p, q, hx⟩

/-- **Induction on a projection `K0` element through a difference of two positive stable
projection classes.** -/
@[elab_as_elim]
theorem inductionOnClasses {motive : ProjectionK0 A → Prop}
    (x : ProjectionK0 A)
    (h : ∀ a b : ProjectionV A, motive (of a - of b)) : motive x := by
  obtain ⟨a, b, hx⟩ := exists_eq_of_sub_of x
  rw [hx]
  exact h a b

/-- **Induction on a projection `K0` element through a difference of two finite matrix-projection
classes.** -/
@[elab_as_elim]
theorem inductionOn {motive : ProjectionK0 A → Prop}
    (x : ProjectionK0 A)
    (h : ∀ p q : MatrixProjection A, motive (mk p - mk q)) : motive x := by
  obtain ⟨p, q, hx⟩ := exists_eq_mk_sub_mk x
  rw [hx]
  exact h p q

/-- **Additive homomorphisms out of projection `K0` are equal when they agree on all finite
matrix-projection classes.** -/
@[ext]
theorem hom_ext {G : Type v} [AddCommGroup G]
    {f g : ProjectionK0 A →+ G}
    (h : ∀ p : MatrixProjection A, f (mk p) = g (mk p)) : f = g := by
  apply Algebra.GrothendieckAddGroup.hom_ext f g
  apply AddMonoidHom.ext
  intro x
  refine ProjectionV.inductionOn x ?_
  intro p
  change f (mk p) = g (mk p)
  exact h p

/-- **Two positive stable projection classes define the same projection `K0` class exactly when
they become equal after one common stabilization.** -/
theorem of_eq_of_iff (x y : ProjectionV A) :
    of x = of y ↔ ∃ z : ProjectionV A, x + z = y + z :=
  Algebra.GrothendieckAddGroup.of_eq_of_iff x y

/-- **Two matrix projections define the same projection `K0` class exactly when they become
rectangularly Murray--von Neumann equivalent after block summing with one common matrix
projection.** -/
theorem mk_eq_mk_iff (p q : MatrixProjection A) :
    mk p = mk q ↔
      ∃ r : MatrixProjection A,
        MatrixProjection.MurrayVonNeumannEquivalent
          (MatrixProjection.blockSum p r) (MatrixProjection.blockSum q r) := by
  change of (ProjectionV.mk p) = of (ProjectionV.mk q) ↔ _
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (of_eq_of_iff (ProjectionV.mk p) (ProjectionV.mk q)).mp h
    obtain ⟨r, rfl⟩ := ProjectionV.mk_surjective z
    refine ⟨r, (ProjectionV.mk_eq_mk_iff _ _).mp ?_⟩
    simpa only [ProjectionV.mk_add] using hz
  · rintro ⟨r, hr⟩
    apply (of_eq_of_iff (ProjectionV.mk p) (ProjectionV.mk q)).mpr
    refine ⟨ProjectionV.mk r, ?_⟩
    have h := (ProjectionV.mk_eq_mk_iff _ _).mpr hr
    simpa only [ProjectionV.mk_add] using h

end ProjectionK0

end

end CStarKTheory
