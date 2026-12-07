/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.StrictThreeCategory.Basic

/-!
# Generic strict Eckmann--Hilton for identity-boundary 2-loops

For an arbitrary strict 3-category `C`, an object `a`, and identity-boundary
2-loops `s t : C.Two (C.idOne a) (C.idOne a)`, vertical composition equals the
horizontal composition transported back along `C.oneIdLeft (C.idOne a)` on both
boundaries, and vertical composition commutes.

Proofs use only `interchangeTwo`, `twoOneIdLeft`, `twoOneIdRight`,
`twoZeroIdLeft`, `twoZeroIdRight`, and proof irrelevance for the equality
witnesses used by `castTwo` (the `oneIdRight` witness coincides with the
`oneIdLeft` witness by proof irrelevance, definitionally in Lean). No inverses
are assumed and no groupoid or adjoining data is used.

No tricategory obstruction or further coherence consequence is claimed here.
-/

@[expose] public section

namespace CategoryTheory

namespace StrictThreeCategory

universe u v w x

variable (C : CategoryTheory.StrictThreeCategory.{u, v, w, x}) {a : C.Obj}

/-- Eckmann--Hilton comparison for identity-boundary 2-loops in an arbitrary
strict 3-category: vertical composition equals the horizontal composition cast
back along `oneIdLeft`. The transport stays explicit in the statement. -/
public theorem eckmannHilton_compare (s t : C.Two (C.idOne a) (C.idOne a)) :
    C.compTwoOne s t =
      C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero s t) := by
  have e1 : C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
      (C.compTwoZero s (C.idTwo (C.idOne a))) = s :=
    C.twoZeroIdRight s
  have e2 : C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
      (C.compTwoZero (C.idTwo (C.idOne a)) t) = t :=
    C.twoZeroIdLeft t
  have dist : ∀ {p p' q q' r r' : C.One a a} (hp : p = p') (hq : q = q')
      (hr : r = r') (X : C.Two p q) (Y : C.Two q r),
      C.castTwo hp hr (C.compTwoOne X Y) =
        C.compTwoOne (C.castTwo hp hq X) (C.castTwo hq hr Y) := by
    intro p p' q q' r r' hp hq hr X Y
    subst hp
    subst hq
    subst hr
    rfl
  have whisk : C.compTwoOne
      (C.compTwoZero s (C.idTwo (C.idOne a)))
      (C.compTwoZero (C.idTwo (C.idOne a)) t) =
    C.compTwoZero s t := by
    rw [C.interchangeTwo s (C.idTwo (C.idOne a)) (C.idTwo (C.idOne a)) t,
      C.twoOneIdRight s, C.twoOneIdLeft t]
  have expand : C.compTwoOne
      (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero s (C.idTwo (C.idOne a))))
      (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero (C.idTwo (C.idOne a)) t)) =
    C.compTwoOne s t := by
    rw [e1, e2]
  calc C.compTwoOne s t
      = C.compTwoOne
          (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
            (C.compTwoZero s (C.idTwo (C.idOne a))))
          (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
            (C.compTwoZero (C.idTwo (C.idOne a)) t)) := expand.symm
    _ = C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
          (C.compTwoOne
            (C.compTwoZero s (C.idTwo (C.idOne a)))
            (C.compTwoZero (C.idTwo (C.idOne a)) t)) :=
        (dist (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
          (C.oneIdLeft (C.idOne a)) _ _).symm
    _ = C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
          (C.compTwoZero s t) := by
        rw [whisk]

/-- Eckmann--Hilton commutativity for identity-boundary 2-loops in an arbitrary
strict 3-category: vertical composition commutes. -/
public theorem eckmannHilton_comm (s t : C.Two (C.idOne a) (C.idOne a)) :
    C.compTwoOne s t = C.compTwoOne t s := by
  have e1b : C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
      (C.compTwoZero (C.idTwo (C.idOne a)) s) = s :=
    C.twoZeroIdLeft s
  have e2b : C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
      (C.compTwoZero t (C.idTwo (C.idOne a))) = t :=
    C.twoZeroIdRight t
  have dist : ∀ {p p' q q' r r' : C.One a a} (hp : p = p') (hq : q = q')
      (hr : r = r') (X : C.Two p q) (Y : C.Two q r),
      C.castTwo hp hr (C.compTwoOne X Y) =
        C.compTwoOne (C.castTwo hp hq X) (C.castTwo hq hr Y) := by
    intro p p' q q' r r' hp hq hr X Y
    subst hp
    subst hq
    subst hr
    rfl
  have expandB : C.compTwoOne
      (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero (C.idTwo (C.idOne a)) s))
      (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero t (C.idTwo (C.idOne a)))) =
    C.compTwoOne s t := by
    rw [e1b, e2b]
  have whisk_swap : C.compTwoOne
      (C.compTwoZero (C.idTwo (C.idOne a)) s)
      (C.compTwoZero t (C.idTwo (C.idOne a))) =
    C.compTwoZero t s := by
    rw [C.interchangeTwo (C.idTwo (C.idOne a)) s t (C.idTwo (C.idOne a)),
      C.twoOneIdLeft t, C.twoOneIdRight s]
  have wayB : C.compTwoOne s t =
      C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero t s) := by
    calc C.compTwoOne s t
        = C.compTwoOne
            (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
              (C.compTwoZero (C.idTwo (C.idOne a)) s))
            (C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
              (C.compTwoZero t (C.idTwo (C.idOne a)))) := expandB.symm
      _ = C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
            (C.compTwoOne
              (C.compTwoZero (C.idTwo (C.idOne a)) s)
              (C.compTwoZero t (C.idTwo (C.idOne a)))) :=
          (dist (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
            (C.oneIdLeft (C.idOne a)) _ _).symm
      _ = C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
            (C.compTwoZero t s) := by
          rw [whisk_swap]
  have swapCompare : C.compTwoOne t s =
      C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
        (C.compTwoZero t s) :=
    eckmannHilton_compare C t s
  calc C.compTwoOne s t
      = C.castTwo (C.oneIdLeft (C.idOne a)) (C.oneIdLeft (C.idOne a))
          (C.compTwoZero t s) := wayB
    _ = C.compTwoOne t s := swapCompare.symm

end StrictThreeCategory

end CategoryTheory
