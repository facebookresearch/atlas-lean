/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.TableauChaseContainment

/-!
# Tests for containment of tableau queries under dependencies via the chase

A tableau query is contained in itself under the dependencies, read off from the trivial
containment of its chase in itself; and a query equivalent to itself has a chase with the same
answers as itself on every relation.
-/

open Cslib.Databases Cslib.Databases.TableauChase

namespace CSLibExtTest.Databases.TableauChaseContainmentTests

universe u

variable {A : Type*} {V : Type u} {O : Type*} [Fintype A] [DecidableEq A] [LinearOrder V]
  [Finite O] {F : Finset (FD A)} {J : Finset (JD A)}

example (hJ : ∀ j ∈ J, j.IsOver Finset.univ) (q : TableauQuery A V O) (D : Type u)
    [DecidableEq D] (r : Finset (Tuple A D)) (hr : IsOver Finset.univ r)
    (hF : SatisfiesOn F Finset.univ r) (hJr : ∀ j ∈ J, j.HoldsIn r) :
    q.answers r ⊆ q.answers r :=
  (contained_iff_chase_contained hJ q q).1.2 (fun _ _ => subset_rfl) D r hr hF hJr

example (hJ : ∀ j ∈ J, j.IsOver Finset.univ) (q : TableauQuery A V O) (D : Type u)
    (r : Finset (Tuple A D)) :
    (chase F J hJ q).answers r = (chase F J hJ q).answers r :=
  (contained_iff_chase_contained hJ q q).2.1 (fun _ _ _ _ _ _ => rfl) D r

end CSLibExtTest.Databases.TableauChaseContainmentTests
