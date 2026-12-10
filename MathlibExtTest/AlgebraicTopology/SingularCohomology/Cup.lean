/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Cup

/-! # Tests of the cup product on singular cohomology classes -/

open CategoryTheory Opposite AlgebraicTopology

universe u

variable {X : TopCat.{u}} {R : Type u}

-- No unit is needed to annihilate a zero class on the right, even in degree zero.
example [NonUnitalRing R] (p q : ℕ)
    (x : (singularCohomologyFunctor (AddCommGrpCat.of R) p).obj (op X)) :
    singularCohomologyCup x (0 : (singularCohomologyFunctor (AddCommGrpCat.of R) q).obj (op X)) =
      0 := by
  have h := singularCohomologyCup_add_right x
    (0 : (singularCohomologyFunctor (AddCommGrpCat.of R) q).obj (op X)) 0
  simpa only [add_zero, add_eq_left] using h.symm

-- Multiplying two degree-one classes and a degree-two class with either bracketing lands in H⁴.
example [NonUnitalRing R]
    (x y : (singularCohomologyFunctor (AddCommGrpCat.of R) 1).obj (op X))
    (z : (singularCohomologyFunctor (AddCommGrpCat.of R) 2).obj (op X)) :
    singularCohomologyCup (singularCohomologyCup x y) z =
      singularCohomologyCup x (singularCohomologyCup y z) :=
  eq_of_heq (Sigma.ext_iff.mp (singularCohomologyCup_assoc x y z)).2

-- The same class acts as unit on both sides. No connectedness or nonemptiness is required.
example [Ring R] (x : (singularCohomologyFunctor (AddCommGrpCat.of R) 2).obj (op X)) :
    singularCohomologyCup (singularCohomologyOne X R) x =
      singularCohomologyCup x (singularCohomologyOne X R) := by
  rw [singularCohomologyCup_one]
  exact eq_of_heq (Sigma.ext_iff.mp (singularCohomologyOne_cup x)).2
