/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Basic

/-! # Singular cohomology: differential, pullback, and the bottom degree -/

open CategoryTheory AlgebraicTopology Opposite

universe u

variable (G : AddCommGrpCat.{u}) {X Y : TopCat.{u}}

-- Cochains pull back in the opposite direction and the pullback commutes with coboundary.
example (f : X ⟶ Y) (n : ℕ) :
    let K := singularCochainComplexFunctor G
    (K.obj (op Y)).d n (n + 1) ≫ (K.map f.op).f (n + 1) =
      (K.map f.op).f n ≫ (K.obj (op X)).d n (n + 1) :=
  ((singularCochainComplexFunctor G).map f.op).comm n (n + 1) |>.symm

example (n : ℕ) :
    let K := (singularCochainComplexFunctor G).obj (op X)
    K.d n (n + 1) ≫ K.d (n + 1) (n + 2) = 0 :=
  ((singularCochainComplexFunctor G).obj (op X)).d_comp_d _ _ _

-- No connectedness hypothesis, even at degree zero.
noncomputable example (X : TopCat.{u}) : (singularCohomologyFunctor G 0).obj (op X) ≅
    AddCommGrpCat.of (singularIntegralHomology 0 X ⟶ G) := singularCohomologyZeroIsoHom G X
