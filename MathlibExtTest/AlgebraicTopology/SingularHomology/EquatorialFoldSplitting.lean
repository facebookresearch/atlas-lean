/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.EquatorialFoldSplitting
import Mathlib.Tactic

open EquatorialAntipodes AlgebraicTopology CategoryTheory Metric
open scoped LinearAlgebra.Projectivization

-- The hemisphere and sphere contributions cannot coincide except in the zero class.
example (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (a : singularHomologyℤ k (TopCat.of (ℙ ℝ (Fin (d + 1) → ℝ))))
    (b : singularHomologyℤ k (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))
    (eq : ((singularHomologyℤFunctor k).map (TopCat.ofHom (hemisphere d))) a =
      ((singularHomologyℤFunctor k).map (TopCat.ofHom (project d))) b) : a = 0 ∧ b = 0 := by
  obtain ⟨e, h⟩ := marked_split d k hd hk
  have p : e (a, 0) = e (0, b) := by simp only [h, map_zero, add_zero, zero_add]; exact eq
  have same := e.injective p
  exact ⟨congrArg Prod.fst same, (congrArg Prod.snd same).symm⟩
