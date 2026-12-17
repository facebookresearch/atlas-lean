/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DirichletFourMonoidFactorizations

open MetaMathlibExt

example : ∃ a b c : dirichletFourMonoid, a.val = 9 ∧ b.val = 49 ∧ c.val = 21 ∧
    ¬ [a,b].Perm [c,c] ∧ ∀ l : List dirichletFourMonoid,
      (l.prod = a*b ∧ ∀ x ∈ l, Irreducible x) ↔ l.Perm [a,b] ∨ l.Perm [c,c] :=
  dirichlet_441_exact_factorizations (p := 3) (q := 7) (by decide) (by decide)
    (by decide) (by decide) (by decide)
