/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.SquarefreeInverseCriterion

open ArithmeticFunction

example {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative) (u : Invertible (f 1))
    (h : (dirichletInverse f u).IsCompletelyMultiplicative) : f 12 = 0 :=
  (dirichletInverse_completelyMultiplicative_iff_squarefree_support hf u).mp h 12
    (fun hs => Nat.prime_two.prime.not_isUnit (hs 2 (by decide)))

#print axioms ArithmeticFunction.dirichletInverse_completelyMultiplicative_iff_squarefree_support
