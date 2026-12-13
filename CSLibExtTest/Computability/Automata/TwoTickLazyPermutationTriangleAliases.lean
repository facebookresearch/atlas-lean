/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoTickLazyPermutationTriangleAliases
public meta import CSLibExt.Computability.Automata.TwoTickLazyPermutationTriangleAliases

import Mathlib.Tactic
open LazyTick
private def f : Fin 3 → Fin 3 := ![1,2,0]
private def g : Fin 3 → Fin 3 := ![2,0,1]
private noncomputable def p : Fin 3 → ℝ := ![1/2,2/3,5/6]
example (i j : Fin 3) : row f p i j=row g p i j := by
  fin_cases i <;> fin_cases j <;> norm_num [row,f,g,p,Matrix.cons_val_succ]
