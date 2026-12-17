/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformIntegerExtractor
import Mathlib.Tactic.NormNum

/-! # Boundary, mixed-length, and full-power tests of uniform-integer extraction -/

open MathlibExt.InformationTheory.UniformIntegerExtractor Finset

example : extract 1 0 = [] := by decide +kernel

-- Of five inputs, one emits nothing, four emit two bits, and none emits one bit.
example : #{x : Fin 5 | extract 5 x = []} = 1 ∧
    #{x : Fin 5 | (extract 5 x).length = 2} = 4 ∧
    #{x : Fin 5 | (extract 5 x).length = 1} = 0 := by
  exact ⟨(fiber_counts 5 0 [] rfl).2, (fiber_counts 5 2 [false,true] rfl).1,
    (fiber_counts 5 1 [true] rfl).1⟩

-- Every two-bit word occurs once, so its conditional probability is 1/4.
example (w : List Bool) (hw : w.length = 2) : #{x : Fin 5 | extract 5 x = w} = 1 :=
  (fiber_counts 5 2 w hw).2

-- A full dyadic block emits three bits for every input and each word occurs once.
example (w : List Bool) (hw : w.length = 3) : #{x : Fin 8 | (extract 8 x).length = 3} = 8 ∧
    #{x : Fin 8 | extract 8 x = w} = 1 := fiber_counts 8 3 w hw

example : (∑ x : Fin 5, (extract 5 x).length) = 8 := by decide +kernel
