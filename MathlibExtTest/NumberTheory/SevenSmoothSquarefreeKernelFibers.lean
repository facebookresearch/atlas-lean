/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SevenSmoothSquarefreeKernelFibers

import Mathlib

example : (Nat.smoothNumbersUpTo 10000 8).card = 338 :=
  MetaMathlibExt.seven_smooth_squarefree_kernel_fibers.2.2.2.2.1

example :
    (((Nat.smoothNumbersUpTo 10000 8).powersetCard 2).filter
      (fun t ↦ IsSquare (t.prod id))).card = 4284 :=
  MetaMathlibExt.seven_smooth_squarefree_kernel_fibers.2.2.2.2.2
