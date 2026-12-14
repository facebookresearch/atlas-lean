/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceAndDeterminantFibersModuloTwentySeven

import Mathlib

open MetaMathlibExt

example : Fintype.card {A : Matrix (Fin 2) (Fin 2) (ZMod 27) // A.trace = 2 ∧ A.det = 1} = 891 :=
  trace_and_determinant_fibers_modulo_twenty_seven.1 2 1 (by decide)
