/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteTimeCorrelationOfSquareTestsModuloFiveAndSeven

import Mathlib

open MetaMathlibExt

example :=
  finite_time_correlation_of_square_tests_modulo_five_and_seven.1 5 (Or.inl rfl)
