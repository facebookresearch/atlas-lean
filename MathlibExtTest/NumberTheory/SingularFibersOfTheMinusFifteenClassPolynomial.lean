/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SingularFibersOfTheMinusFifteenClassPolynomial

import Mathlib

open Polynomial

example : Irreducible (X ^ 2 + 191025 * X - 121287375 : ℚ[X]) :=
  MetaMathlibExt.singular_fibers_of_the_minus_fifteen_class_polynomial.1
