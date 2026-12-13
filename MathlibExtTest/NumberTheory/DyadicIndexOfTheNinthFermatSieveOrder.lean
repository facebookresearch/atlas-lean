/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicIndexOfTheNinthFermatSieveOrder

import Mathlib

open Polynomial

example : Irreducible ((X : ℚ[X]) ^ 5 + C 8) :=
  MetaMathlibExt.dyadic_index_of_the_ninth_fermat_sieve_order.2.2.1
