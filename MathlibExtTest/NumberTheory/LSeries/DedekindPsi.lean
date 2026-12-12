/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.DedekindPsi

example : LSeries (fun n => (ArithmeticFunction.dedekindPsi n : ℂ)) 3 =
    riemannZeta 3 * riemannZeta (3 - 1) / riemannZeta (2 * 3) :=
  (ArithmeticFunction.LSeriesHasSum_dedekindPsi (s := 3) (by norm_num)).LSeries_eq

#print axioms ArithmeticFunction.LSeriesHasSum_dedekindPsi
