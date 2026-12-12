/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.ConvolutionDistributor

open ArithmeticFunction

example (h : ArithmeticFunction ℤ)
    (hd : ∀ f g : ArithmeticFunction ℤ, h.pmul (f*g) = h.pmul f * h.pmul g) : h 4 = h 2 * h 2 :=
  (completelyMultiplicative_iff_distributes h).mpr hd 2 2

#print axioms ArithmeticFunction.completelyMultiplicative_iff_distributes
