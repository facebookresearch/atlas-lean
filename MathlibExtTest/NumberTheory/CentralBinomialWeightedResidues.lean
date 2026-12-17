/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomialWeightedResidues

open MetaMathlibExt Finset

example : (∑ k ∈ range 7, (k.centralBinom : ZMod 7) * 2^k) = 0 :=
  (weighted_central_binom_mod_prime (p := 7) (by decide) (by decide) 2).trans (by decide)
