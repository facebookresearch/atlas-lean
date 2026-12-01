/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AdjoinRootPowSubSurjective

open Polynomial

#check @Polynomial.Monic.faithfullyFlat_adjoinRoot
#check @AdjoinRoot.comap_surjective_X_pow_sub_C
#check @AdjoinRoot.root_pow_eq_of_X_pow_sub_C
#check @AdjoinRoot.isUnit_root_X_pow_sub_C

-- Over `ℤ`, adjoining a square root of `-1` is surjective on spectra.
example : Function.Surjective
    (PrimeSpectrum.comap (algebraMap ℤ (AdjoinRoot (X ^ 2 - C (-1) : ℤ[X])))) :=
  AdjoinRoot.comap_surjective_X_pow_sub_C (-1) two_ne_zero
