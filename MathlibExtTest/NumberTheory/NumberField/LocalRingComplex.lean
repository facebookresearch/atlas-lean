/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.LocalRingComplex

open NumberField IsDedekindDomain MetaMathlibExt.NumberFieldLocalRing

-- The ring is a discrete valuation ring.
example {K : Type} [Field K] [NumberField K] (σK : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    IsDiscreteValuationRing (localRing σK v) :=
  (localRing_properties σK v).1
