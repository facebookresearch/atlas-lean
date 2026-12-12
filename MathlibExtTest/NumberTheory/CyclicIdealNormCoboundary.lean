/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicIdealNormCoboundary

#print axioms MathlibExt.NumberTheory.cyclic_fractional_ideal_norm_one_iff_galois_coboundary

open NumberField
open scoped Pointwise FractionalIdealUnits nonZeroDivisors

example (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) (hg : ∀ τ, τ ∈ Subgroup.zpowers σ)
    (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (a b : Ideal (𝓞 L)) (hb : b ≠ 0)
    (hI : (I : FractionalIdeal (𝓞 L)⁰ L) * b = a)
    (h : Ideal.relNorm (𝓞 K) a = Ideal.relNorm (𝓞 K) b) :
    ∃ J : (FractionalIdeal (𝓞 L)⁰ L)ˣ, I = (σ • J) / J :=
  (MathlibExt.NumberTheory.cyclic_fractional_ideal_norm_one_iff_galois_coboundary
    K L σ hg I).mp ⟨a,b,hb,hI,h⟩
