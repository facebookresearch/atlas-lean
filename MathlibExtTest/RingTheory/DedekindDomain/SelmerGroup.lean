/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DedekindDomain.SelmerGroup

@[expose] public section

namespace MathlibExtTest.RingTheory.DedekindDomain.SelmerGroup

open scoped NumberField

/-- Number-field Selmer finiteness is available from the standalone
`MathlibExt.RingTheory.DedekindDomain.SelmerGroup` module, without
importing the elliptic-curve Mordell–Weil development. -/
example {F : Type*} [Field F] [NumberField F]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (n : ℕ) (hn : 0 < n) :
    Finite (@IsDedekindDomain.selmerGroup (𝓞 F) _ _ F _ _ _ S n) :=
  MathlibExt.RingTheory.DedekindDomain.SelmerGroup.finite_selmerGroup S hS n hn

end MathlibExtTest.RingTheory.DedekindDomain.SelmerGroup
