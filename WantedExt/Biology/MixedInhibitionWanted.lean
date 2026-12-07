/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.MixedInhibition

/-!
# Mixed-inhibition mechanism

The mixed (two-site) inhibition mechanism adds to competitive inhibition the dead-end step
`ES + I ⇌ ESI`: the inhibitor binds both the free enzyme and the enzyme–substrate complex,
and neither inhibitor complex makes product. The network `mixedNetwork`, defined in
`Domains.Biology.MixedInhibition`, is the restricted
mechanism with no step `EI + S ⇌ ESI` and no product-forming step from `ESI`. With
`k₄ = kb₄ = 0` and `z ≡ 0` it is the competitive mechanism, and with `k₃ = kb₃ = 0` and
`y ≡ 0` the uncompetitive mechanism; these special cases are not formalized here.
-/

@[expose] public section

namespace WantedExt.Biology.MixedInhibitionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant substrateRate)

/-- A solution of the mixed-inhibition mass-action system on `[0, ∞)`:
`s' = -k₁ e s + kb c`, `i' = -k₃ e i + kb₃ y - k₄ c i + kb₄ z`, `p' = k₂ c`,
`c' = k₁ e s - (kb + k₂) c - k₄ c i + kb₄ z`, `y' = k₃ e i - kb₃ y`,
`z' = k₄ c i - kb₄ z`, `e' = -c' - y' - z'`. Concentrations in species order. -/
structure IsSolution (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ) (s i e c y z p : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) (e t)) t
  hasDerivAt_inhibitor : ∀ t, 0 ≤ t →
    HasDerivAt i (inhibitorRate k₃ kb₃ k₄ kb₄ (i t) (e t) (c t) (y t) (z t)) t
  hasDerivAt_enzyme : ∀ t, 0 ≤ t →
    HasDerivAt e
      (enzymeRate k₁ kb k₂ k₃ kb₃ k₄ kb₄ (s t) (i t) (e t) (c t) (y t) (z t)) t
  hasDerivAt_complex : ∀ t, 0 ≤ t →
    HasDerivAt c (esComplexRate k₁ kb k₂ k₄ kb₄ (s t) (i t) (e t) (c t) (z t)) t
  hasDerivAt_eiComplex : ∀ t, 0 ≤ t →
    HasDerivAt y (eiComplexRate k₃ kb₃ (i t) (e t) (y t)) t
  hasDerivAt_esiComplex : ∀ t, 0 ≤ t →
    HasDerivAt z (esiComplexRate k₄ kb₄ (i t) (c t) (z t)) t
  hasDerivAt_product : ∀ t, 0 ≤ t → HasDerivAt p (k₂ * c t) t

end WantedExt.Biology.MixedInhibitionWanted
