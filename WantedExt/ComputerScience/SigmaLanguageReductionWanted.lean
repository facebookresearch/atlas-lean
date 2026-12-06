/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.Sigma

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

/-- **Language reductions transfer completeness and perfect special HVZK.**
Suppose valid statement–witness pairs for `R` map to valid pairs for `P'`, and existence of
a witness for `g x` implies existence of an `R`-witness for `x`. Run the prover of `P'`
on `g x` and `f x w`, and its verifier on `g x`, keeping its coins and message types.
Completeness transfers to this protocol. Perfect special honest-verifier zero knowledge
transfers with simulator `fun x e => sim' (g x) e`.

The special-HVZK clause uses finite nonempty uniform prover coins, as required by
`SpecialHVZK`; the completeness clause needs no such assumption. The relation is written
statement first, following `SigmaProtocol`.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023, Section 20.2 (language reductions). -/
theorem_wanted languageReduction {X W X' W' K Cm Ch Z : Type*}
    (R : X → W → Prop) (P' : SigmaProtocol X' W' K Cm Ch Z)
    (f : X → W → W') (g : X → X')
    (hForward : ∀ x w, R x w → P'.Rel (g x) (f x w))
    (hReflect : ∀ x, (∃ w', P'.Rel (g x) w') → ∃ w, R x w) :
    let P : SigmaProtocol X W K Cm Ch Z :=
      { Rel := R
        commit := fun x w k => P'.commit (g x) (f x w) k
        respond := fun x w k e => P'.respond (g x) (f x w) k e
        verify := fun x a e z => P'.verify (g x) a e z }
    (P'.Complete → P.Complete) ∧
      (∀ [Fintype K] [Nonempty K] (sim' : X' → Ch → PMF (Cm × Z)),
        P'.SpecialHVZK sim' → P.SpecialHVZK (fun x e => sim' (g x) e))

end Cslib.Crypto.Identification.SigmaProtocol

end
