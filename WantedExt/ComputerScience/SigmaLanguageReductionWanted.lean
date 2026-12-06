/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.SigmaLanguageReduction

public section

namespace Cslib.Crypto.Identification.SigmaProtocol

/-- **Sigma-protocol properties inherited along a language reduction.** Relations use
statement–witness order: `g` maps statements and `f` maps a statement and its witness.
The derived protocol `P.derive R g f` keeps coins, commitments, challenges and responses,
runs the prover at `g x, f x w`, and runs the verifier at `g x`.

Forward witness preservation alone transfers completeness and perfect special HVZK, with
simulator `fun x e => sim (g x) e`. The HVZK clause uses finite nonempty uniform prover coins
and equality of commitment–response distributions for every fixed challenge.

Source special soundness extracts a witness for `g x` from two accepting derived transcripts
with a common commitment and distinct challenges. Reflection of witness existence gives an
`R`-witness existentially; a supplied validity-preserving map `back` gives special soundness
for `R` by composition. These predicates impose no runtime bounds or challenge finiteness.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, §20.2, p. 829, and §19.4, Definitions 19.3–19.5. -/
theorem_wanted derive_properties_wanted {X W X' W' K Cm Ch Z : Type*}
    (P : SigmaProtocol X' W' K Cm Ch Z) (R : X → W → Prop)
    (g : X → X') (f : X → W → W') :
    (∀ (hf : ∀ x w, R x w → P.Rel (g x) (f x w)),
      (∀ (hComplete : P.Complete), (P.derive R g f).Complete) ∧
      (∀ [Fintype K] [Nonempty K] (sim : X' → Ch → PMF (Cm × Z))
        (hSim : P.SpecialHVZK sim),
        (P.derive R g f).SpecialHVZK (fun x e => sim (g x) e))) ∧
    (∀ (ext : X' → Cm → Ch → Z → Ch → Z → W') (hSound : P.SpecialSound ext),
      (∀ (x : X) (a : Cm) (e : Ch) (z : Z) (e' : Ch) (z' : Z)
        (he : e ≠ e') (h₁ : (P.derive R g f).verify x a e z = true)
        (h₂ : (P.derive R g f).verify x a e' z' = true),
        P.Rel (g x) (ext (g x) a e z e' z') ∧
          (∀ (reflect : ∀ y, (∃ w', P.Rel (g y) w') → ∃ w, R y w), ∃ w, R x w)) ∧
      (∀ (back : X → W' → W) (hBack : ∀ x w', P.Rel (g x) w' → R x (back x w')),
        (P.derive R g f).SpecialSound
          (fun x a e z e' z' => back x (ext (g x) a e z e' z'))))

end Cslib.Crypto.Identification.SigmaProtocol
