/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.Sigma

/-!
# Deriving a Sigma protocol by mapping statements and witnesses

`SigmaProtocol.derive` keeps the new relation and the original coin and message types.
The prover maps both its statement and its witness; the verifier maps only its statement.
The construction is defined even when the maps do not preserve witnesses.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, §20.2, p. 829 (the construction from a language reduction).
-/

public section

namespace Cslib.Crypto.Identification.SigmaProtocol

variable {X W X' W' K Cm Ch Z : Type*} (P : SigmaProtocol X' W' K Cm Ch Z)
  (R : X → W → Prop) (g : X → X') (f : X → W → W')

/-- **Deriving a Sigma protocol from statement and witness maps.** The new protocol has relation
`R`, uses the original coin, commitment, challenge and response types, runs the prover of `P` on
`(g x, f x w)` and runs its verifier on `g x`. The maps need not satisfy either condition of a
language reduction (Boneh and Shoup, §20.2, p. 829) to define this protocol. -/
def derive : SigmaProtocol X W K Cm Ch Z where
  Rel := R
  commit x w k := P.commit (g x) (f x w) k
  respond x w k e := P.respond (g x) (f x w) k e
  verify x a e z := P.verify (g x) a e z

/-- **Relation of a derived Sigma protocol.** The derived protocol relates `x` to `w` exactly
when `R x w` holds. -/
theorem derive_rel_iff (x : X) (w : W) : (P.derive R g f).Rel x w ↔ R x w := Iff.rfl

/-- **Commitment of a derived Sigma protocol.** On `x`, `w` and `k`, the commitment is that of
`P` on `g x`, `f x w` and the same coins `k`. -/
theorem derive_commit (x : X) (w : W) (k : K) :
    (P.derive R g f).commit x w k = P.commit (g x) (f x w) k := by
  rw [derive]

/-- **Response of a derived Sigma protocol.** On `x`, `w`, `k` and `e`, the response is that of
`P` on `g x`, `f x w` and the same coins `k` and challenge `e`. -/
theorem derive_respond (x : X) (w : W) (k : K) (e : Ch) :
    (P.derive R g f).respond x w k e = P.respond (g x) (f x w) k e := by
  rw [derive]

/-- **Verification in a derived Sigma protocol.** On statement `x` and transcript `(a, e, z)`,
verification is that of `P` on `g x` and the unchanged transcript `(a, e, z)`. -/
theorem derive_verify (x : X) (a : Cm) (e : Ch) (z : Z) :
    (P.derive R g f).verify x a e z = P.verify (g x) a e z := by
  rw [derive]

end Cslib.Crypto.Identification.SigmaProtocol
