/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.Sigma
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# The generic linear Sigma protocol

For a prime `q`, a finite `ZMod q`-vector space `V`, and a `ZMod q`-vector space `W` with
decidable equality, `linearSigma` takes a linear map `ψ y : V →ₗ[ZMod q] W` and a target
`target y : W` for each public statement `y`. The witness relation is `ψ y x = target y`, and
the three moves use `ψ y r`, `c`, and `r + c • x` for coins `r : V` and challenge `c : ZMod q`.
The verifier checks `ψ y z = t + c • target y`. The honest sampling convention is the one of
`SigmaProtocol.transcript`: uniform coins and an independent uniform challenge.

With prime-order groups written additively as `ZMod q`-vector spaces, the Schnorr map is
`x ↦ x • g`, the Okamoto map is `(x₁, x₂) ↦ x₁ • g + x₂ • h`, and the Chaum–Pedersen map is
`x ↦ (x • g, x • h)`. In the multiplicative notation of `Schnorr.sigma`, the Schnorr verifier
moves the challenge term to the left as an inverse. These are choices of the linear map, not
additional protocol definitions.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, §19.5.3, equations (19.13)–(19.14) and Figure 19.8, pp. 778–779. The book works
  with group equations and permits a subset of `ZMod q` as the challenge space; here the maps
  are given directly as linear maps, and the challenge space is all of `ZMod q`.
-/

@[expose] public section

namespace Cslib.Crypto.Identification

variable {q : ℕ} {Y V W : Type*}
  [AddCommGroup V] [Module (ZMod q) V] [AddCommGroup W] [Module (ZMod q) W] [DecidableEq W]

/-- **The generic linear Sigma protocol.** Let `q` be prime, `V` a finite `ZMod q`-vector space,
`W` a `ZMod q`-vector space with decidable equality, and `Y` a type of statements. Given a linear
map `ψ y` and a target `target y` for each `y : Y`, a witness `x : V` satisfies
`ψ y x = target y`. For coins `r : V` and challenge `c : ZMod q`, the commitment is `t = ψ y r`
and the response is `z = r + c • x`. The verifier accepts exactly when
`ψ y z = t + c • target y`. When sampled by `SigmaProtocol.transcript`, the coins and challenge
are independently uniform on `V` and the whole of `ZMod q`. This is the vector-space version of
Boneh and Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, §19.5.3, Figure 19.8. -/
def linearSigma [Fact q.Prime] [Fintype V] (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W) :
    SigmaProtocol Y V V W (ZMod q) V where
  Rel y x := ψ y x = target y
  commit y _ r := ψ y r
  respond _ x r c := r + c • x
  verify y t c z := decide (ψ y z = t + c • target y)

variable [Fact q.Prime] [Fintype V] (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W)

/-- **Witness criterion for the linear Sigma protocol.** For `q` prime, finite witness space `V`,
and target space `W` with decidable equality, both over `ZMod q`, a vector `x` is a witness for
`y` in `linearSigma ψ target` exactly when `ψ y x = target y`. -/
theorem linearSigma_rel_iff (y : Y) (x : V) :
    (linearSigma ψ target).Rel y x ↔ ψ y x = target y :=
  Iff.rfl

/-- **Commitment in the linear Sigma protocol.** For `q` prime, finite witness space `V`, and
target space `W` with decidable equality, both over `ZMod q`, the commitment for statement `y`,
witness `x` and coins `r` in `linearSigma ψ target` is `ψ y r`. -/
theorem linearSigma_commit (y : Y) (x r : V) :
    (linearSigma ψ target).commit y x r = ψ y r :=
  rfl

/-- **Response in the linear Sigma protocol.** For `q` prime, finite witness space `V`, and
target space `W` with decidable equality, both over `ZMod q`, the response in
`linearSigma ψ target` for witness `x`, coins `r` and challenge `c` is `r + c • x` for any
statement `y`. -/
theorem linearSigma_respond (y : Y) (x r : V) (c : ZMod q) :
    (linearSigma ψ target).respond y x r c = r + c • x :=
  rfl

/-- **Verifier in the linear Sigma protocol.** For `q` prime, finite witness space `V`, and
 target space `W` with decidable equality, both over `ZMod q`, the verifier of
`linearSigma ψ target` accepts `(t, c, z)` for statement `y` exactly when
`ψ y z = t + c • target y`. -/
theorem linearSigma_verify_eq_true_iff (y : Y) (t : W) (c : ZMod q) (z : V) :
    (linearSigma ψ target).verify y t c z = true ↔ ψ y z = t + c • target y :=
  decide_eq_true_iff

end Cslib.Crypto.Identification
