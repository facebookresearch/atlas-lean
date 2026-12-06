/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.Sigma
public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section

namespace Cslib.Crypto.Identification

/-- **The generic linear Sigma protocol.** For prime `q`, vector spaces `V` and `W` over
`ZMod q`, a statement-dependent linear map `ψ y` and target `target y`, the witness relation is
`ψ y x = target y`. The prover commits with `ψ y r`, answers challenge `c` with `r + c • x`,
and the verifier accepts exactly when `ψ y z = t + c • target y`. The transcript uses uniform
coins and an independent uniform challenge, following `SigmaProtocol.transcript`. Finiteness
of `V` makes uniform sampling possible; decidable equality on `W` supplies the Boolean verifier.

In additive notation, Schnorr, Okamoto, and Chaum–Pedersen are the specializations
`x ↦ x • g`, `(x₁, x₂) ↦ x₁ • g + x₂ • h`, and `x ↦ (x • g, x • h)`, respectively.
`Schnorr.sigma` uses multiplicative notation with the challenge term moved to the left.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, §19.5.3, equations (19.13)–(19.14), Figure 19.8; C.-P. Schnorr, *Efficient Signature
Generation by Smart Cards*, Journal of Cryptology, 1991. -/
def_wanted linearSigma {q : ℕ} [Fact q.Prime] {Y V W : Type*}
    [AddCommGroup V] [Module (ZMod q) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod q) W] [DecidableEq W]
    (ψ : Y → V →ₗ[ZMod q] W) (target : Y → W) :
    {P : SigmaProtocol Y V V W (ZMod q) V //
      (∀ (y : Y) (x : V), P.Rel y x ↔ ψ y x = target y) ∧
      (∀ (y : Y) (x r : V), P.commit y x r = ψ y r) ∧
      (∀ (y : Y) (x r : V) (c : ZMod q), P.respond y x r c = r + c • x) ∧
      (∀ (y : Y) (t : W) (c : ZMod q) (z : V),
        P.verify y t c z = true ↔ ψ y z = t + c • target y) ∧
      (∀ (y : Y) (x : V), P.transcript y x =
        (Cslib.Probability.PMF.uniformOfFintype (V × ZMod q)).map
          (fun rc => (ψ y rc.1, rc.2, rc.1 + rc.2 • x)))}

end Cslib.Crypto.Identification

end
