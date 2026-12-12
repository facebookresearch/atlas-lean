/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.DiffieHellman

/-!
# Diffie–Hellman projective hashing

A secret pair of modular exponents determines a hash on pairs of group elements. Its projection
is the hash at the two public bases. On a pair of powers of those bases with the same exponent,
the projection and that exponent suffice to evaluate the hash. The tagged construction uses
two secret pairs, interpolating their exponents using the tag.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6 (2023), §12.5.1
  and §12.5.2, equations (12.13), (12.14), (12.16) and (12.17).
* R. Cramer and V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes
  Secure against Adaptive Chosen Ciphertext Attack*, SIAM J. Comput. 33(1) (2003), §6.1,
  Figure 1 (the projected and direct evaluations in the Cramer–Shoup scheme).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.DiffieHellmanProjectiveHash

section Construction

variable {G : Type*} [Group G] {q : ℕ}

/-- For a group $G$, a natural number $q$ and secret exponents $\sigma,\tau \in \mathbb{Z}/q$,
the hash of $(v,w) \in G^2$ is $v^\sigma w^\tau$. Here and below modular powers use `gpow`:
the exponent is the least nonnegative representative for $q > 0$, or the absolute value of the
integer for $q = 0$. Source: Boneh and Shoup, equation (12.13). -/
def eval (v w : G) (σ τ : ZMod q) : G := gpow v σ * gpow w τ

/-- For public bases $g,u$ in a group and secret exponents $\sigma,\tau \in \mathbb{Z}/q$,
where $q$ is a natural number, the projection is $g^\sigma u^\tau$, using `gpow` for the powers.
Source: Boneh and Shoup, equation (12.14). -/
def projection (g u : G) (σ τ : ZMod q) : G := eval g u σ τ

/-- In a group $G$, given secret exponents $\sigma_1,\tau_1,\sigma_2,\tau_2 \in \mathbb{Z}/q$
for a natural number $q$, the hash of $(v,w) \in G^2$ with tag $\rho \in \mathbb{Z}/q$ is
$v^{\sigma_1+\rho\sigma_2}w^{\tau_1+\rho\tau_2}$, using `gpow` for the powers and modular
arithmetic in the exponents. Source: Boneh and Shoup, equation (12.16). -/
def taggedEval (v w : G) (σ₁ τ₁ σ₂ τ₂ ρ : ZMod q) : G :=
  eval v w (σ₁ + ρ * σ₂) (τ₁ + ρ * τ₂)

/-- For public bases $g,u$ in a group and secret exponents $\sigma_1,\tau_1,\sigma_2,\tau_2
\in \mathbb{Z}/q$, where $q$ is a natural number, the tagged projection is the pair
$(g^{\sigma_1}u^{\tau_1},g^{\sigma_2}u^{\tau_2})$, using `gpow` for the powers.
Source: Boneh and Shoup, equation (12.17). -/
def taggedProjection (g u : G) (σ₁ τ₁ σ₂ τ₂ : ZMod q) : G × G :=
  (projection g u σ₁ τ₁, projection g u σ₂ τ₂)

end Construction

variable {G : Type*} [CommGroup G] {q : ℕ}

/-- In a commutative group with public bases $g,u$, for any natural number $q$ and
$\sigma,\tau,\beta \in \mathbb{Z}/q$, the hash of $(g^\beta,u^\beta)$ under $(\sigma,\tau)$
is $(g^\sigma u^\tau)^\beta$, using `gpow` for every power. This is the projective evaluation
identity of Boneh and Shoup, §12.5.1, which does not require prime order. -/
theorem eval_ddh (g u : G) (σ τ β : ZMod q) :
    eval (gpow g β) (gpow u β) σ τ = gpow (projection g u σ τ) β := by
  unfold projection eval
  rw [dh_agree g σ β, dh_agree u τ β]
  exact (mul_pow _ _ _).symm

/-- In a commutative group with public bases $g,u$ satisfying $g^q=u^q=1$ for a positive natural
number $q$, let $(h_1,h_2)$ be the tagged projection of the secret exponents
$\sigma_1,\tau_1,\sigma_2,\tau_2 \in \mathbb{Z}/q$. For any witness $\beta$ and tag $\rho$ in
$\mathbb{Z}/q$, the tagged hash of $(g^\beta,u^\beta)$ is $(h_1h_2^\rho)^\beta$, using `gpow`
for powers by modular exponents. This is the projective evaluation identity of Boneh and Shoup,
§12.5.2. -/
theorem taggedEval_ddh [NeZero q] {g u : G} (hg : g ^ q = 1) (hu : u ^ q = 1)
    (σ₁ τ₁ σ₂ τ₂ β ρ : ZMod q) :
    let h := taggedProjection g u σ₁ τ₁ σ₂ τ₂
    taggedEval (gpow g β) (gpow u β) σ₁ τ₁ σ₂ τ₂ ρ = gpow (h.1 * gpow h.2 ρ) β := by
  dsimp only [taggedProjection]
  rw [taggedEval, eval_ddh]
  congr 1
  change gpow g (σ₁ + ρ * σ₂) * gpow u (τ₁ + ρ * τ₂) =
    (gpow g σ₁ * gpow u τ₁) * gpow (gpow g σ₂ * gpow u τ₂) ρ
  have hpow : gpow (gpow g σ₂ * gpow u τ₂) ρ = gpow (gpow g σ₂) ρ * gpow (gpow u τ₂) ρ :=
    mul_pow _ _ _
  rw [gpow_add hg, gpow_add hu, mul_comm ρ σ₂, mul_comm ρ τ₂, gpow_mul hg, gpow_mul hu, hpow]
  ac_rfl

end Cslib.Crypto.PublicKey.DiffieHellmanProjectiveHash
