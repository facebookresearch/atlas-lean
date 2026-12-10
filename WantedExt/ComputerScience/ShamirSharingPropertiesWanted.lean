/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Crypto.Protocols.SecretSharing.Shamir

/-!
# Linearity, multiplicativity and privacy of Shamir sharing
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open scoped BigOperators

/-- **Linearity, multiplicativity and privacy of Shamir sharing.** Over a finite field `F`,
with `m` parties, threshold `t = params.threshold` and evaluation points bundled in
`params : Params F (Fin m)`, let `ss` be the canonical Shamir scheme with uniform randomness.
(i) Linearity: shares of `z + z'` under randomness `r + r'` are the sums of the shares,
shares of `c * z` under `c • r` are `c` times the shares, reconstruction from any share
vector is the linear functional with Lagrange weights
`∏ j ∈ S.erase i, α j / (α j - α i)`, and for every set `L` of at least `t` parties each
party's share is a fixed linear combination of the secret and the shares of `L`.
(ii) Multiplicativity: the pointwise products of shares of `a` and `b` are the evaluations
of a degree-`2 * t` polynomial with constant term `a * b`, so when `2 * t < m` Lagrange
reconstruction from all products returns `a * b`.
(iii) Privacy: for every coalition `I` with `|I| ≤ t` the view distribution for any secret
is uniform on `F ^ I`, and for a vector of `κ` secrets shared with independent uniform
randomness the joint view of `I` is uniform on `(F ^ I) ^ κ`.
Finiteness of `F` follows the prerequisite Shamir threshold sharing statement.

Sources: A. Shamir, "How to Share a Secret", Communications of the ACM, 1979;
M. Ben-Or, S. Goldwasser and A. Wigderson, "Completeness Theorems for Non-Cryptographic
Fault-Tolerant Distributed Computation", Proceedings of the Twentieth Annual ACM Symposium
on Theory of Computing, 1988;
G. Asharov and Y. Lindell, "A Full Proof of the BGW Protocol for Perfectly Secure
Multiparty Computation", Journal of Cryptology, 2017;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
theorem_wanted shamirSharingLinearityMultiplicativityPrivacy {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (params : Params F (Fin m)) :
    let ss := scheme params
    (∀ (z z' : F) (r r' : Randomness params) (i : Fin m),
      ss.share (r + r') (z + z') i = ss.share r z i + ss.share r' z' i) ∧
    (∀ (c z : F) (r : Randomness params) (i : Fin m),
      ss.share (c • r) (c * z) i = c * ss.share r z i) ∧
    (∀ (S : Finset (Fin m)) (σ : S → F),
      ss.reconstruct S σ = ∑ i : S,
        (∏ j ∈ S.erase ↑i, params.point j / (params.point j - params.point ↑i)) * σ i) ∧
    (∀ (L : Finset (Fin m)), params.threshold ≤ L.card → ∀ (j : Fin m),
      ∃ (c : F) (w : L → F), ∀ (z : F) (r : Randomness params),
        ss.share r z j = c * z + ∑ i : L, w i * ss.share r z ↑i) ∧
    (∀ (a b : F) (ra rb : Randomness params),
      let fa := Polynomial.sharingPolynomial a (Polynomial.tailPolynomial params.threshold ra)
      let fb := Polynomial.sharingPolynomial b (Polynomial.tailPolynomial params.threshold rb)
      let h := fa * fb
      h.natDegree ≤ 2 * params.threshold ∧
      h.eval 0 = a * b ∧
      ∀ (i : Fin m), h.eval (params.point i) = ss.share ra a i * ss.share rb b i) ∧
    (2 * params.threshold < m →
      ∀ (a b : F) (ra rb : Randomness params),
        ss.reconstruct (Finset.univ : Finset (Fin m))
          (fun i => ss.share ra a ↑i * ss.share rb b ↑i) = a * b) ∧
    (∀ (I : Finset (Fin m)), I.card ≤ params.threshold → ∀ (z : F),
      viewDistOf ss.gen ss.share I z =
        Cslib.Probability.PMF.uniformOfFintype (I → F)) ∧
    (∀ (κ : ℕ) (I : Finset (Fin m)), I.card ≤ params.threshold →
      ∀ (z : Fin κ → F),
        PMF.map (fun r : Fin κ → Randomness params => fun k (i : I) => ss.share (r k) (z k) ↑i)
          (Cslib.Probability.PMF.uniformOfFintype (Fin κ → Randomness params)) =
        Cslib.Probability.PMF.uniformOfFintype (Fin κ → I → F))

end Cslib.Crypto.Protocols.SecretSharing.Shamir

end
