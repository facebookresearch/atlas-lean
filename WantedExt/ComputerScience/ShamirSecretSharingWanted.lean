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
# Shamir threshold secret sharing
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

/-- **Shamir threshold secret sharing.** Over a finite field, let `m` parties have
pairwise distinct, nonzero evaluation points and let the threshold `t` satisfy `t < m`,
as bundled in `params : Params F (Fin m)`, with `t = params.threshold`.
The field then has more than `m` elements. Sample the coefficient vector uniformly,
form `f(X) = z + ∑ k : Fin t, r k * X^(k + 1)`, and give party `i` the share `f(α i)`.
The zero-based entry `r k` is the source's coefficient `rₖ₊₁`.

Every coalition `S` with at least `t + 1` parties reconstructs `z = f(0)` by the
weighted sum of its shares, with weights `∏ j ∈ S.erase i, α j / (α j - α i)`.
The canonical scheme uses uniform randomness, authorizes exactly these coalitions,
and gives all smaller coalitions identical view distributions for every pair of secrets.

Sources: A. Shamir, "How to Share a Secret", Communications of the ACM, 1979;
D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
theorem_wanted shamirThresholdSecretSharing {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (params : Params F (Fin m)) :
    m < Fintype.card F ∧
    let ss := scheme params
    ss.gen = Cslib.Probability.PMF.uniformOfFintype (Randomness params) ∧
      (∀ (z : F) (r : Randomness params),
        let f := Polynomial.sharingPolynomial z (Polynomial.tailPolynomial params.threshold r)
        f = _root_.Polynomial.C z +
          ∑ k : Fin params.threshold,
            _root_.Polynomial.C (r k) * _root_.Polynomial.X ^ (k.val + 1) ∧
        (∀ i : Fin m, ss.share r z i = f.eval (params.point i)) ∧
        f.eval 0 = z ∧
        ∀ (S : Finset (Fin m)), params.threshold + 1 ≤ S.card →
          ss.reconstruct S (ss.view S r z) = z ∧
          z = ∑ i ∈ S,
            (∏ j ∈ S.erase i, params.point j / (params.point j - params.point i)) *
              f.eval (params.point i)) ∧
      (∀ S : Finset (Fin m), ss.authorized S ↔ params.threshold + 1 ≤ S.card) ∧
      (∀ (S : Finset (Fin m)), S.card ≤ params.threshold → ∀ z₀ z₁ : F,
        viewDistOf ss.gen ss.share S z₀ = viewDistOf ss.gen ss.share S z₁)

end Cslib.Crypto.Protocols.SecretSharing.Shamir

end
