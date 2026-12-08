/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Games
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.PowerBasis

@[expose] public section

namespace Cslib.Crypto.Signatures.ECDSA

/-- Private keys and per-message secrets, represented as integers in `[1, n - 1]`. -/
def Scalar (n : ℕ) := {a : ℕ // 1 ≤ a ∧ a < n}

/-- The field-element conversion of NIST SP 800-186, Appendix F.1, using least nonnegative
representatives or polynomial-basis coefficients evaluated at `2`. -/
def IsNISTConversion {K : Type*} [Field K] [Fintype K] (convert : K → ℕ) : Prop :=
  let q := Fintype.card K
  (q.Prime ∧ Odd q ∧ ∀ x, convert x < q ∧ (convert x : K) = x) ∨
    ∃ alg : Algebra (ZMod 2) K,
      letI := alg
      ∃ b : PowerBasis (ZMod 2) K,
        q = 2 ^ b.dim ∧ ∀ x, convert x = ∑ i, (b.basis.repr x i).val * 2 ^ i.val

/-- Take the leftmost `min (len(n), hashlen)` bits of a hash encoded as an integer. -/
def hashToInteger (n hashlen : ℕ) (digest : Fin (2 ^ hashlen)) : ℕ :=
  digest.val / 2 ^ (hashlen - min (Nat.log 2 n + 1) hashlen)

/-- A signing attempt with a supplied nonce. Given a nonce `k`, let `R = [k]G`. The attempt
fails (`none`) if `R` is the point at infinity; otherwise `r = convert(x_R) mod n` and
`s = k⁻¹(e(m) + r·d) mod n`, and it fails if `r = 0` or `s = 0` and returns `(r, s)`
otherwise. -/
noncomputable def signAttempt {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (G : E.toAffine.Point) (n : ℕ) (convert : K → ℕ) (e : M → ℕ)
    (d : Scalar n) (message : M) (k : Scalar n) : Option (ℕ × ℕ) :=
  match k.val • G with
  | .zero => none
  | .some x _ _ =>
      let r := convert x % n
      let s := ((k.val : ZMod n)⁻¹ * ((e message : ZMod n) + r * d.val)).val
      if r = 0 ∨ s = 0 then none else some (r, s)

/-- Core verification. It rejects `none` and any `(r, s)` with `r` or `s` outside
`[1, n - 1]`; otherwise it sets `u = e(m)·s⁻¹ mod n`, `v = r·s⁻¹ mod n` and
`R₁ = [u]G + [v]Q`, rejects if `R₁` is the point at infinity, and accepts exactly when
`r = convert(x_R₁) mod n`. -/
noncomputable def verify {K M : Type*} [Field K] [DecidableEq K] (E : WeierstrassCurve K)
    (G : E.toAffine.Point) (n : ℕ) (convert : K → ℕ) (e : M → ℕ)
    (Q : E.toAffine.Point) (message : M) : Option (ℕ × ℕ) → Bool
  | none => false
  | some (r, s) =>
      if 1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n then
        let u := ((e message : ZMod n) * (s : ZMod n)⁻¹).val
        let v := ((r : ZMod n) * (s : ZMod n)⁻¹).val
        match u • G + v • Q with
        | .zero => false
        | .some x _ _ => decide (r = convert x % n)
      else false

/-- Random nonce laws (left) or a deterministic nonce function (right). -/
def NonceGenerator (n : ℕ) (M : Type*) :=
  (Scalar n → M → PMF (Scalar n)) ⊕ (Scalar n → M → Scalar n)

/-- The mathematical core of ECDSA. The finite field is either of odd prime cardinality with
least nonnegative representatives, or of cardinality `2 ^ m` with the polynomial-basis
conversion. The curve is elliptic, `G` has prime order `n`, and the cofactor is the number of
rational points divided by `n`. The message representative is the leftmost
`min (len(n), hashlen)` bits of the supplied hash.

Keys are `1 ≤ d < n`, with public key `Q = [d]G`. For `1 ≤ k < n`, signing computes
`R = [k]G`, `r = convert(x_R) mod n` and `s = k⁻¹(e + rd) mod n`, failing when `r` or `s`
is zero. A random generator draws afresh on failure; its output law satisfies the displayed
retry equation. `hSuccess` supplies a successful nonce in each random law's support, so retry
terminates almost surely and is representable by a total `PMF`. A deterministic generator
returns the attempt, including failure, without retrying.

Verification rejects failure, components outside `[1, n - 1]`, and
`R₁ = [e s⁻¹]G + [r s⁻¹]Q = O`; otherwise it accepts exactly when
`r = convert(x_R₁) mod n`. The standard additionally fixes approved curves, hashes, encodings
and nonce generators, and recommends public-key validation; these policy choices are not
implemented here. Using an arbitrary injective field conversion would give generalized
ECDSA rather than the standard instance recorded by `hConversion`. Galbraith describes the
corresponding prime-order-group formulation with a map to `ZMod n`.

Sources: NIST, FIPS 186-5 (2023), §§6.1–6.4, doi:10.6028/NIST.FIPS.186-5;
NIST SP 800-186 (2023), Appendix F.1, doi:10.6028/NIST.SP.800-186;
S. D. Galbraith, Mathematics of Public Key Cryptography, extended and corrected version 2.0,
§22.2.2, doi:10.1017/CBO9781139012843. -/
def_wanted ecdsa {K M : Type*} [Field K] [Fintype K] [DecidableEq K] (E : WeierstrassCurve K)
    [E.IsElliptic] (n : ℕ) (hn : n.Prime) (G : E.toAffine.Point)
    (hOrder : addOrderOf G = n) (cofactor : ℕ)
    (hCofactor : cofactor = Nat.card E.toAffine.Point / n)
    (convert : K → ℕ) (hConversion : IsNISTConversion convert)
    (hashlen : ℕ) (hash : M → Fin (2 ^ hashlen)) (e : M → ℕ)
    (hHash : ∀ message, e message = hashToInteger n hashlen (hash message))
    (keys : PMF (Scalar n)) (generator : NonceGenerator n M)
    (hSuccess : match generator with
      | .inl nonces => ∀ d message, ∃ k,
          signAttempt E G n convert e d message k ≠ none ∧ k ∈ (nonces d message).support
      | .inr _ => True) :
    { scheme : Framework.SigScheme M E.toAffine.Point (Scalar n) (Option (ℕ × ℕ)) //
      scheme.gen = keys.map (fun d => (d.val • G, d)) ∧
      (match generator with
        | .inl nonces => ∀ d message,
            scheme.sign d message = (nonces d message).bind fun k =>
              (signAttempt E G n convert e d message k).elim (scheme.sign d message)
                (fun signature => PMF.pure (some signature))
        | .inr nonce => ∀ d message,
            scheme.sign d message = PMF.pure
              (signAttempt E G n convert e d message (nonce d message))) ∧
      scheme.verify = verify E G n convert e }

end Cslib.Crypto.Signatures.ECDSA
