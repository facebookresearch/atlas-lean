# Cofactored EdDSA verification does not imply cofactorless verification

Some signatures pass EdDSA verification but fail cofactorless verification, so the converse of [Cofactorless EdDSA verification implies cofactored verification](cofactorless-eddsa-verification-implies-cofactored-verification.md) fails.

**Theorem.** Fix EdDSA parameters as on the [EdDSA](eddsa.md) page. There exist a $b$-bit public key, a message $M$ and a $2b$-bit signature such that EdDSA verification accepts the signature on $M$ under the public key while [cofactorless verification](cofactorless-eddsa-verification.md) rejects it.

## Depends on

- [EdDSA](eddsa.md)
- [Cofactorless EdDSA verification](cofactorless-eddsa-verification.md)

## Proof depends on

- [Twisted Edwards addition law](../../../../../AlgebraicGeometry/elliptic-curves/edwards-curves-and-complete-addition-laws/twisted-edwards-addition-law.md), for the point $(0,-1)$ of order $2$
- [EdDSA point decoding inverts point encoding](eddsa-point-decoding-inverts-point-encoding.md)

## Sources

- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Cofactorless verification" (pp. 3–4): a signer using a secret key outside the signing procedure can create strings that pass verification without passing cofactorless verification.
