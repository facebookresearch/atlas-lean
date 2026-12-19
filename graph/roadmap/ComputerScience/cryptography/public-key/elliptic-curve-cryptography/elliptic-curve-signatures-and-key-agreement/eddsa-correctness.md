# Correctness of EdDSA

EdDSA verification accepts every EdDSA signature under the matching public key, and so does cofactorless verification.

**Theorem.** Fix EdDSA parameters as on the [EdDSA](eddsa.md) page. Let $k$ be a secret key with public key $\mathrm{ENC}(A)$, let $M$ be a message and let $\mathrm{ENC}(R)\,\|\,\mathrm{ENC}(S)$ be the signature of $M$ under $k$. Then EdDSA verification accepts this signature on $M$ under $\mathrm{ENC}(A)$, and so does [cofactorless verification](cofactorless-eddsa-verification.md). In particular EdDSA, with key generation choosing the secret key $k$ among the $b$-bit strings, is correct in the sense of [Correctness of a signature scheme](../../../security-games/generic-security-games/correct-4.md).

## Depends on

- [EdDSA](eddsa.md)
- [Cofactorless EdDSA verification](cofactorless-eddsa-verification.md)
- [Correctness of a signature scheme](../../../security-games/generic-security-games/correct-4.md)

## Proof depends on

- [EdDSA point decoding inverts point encoding](eddsa-point-decoding-inverts-point-encoding.md)
- [An honest EdDSA signature satisfies the cofactorless equation](honest-eddsa-signatures-satisfy-the-cofactorless-equation.md)
- [Cofactorless EdDSA verification implies cofactored verification](cofactorless-eddsa-verification-implies-cofactored-verification.md)

## Sources

- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Verification" and "Cofactorless verification" (p. 3): the signature of a message passes cofactorless verification, and so it passes verification.
- D. J. Bernstein, N. Duif, T. Lange, P. Schwabe and B.-Y. Yang, "High-speed high-security signatures", *Journal of Cryptographic Engineering* 2(2):77–89, 2012, doi:10.1007/s13389-012-0027-1; numbering from the authors' version of 2011-09-26, <https://ed25519.cr.yp.to/ed25519-20110926.pdf>, Section 2 (pp. 6–7), for the original EdDSA, which in the notation of the EdDSA page has $p\equiv1\pmod 4$, $a=-1$, $c=3$, $n=b-2$ and $\mathrm{PH}$ the identity, and requires $b\ge10$ and $2^{b-4}<L<2^{b-3}$: signatures pass verification.
- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 3.2–3.4, for the keys, signing and verification of generic EdDSA.
