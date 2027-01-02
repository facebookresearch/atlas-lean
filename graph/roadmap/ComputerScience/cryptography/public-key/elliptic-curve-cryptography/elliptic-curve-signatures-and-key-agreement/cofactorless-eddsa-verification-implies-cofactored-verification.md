# Cofactorless EdDSA verification implies cofactored verification

The cofactorless equation $[S]B=R+[h]A$ implies the verification equation $[2^cS]B=[2^c]R+[2^ch]A$, so every signature that cofactorless verification accepts is accepted by EdDSA verification.

**Theorem.** Fix EdDSA parameters as on the [EdDSA](eddsa.md) page. For all points $A,R\in E$, every $S\in\{0,\dots,L-1\}$ and every $h\in\{0,\dots,2^{2b}-1\}$,

$$
[S]B=R+[h]A\quad\Longrightarrow\quad[2^cS]B=[2^c]R+[2^ch]A .
$$

Consequently, for every $b$-bit public key, every message $M$ and every $2b$-bit string offered as a signature, if [cofactorless verification](cofactorless-eddsa-verification.md) accepts the string on $M$ under the public key, then EdDSA verification accepts it too.

## Remarks

The source's claims beyond the statement above. Bernstein, Josefsson, Lange, Schwabe and Yang ("Cofactorless verification", pp. 3–4) add that the converse fails: a signer who uses a secret key but departs from the signing procedure can produce candidate signature strings that EdDSA verification accepts and cofactorless verification rejects. Such strings are not outputs of the signing procedure.

## Depends on

- [EdDSA](eddsa.md)
- [Cofactorless EdDSA verification](cofactorless-eddsa-verification.md)

## Proof depends on

- [Twisted Edwards addition law](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/edwards-curves-and-complete-addition-laws/twisted-edwards-addition-law.md), whose formula is symmetric in the two points, so that $E$ is an abelian group and $[n](P+Q)=[n]P+[n]Q$

## Sources

- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Cofactorless verification": any alleged signature that passes cofactorless verification also passes verification (p. 3), and the converse fails for strings made outside the signing procedure (pp. 3–4).
- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 5.1.7 (step 3), 5.2.7 (step 3) and 8.8, for Ed25519 and Ed448: checking $[S]B=R+[k]A'$ instead is sufficient, and a signature that satisfies the equation without the cofactor satisfies the multiplied one.
- D. J. Bernstein, N. Duif, T. Lange, P. Schwabe and B.-Y. Yang, "High-speed high-security signatures", *Journal of Cryptographic Engineering* 2(2):77–89, 2012, doi:10.1007/s13389-012-0027-1; numbering from the authors' version of 2011-09-26, <https://ed25519.cr.yp.to/ed25519-20110926.pdf>, Section 2 (p. 7), for the original EdDSA, which in the notation of the EdDSA page has $p\equiv1\pmod 4$, $a=-1$, $c=3$, $n=b-2$ and $\mathrm{PH}$ the identity, and requires $b\ge10$ and $2^{b-4}<L<2^{b-3}$: the verifier may check the stronger equation $SB=R+H(R,A,M)A$ in place of $8SB=8R+8H(R,A,M)A$.
