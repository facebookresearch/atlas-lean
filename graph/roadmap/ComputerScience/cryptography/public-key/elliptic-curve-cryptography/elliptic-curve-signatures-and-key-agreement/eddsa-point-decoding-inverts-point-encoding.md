# EdDSA point decoding inverts point encoding

Decoding the $b$-bit encoding $\mathrm{ENC}(P)$ of a point $P$ of the EdDSA curve succeeds and returns $P$.

**Theorem.** Fix EdDSA parameters as on the [EdDSA](eddsa.md) page. For every point $P=(x,y)\in E$, decoding the $b$-bit string $\mathrm{ENC}(P)$ as a point does not fail and returns $P$.

## Depends on

- [EdDSA](eddsa.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Encoding and parsing curve points" (p. 2): the parser recovers $(x,y)$ from its $b$-bit encoding, computing $x=\pm\sqrt{(y^2-1)/(dy^2-a)}$ with the sign given by the last bit.
- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Section 5.1.3, for Ed25519: the curve equation gives $x^2=(y^2-1)/(dy^2+1)$ with a nonzero denominator, and the last bit selects the square root.
- D. J. Bernstein, N. Duif, T. Lange, P. Schwabe and B.-Y. Yang, "High-speed high-security signatures", *Journal of Cryptographic Engineering* 2(2):77–89, 2012, doi:10.1007/s13389-012-0027-1; numbering from the authors' version of 2011-09-26, <https://ed25519.cr.yp.to/ed25519-20110926.pdf>, Section 2 (p. 6), for the original EdDSA, which in the notation of the EdDSA page has $p\equiv1\pmod 4$, $a=-1$, $c=3$, $n=b-2$ and $\mathrm{PH}$ the identity, and requires $b\ge10$ and $2^{b-4}<L<2^{b-3}$: the encoding determines $y$, and it determines $x$ through $x=\pm\sqrt{(y^2-1)/(dy^2+1)}$.
