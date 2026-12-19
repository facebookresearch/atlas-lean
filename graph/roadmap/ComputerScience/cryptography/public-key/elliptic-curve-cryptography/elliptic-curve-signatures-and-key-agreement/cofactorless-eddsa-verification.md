# Cofactorless EdDSA verification

Cofactorless verification parses its inputs exactly as EdDSA verification does, but accepts if and only if $[S]B=R+[h]A$, without the factor $2^c$.

Fix EdDSA parameters as on the [EdDSA](eddsa.md) page: the twisted Edwards curve $E$ over $\mathbb{F}_p$ with its group law, the base point $B$, the odd prime $L$, the integer $c$, the hash function $H$, the prehash function $\mathrm{PH}$ and the encodings $\mathrm{ENC}$. *Cofactorless verification* of a $2b$-bit signature on a message $M$ under a $b$-bit public key works as follows. Decode the public key as a point $A\in E$ and the first half of the signature as a point $R\in E$, and read the second half as a little-endian integer $S$; reject if a decoding fails or $S\ge L$. Compute $h=H(\mathrm{ENC}(R)\,\|\,\mathrm{ENC}(A)\,\|\,\mathrm{PH}(M))$, using the received strings, and accept if and only if

$$
[S]B=R+[h]A\quad\text{in }E .
$$

The decodings, the rejections and $h$ are those of EdDSA verification; only the final equation differs from its equation $[2^cS]B=[2^c]R+[2^ch]A$.

## Depends on

- [EdDSA](eddsa.md)

## Proof depends on

None.

## Sources

- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Cofactorless verification" (p. 3), defining the cofactorless verifier by the equation $SB=R+H(R,A,M)A$ in place of the equation of "Verification" (p. 3).
- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 5.1.7 (step 3) and 5.2.7 (step 3), for Ed25519 and Ed448: in place of the equation multiplied by $8$, respectively $4$, a verifier may check $[S]B=R+[k]A'$.
- D. J. Bernstein, N. Duif, T. Lange, P. Schwabe and B.-Y. Yang, "High-speed high-security signatures", *Journal of Cryptographic Engineering* 2(2):77–89, 2012, doi:10.1007/s13389-012-0027-1; numbering from the authors' version of 2011-09-26, <https://ed25519.cr.yp.to/ed25519-20110926.pdf>, Section 2 (p. 7), for the original EdDSA, which in the notation of the EdDSA page has $p\equiv1\pmod 4$, $a=-1$, $c=3$, $n=b-2$ and $\mathrm{PH}$ the identity, and requires $b\ge10$ and $2^{b-4}<L<2^{b-3}$: the verifier may check the stronger equation $SB=R+H(R,A,M)A$ and reject the signature when it fails.
