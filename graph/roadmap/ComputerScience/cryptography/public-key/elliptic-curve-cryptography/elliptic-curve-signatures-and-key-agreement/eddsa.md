# EdDSA

EdDSA is a deterministic Schnorr-type signature scheme on a twisted Edwards curve. For the generic scheme, fix [EdDSA parameters](eddsa-parameters.md). Use [EdDSA key expansion](eddsa-key-expansion.md) for the public key and [EdDSA signing](eddsa-signing.md) for the signature. The same hash $H$ serves for key expansion, the nonce and the challenge.

**Point decoding.** Let $e$ be the field encoding and $b$ the point length in bits. To parse a string as a point of the curve group $E$ with coefficients $a,d$ over $\mathbb F_p$, require $b$ bits and a prefix of length $b-1$ of the form $e(y)$. For that $y$, set

$$
w=\frac{y^2-1}{dy^2-a}.
$$

Take a square root $x$ of $w$ whose sign bit $\sigma(x)$ from [EdDSA point encoding](eddsa-point-encoding.md) matches the last bit. Return $(x,y)$. Parsing fails on a wrong length, an invalid field encoding or the absence of a matching root, including a final $1$ for $x=0$.

**Verification.** For a message $M$, a $b$-bit public key $U$ and a $2b$-bit signature $V\mathbin\Vert W$ with two $b$-bit halves, decode $U$ and $V$ as points $A$ and $R$, respectively. Read $W$ as an unsigned integer $S$, least significant bit first. Reject a failed parse or $S\ge L$, where $L$ is the order of the base point $B$.

With $\Vert$ denoting concatenation, read the challenge $h=H(V\mathbin\Vert U\mathbin\Vert\mathrm{PH}(M))$ as a little-endian integer, using the received strings and the prehash $\mathrm{PH}$. Accept exactly when the following equation holds in $E$, with cofactor $2^c$ and scalar multiplication denoted by brackets:

$$
[2^c S]B=[2^c]R+[2^c h]A.
$$

## Depends on

- [Signature scheme](../../../security-games/generic-security-games/sig-scheme.md)
- [The twisted Edwards group law for EdDSA](eddsa-twisted-edwards-group.md)
- [EdDSA parameters](eddsa-parameters.md)
- [EdDSA point encoding](eddsa-point-encoding.md)
- [EdDSA key expansion](eddsa-key-expansion.md)
- [EdDSA signing](eddsa-signing.md)

## Proof depends on

None.

## Expansion

- Show that $dy^2-a$ is nonzero for every $y\in\mathbb F_p$ under the EdDSA parameter conditions.
- Show that decoding recovers every encoded point of $E$ and accepts exactly the strings in the image of point encoding.
- Determine $s\bmod L$ from two signing responses with the same secret scalar $s$ and nonce $r$ when the two challenges differ modulo $L$.

## Sources

- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 1, 2, 3 (parameters and group law), 3.1–3.4, 5.1 (especially 5.1.3), 5.2 (especially 5.2.3) and 8.4.
- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, "Encoding and parsing curve points", "Secret keys and public keys", "Signing" and "Verification".
- D. J. Bernstein, N. Duif, T. Lange, P. Schwabe and B.-Y. Yang, "High-speed high-security signatures", *Journal of Cryptographic Engineering* 2(2):77–89, 2012, doi:10.1007/s13389-012-0027-1; numbering from the authors' version of 2011-09-26, <https://ed25519.cr.yp.to/ed25519-20110926.pdf>, Section 2.
