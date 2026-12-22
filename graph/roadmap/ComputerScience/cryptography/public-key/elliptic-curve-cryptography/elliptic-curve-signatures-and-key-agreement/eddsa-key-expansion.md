# EdDSA key expansion

Fix EdDSA parameters with bit length $b$, scalar indices $c,n$, hash $H$ and base point $B$. For a secret key $k\in\{0,1\}^b$, number the bits of $H(k)$ from left to right as $h_0,\ldots,h_{2b-1}$. The secret scalar $s$ and the prefix $t$ for signing are

$$
s=2^n+\sum_{i=c}^{n-1}2^i h_i,\qquad t=(h_b,\ldots,h_{2b-1}).
$$

The sum is empty when $c=n$. The public key is the EdDSA point encoding $\mathrm{ENC}(A)$ of $A=[s]B$.

## Depends on

- [EdDSA parameters](eddsa-parameters.md)
- [EdDSA point encoding](eddsa-point-encoding.md)

## Proof depends on

None.

## Sources

- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 3, 3.2 and 3.3.
