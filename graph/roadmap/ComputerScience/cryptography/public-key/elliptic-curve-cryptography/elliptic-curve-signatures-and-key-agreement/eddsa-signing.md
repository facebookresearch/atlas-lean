# EdDSA signing

Fix generic EdDSA parameters with hash $H$, prehash $\mathrm{PH}$, bit length $b$ and base point $B$ of order $L$. Expand a secret key $k\in\{0,1\}^b$ to its scalar $s$, prefix $t$ and public point $A=[s]B$. Write $\Vert$ for concatenation, $\mathrm{ENC}$ for point encoding and $\mathrm{LE}_b$ for the $b$-bit representation of a nonnegative integer below $2^b$, least significant bit first. Read each $2b$-bit hash output as an integer in the same bit order.

For a message $M$, put $T=\mathrm{PH}(M)$. The nonce $r$, commitment $R$, challenge $h$ and response $S$ are

$$
\begin{aligned}
r &= H(t\mathbin\Vert T), & R &= [r]B,\\
h &= H(\mathrm{ENC}(R)\mathbin\Vert\mathrm{ENC}(A)\mathbin\Vert T), & S &= (r+hs)\bmod L.
\end{aligned}
$$

The remainder $S$ lies in $\{0,\ldots,L-1\}$. The signature is the $2b$-bit string $\mathrm{ENC}(R)\mathbin\Vert\mathrm{LE}_b(S)$.

## Depends on

- [EdDSA parameters](eddsa-parameters.md)
- [EdDSA point encoding](eddsa-point-encoding.md)
- [EdDSA key expansion](eddsa-key-expansion.md)

## Proof depends on

None.

## Sources

- S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032, IRTF, 2017, doi:10.17487/RFC8032, Sections 2 and 3.1–3.4.
- D. J. Bernstein, S. Josefsson, T. Lange, P. Schwabe and B.-Y. Yang, *EdDSA for more curves*, 2015, <https://ed25519.cr.yp.to/eddsa-20150704.pdf>, p. 2 (integer encoding and prehash) and p. 3 (signing).
