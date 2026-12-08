# HMAC

For an iterated hash $H$ with block size $B$ bytes and digest length $d$ bytes, where $0 < d \le B$, and a key $K$ (hashed first if longer than $B$, then zero-padded to $B$ bytes), the HMAC of a message $m$ is

$$\mathrm{HMAC}(K, m) = H\bigl((K \oplus \mathrm{opad}) \,\|\, H((K \oplus \mathrm{ipad}) \,\|\, m)\bigr),$$

with $\mathrm{ipad} = \mathtt{0x36}^B$ and $\mathrm{opad} = \mathtt{0x5c}^B$. MGF1 is the related mask generation function $\mathrm{MGF1}(z, \ell)$, defined for $\ell \le 2^{32} d$ as the first $\ell$ bytes of $H(z \| \langle 0 \rangle_4) \| H(z \| \langle 1\rangle_4) \| \cdots$, where $\langle i \rangle_4$ is the four-byte big-endian encoding of $i$.

## Expansion

Statement prerequisites:

- [Merkle–Damgård hash with length strengthening](../../merkle-damg-rd-construction/hash.md)
- [Message authentication code](../../../security-games-and-reductions/generic-security-games/macscheme.md)

## Sources

- H. Krawczyk, M. Bellare and R. Canetti, "HMAC: Keyed-Hashing for Message Authentication", RFC 2104, 1997.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
