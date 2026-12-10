# Domain separation of pure and pre-hash SLH-DSA messages

Let $\mathcal{C}$ be the byte strings of length at most $255$, and let the [pure and pre-hash encodings](slh-dsa-pure-and-prehash-signing.md) be

$$
E_{\mathrm{pure}}(\mathit{ctx}, M) = \mathrm{toByte}(0, 1) \Vert \mathrm{toByte}(|\mathit{ctx}|, 1) \Vert \mathit{ctx} \Vert M, \qquad
E_{\mathrm{pre}}(\mathit{ctx}, O, D) = \mathrm{toByte}(1, 1) \Vert \mathrm{toByte}(|\mathit{ctx}|, 1) \Vert \mathit{ctx} \Vert O \Vert D,
$$

for $\mathit{ctx} \in \mathcal{C}$, byte strings $M$ and $D$, and $O$ in the set $\mathcal{O}$ of byte strings of length at least $2$ whose second byte $L$ satisfies $L < 128$ and $|O| = L + 2$ (DER encodings with a short-form length, such as the four object identifiers listed for pre-hashing). Then $E_{\mathrm{pure}}$ is injective on $\mathcal{C} \times \mathbb{B}^*$, $E_{\mathrm{pre}}$ is injective on $\mathcal{C} \times \mathcal{O} \times \mathbb{B}^*$, and their images are disjoint. Consequently the message passed to slh_sign_internal and slh_verify_internal determines the mode, the context string and either the message (pure) or the encoded identifier and the digest $\mathrm{PH}(M)$ (pre-hash); if distinct pre-hash functions have distinct identifiers, it also determines $\mathrm{PH}$.

The source introduces the domain separator to prevent pre-hash signatures from verifying as pure signatures and vice versa (Section 10.2.1); disjoint encoding images are the underlying encoding property. It is a statement about encodings only: it does not determine $M$ from $\mathrm{PH}(M)$ when $\mathrm{PH}$ has collisions, and it gives no unforgeability guarantee by itself.

## Proof sketch

The first byte separates the images. Within one encoding, the second byte gives $|\mathit{ctx}|$, which delimits $\mathit{ctx}$; in the pre-hash encoding the second byte of $O$ then gives $|O|$, which delimits $O$, and the rest is $M$ or $D$.

## Depends on

- [Pure SLH-DSA and HashSLH-DSA](slh-dsa-pure-and-prehash-signing.md)

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", Federal Information Processing Standards Publication 205, 2024, doi:10.6028/NIST.FIPS.205, <https://doi.org/10.6028/NIST.FIPS.205>: Section 10.2 (Algorithms 22 and 23), Section 10.3 (Algorithms 24 and 25).
