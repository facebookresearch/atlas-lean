# UC-secure bit commitment in the CRS hybrid model

Although UC bit commitments are impossible in the plain model, there exists a non-interactive protocol in the common reference string hybrid model $\mathcal{F}_{\mathrm{CRS}}$ that UC-realizes $\mathcal{F}_{\mathrm{com}}$ under trapdoor permutations.

Let $\mathcal{F}_{\mathrm{CRS}}^{\mathcal{D}}$ be the ideal common reference string functionality that samples a reference string $\mathrm{crs} \leftarrow \mathcal{D}(1^\lambda)$ once per session and delivers it to all parties and the adversary upon request, and let $\mathcal{F}_{\mathrm{com}}$ be the ideal two-party bit-commitment functionality.

**Theorem (Canetti–Fischlin).** Assuming the existence of enhanced trapdoor permutations (alternatively, an equivocable commitment scheme paired with an IND-CCA2 public-key encryption scheme), there exists a protocol $\pi_{\mathrm{CF}}$ in the $\mathcal{F}_{\mathrm{CRS}}$-hybrid model that UC-realizes $\mathcal{F}_{\mathrm{com}}$ against static and adaptive corruptions.

Crucially, in the local $\mathcal{F}_{\mathrm{CRS}}$-hybrid model, the UC simulator $\mathcal{S}$ generates $\mathrm{crs}$ together with a trapdoor enabling straight-line extraction of a corrupted committer's bit and straight-line equivocation against a corrupted receiver without rewinding the environment.

## Proof sketch

In Canetti–Fischlin's one-time CRS scheme, the CRS specifies a pair of public keys $(pk_0, pk_1)$ for a CPA-secure trapdoor-permutation encryption scheme (upgraded to IND-CCA2 in their multi-session reusable-CRS construction) together with parameters for a trapdoor (equivocable) bit-commitment scheme. To commit to $b \in \{0, 1\}$, the committer first computes an equivocable commitment $c$ to $b$ itself (which provides binding against a malicious committer), then encrypts the opening of $c$ for bit $b$ under $pk_b$ and encrypts dummy randomness under $pk_{1-b}$, tagging ciphertexts with the session and party identifiers. Against a corrupted committer, the simulator uses $(sk_0, sk_1)$ to decrypt both ciphertexts and extract the unique bit $b$ whose decrypted opening validly opens $c$; against a corrupted receiver, the simulator forms an equivocable commitment $c$, encrypts openings for $0$ under $pk_0$ and for $1$ under $pk_1$ (using the commitment trapdoor), and later reveals the opening matching the bit received from $\mathcal{F}_{\mathrm{com}}$.

## Depends on

- [UC emulation](../uc-emulation.md)
- [The ideal UC bit-commitment functionality](uc-commitment-functionality.md)
- [Canetti–Fischlin: UC commitments are impossible in the plain model](uc-commitment-impossibility.md)

## Proof depends on

- [UC emulation](../uc-emulation.md)
- [The ideal UC bit-commitment functionality](uc-commitment-functionality.md)
- [Completeness of the dummy adversary](uc-dummy-adversary.md)

## Sources

- R. Canetti and M. Fischlin, "Universally Composable Commitments", *CRYPTO 2001*, LNCS 2139, Theorem 3 ([DOI 10.1007/3-540-44647-8_2](https://doi.org/10.1007/3-540-44647-8_2)).
