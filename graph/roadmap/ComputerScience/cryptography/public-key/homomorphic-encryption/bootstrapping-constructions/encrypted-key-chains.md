# Acyclic chains of encrypted secret keys

For a public-key bit-encryption scheme and a depth $L$, an *acyclic key chain* is the random choice of $L + 1$ independently generated key pairs together with $L$ *links*, each encrypting the bits of one secret key under the next public key.

Let $\mathcal{E} = (\mathrm{Gen}, \mathrm{Enc}, \mathrm{Dec})$ be a [public-key encryption scheme](../../../security-games/generic-security-games/pkescheme.md) whose messages are bits, with public keys $pk$, secret keys $sk$ and ciphertexts in arbitrary sets. Let $\mathrm{code}$ be a binary encoding of secret keys: a map sending each secret key $sk$ to a finite bit string $\mathrm{code}(sk) \in \{0, 1\}^*$, together with a decoding map that recovers $sk$ from $\mathrm{code}(sk)$. For $L \ge 0$, the *acyclic key chain* of depth $L$ is the probability distribution of the pair

$$
\big( (pk_0, sk_0), \dots, (pk_L, sk_L);\ \overline{sk_0}, \dots, \overline{sk_{L-1}} \big)
$$

of $L + 1$ key pairs and $L$ links obtained as follows. The key pairs $(pk_i, sk_i)$, $0 \le i \le L$, are drawn independently from $\mathrm{Gen}$. Given them, for each $i < L$ with $\mathrm{code}(sk_i) = b_1 \cdots b_m$, the link $\overline{sk_i} = (c_1, \dots, c_m)$ is the list of encryptions $c_j \leftarrow \mathrm{Enc}_{pk_{i+1}}(b_j)$, all of these encryptions, over all links, being drawn independently. A link is the empty list when $\mathrm{code}(sk_i)$ is the empty string, and depth $L = 0$ gives one key pair and no links.

## Remarks

The [public acyclic key chain](../public-acyclic-key-chain.md) is the distribution of the public keys and links alone, and [validity of an acyclic key chain](../valid-acyclic-key-chain.md) says that each link is a possible output of encrypting the bits of the corresponding secret key, so that a valid chain has one fewer link than key pairs.

The source's claims beyond the statement above. Gentry's thesis says "in the description below we encrypt the secret keys in reverse order", and its key generation sets "$(sk_i, pk_i) \leftarrow \mathrm{KeyGen}_{\mathcal{E}}(\lambda)$ for $i \in [0, d]$" and "$\overline{sk_{ij}} \leftarrow \mathrm{Encrypt}_{\mathcal{E}}(pk_{i-1}, sk_{ij})$ for $i \in [1, d]$, $j \in [1, \ell]$" (Section 4.1, p. 46).

## Sources

- Craig Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", Proceedings of the Forty-First Annual ACM Symposium on Theory of Computing (STOC 2009), <https://doi.org/10.1145/1536414.1536440>.
- Craig Gentry, *A Fully Homomorphic Encryption Scheme*, PhD thesis, Stanford University, 2009, <https://crypto.stanford.edu/craig/craig-thesis.pdf>: Section 4.1, $\mathrm{KeyGen}_{\mathcal{E}^{(d)}}$, pp. 46–47.
