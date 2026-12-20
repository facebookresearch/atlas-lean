# Nonce CPA security

Let $\mathcal{E}_n$ be a family, indexed by the security parameter $n$, of [nonce-based ciphers](nonce-enc-scheme.md): each encrypts deterministically as $c = E(k, m, N)$ under a key $k$ drawn from its key distribution and a nonce $N$, and decrypts with the same nonce. In world $b \in \{0, 1\}$ of the left-or-right experiment of a [nonce CPA adversary](nonce-cpaadversary.md), one key and the adversary's coins are sampled; each adaptive query $(m_0, m_1, N)$, with $m_0$ and $m_1$ of the same length under a fixed length function, is answered by $E(k, m_b, N)$; and the adversary outputs a bit. Its [advantage](nonce-cpa-advantage.md) is the absolute difference between the probabilities that it outputs $1$ in the two worlds. An adversary is [nonce-respecting](nonce-respecting.md) if, in both worlds, no reachable run uses a nonce twice.

The family is *nonce CPA secure* relative to a class of admissible adversary families if every admissible family that is nonce-respecting at every security parameter has negligible advantage. Taking the efficient adversary families as the class gives the computational notion: every efficient adversary that never repeats a nonce across its queries has negligible advantage. Correctness of the ciphers is not part of the notion.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>: Section 5.5, pp. 201–202 (nonce-based ciphers, Attack Game 5.3 and Definition 5.3).
