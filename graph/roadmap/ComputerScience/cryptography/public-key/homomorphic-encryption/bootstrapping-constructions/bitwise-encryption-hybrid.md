# Bit-by-bit encryption of words is IND-CPA secure

For each security parameter $n$, let $\mathcal{E}_n$ be a [public-key encryption scheme](../../../security-games/generic-security-games/pkescheme.md) for single bits whose encryption draws an explicit coin, independent of the key and the message, and encrypt a word $x \in \{0,1\}^{\ell(n)}$ by encrypting each bit independently under the same public key. Advantages are $|\Pr[\text{win}] - 1/2|$.

1. *(Reduction.)* For every $n$ and every adversary $\mathcal{A}$ that sees the public key, chooses two words of length $\ell(n)$ and guesses which one is encrypted, there is a bit adversary $\mathcal{B}$ with

    $$
    \mathrm{Adv}(\mathcal{A}) \le 2\ell(n) \cdot \mathrm{Adv}(\mathcal{B}).
    $$

    $\mathcal{B}$ picks a coordinate $j < \ell(n)$ uniformly at random, encrypts the other coordinates of the $j$-th hybrid (one of the two chosen words with its first $j$ bits replaced by zeros) itself, inserts its challenge ciphertext at coordinate $j$, and outputs $\mathcal{A}$'s guess. If running $\mathcal{A}$ (choosing and guessing) takes at most $t_A$ transitions and one encryption at most $t_{\mathrm{Enc}}$, counting only the transitions of these black-box subroutines, then $\mathcal{B}$ takes at most $t_A + \ell(n)\, t_{\mathrm{Enc}}$.
2. *(Security transfer.)* If $\ell(n) \le n^d$ for some $d$ and all large $n$, the admissible bit adversaries include both reductions of every admissible word adversary, and $\mathcal{E}$ is [IND-CPA secure](../../../security-games/asymptotic-security/pub-cpasecure.md) against the admissible bit adversaries, then the bit-by-bit scheme is IND-CPA secure against the admissible word adversaries.

The admissible classes are parameters; no probabilistic polynomial-time machine model is fixed.

## Sources

- Craig Gentry, "Fully Homomorphic Encryption Using Ideal Lattices", Proceedings of the Forty-First Annual ACM Symposium on Theory of Computing, 2009, pp. 169–178.
- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023, Section 11.3.2, Theorem 11.1 and its proof, which give the direct hybrid between two message sequences; the two hybrids through the all-zero word, with the factor $2\ell$, and the transition-count bound are derived here.
