# IND-CPA security of Regev bit encryption

Let $n$ be the security parameter and let $m=m(n)\ge 1$ and $q=q(n)\ge 2$ be polynomially bounded integers. Consider the Regev bit-encryption family with these public parameters and efficiently samplable error laws $\chi_n$ on $\mathbb Z_q$. Suppose that decision LWE holds for $m$ samples in dimension $n$, modulus $q$, and error law $\chi_n$: no probabilistic polynomial-time algorithm distinguishes $(A,As+e)$ from $(A,b)$ with nonnegligible advantage. Here $A,s,b$ are independent and uniform of dimensions $m\times n,n,m$ over $\mathbb Z_q$, and $e$ has independent entries of law $\chi_n$ and is independent of them. Suppose also that

$$
\frac{m-(n+1)\log_2 q}{\log_2 n}\longrightarrow\infty.
$$

Then the encryption family is IND-CPA secure. For every probabilistic polynomial-time adversary, the difference in acceptance probabilities between seeing the public key with a fresh encryption of $0$ and seeing it with a fresh encryption of $1$ is negligible in absolute value. This is the single-challenge public-key experiment for bit messages; the adversary knows the encryption algorithm and the public key, but has no decryption oracle.

## Proof sketch

For a fixed bit, Peikert first replaces the real public key by a uniform matrix $C=[A\mid b]$. A decision-LWE distinguisher can perform the encryption itself on either candidate key. In the second experiment the random subset sum $C^{\mathsf T}r$ is replaced by a fresh uniform vector independent of $C$. The leftover hash bound applies to the pair including $C$. Translating the last coordinate of a uniform vector by the encoded bit preserves its law, so the final experiment is the same for both bits.

## Depends on

- [Regev’s subset-sum encryption scheme](scheme.md)
- [Decision learning-with-errors assumption](../learning-with-errors.md)
- [CPA security of public-key encryption families](../../../security-games/asymptotic-security/pub-cpasecure.md)

## Proof depends on

- [Replacing the public-key distribution in a CPA experiment](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/public-key-distribution-replacement.md)
- [Uniformity of binary subset sums with an entropy margin](subset-sum-uniformity.md)
- [Statistical distance bounds distinguishing advantage](../../../security-games/games-and-advantages/advantage-map-le-dist.md)
- [Triangle inequality for distinguishing advantage](../../../security-games/games-and-advantages/advantage-triangle.md)

## Sources

- C. Peikert, [“A decade of lattice cryptography”](https://doi.org/10.1561/0400000074), *Foundations and Trends in Theoretical Computer Science* 10(4) (2016), §2.4.2 (bit-message IND-CPA) and §5.2.1, “Security” (the two hybrids).
- S. Goldwasser, Y. Kalai, C. Peikert and V. Vaikuntanathan, [“Robustness of the learning with errors assumption”](https://web.eecs.umich.edu/~cpeikert/pubs/robustlwe.pdf), *Innovations in Computer Science* (2010), §3.1, proof of Theorem 4 (the additive entropy margin in the matrix leftover hash step).
- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §5, Claim 5.3 and Lemma 5.4 (security with the fixed-factor sample margin).
