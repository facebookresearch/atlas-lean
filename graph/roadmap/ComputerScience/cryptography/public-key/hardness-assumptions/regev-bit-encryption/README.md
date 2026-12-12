# Regev bit encryption

Regev encrypts a bit by adding a random subset of the public LWE samples. The bit changes only the last coordinate of that sum. The secret key cancels the linear part, so decryption sees the encoded bit plus the errors from the same subset.

## Construction and correctness

- [Regev’s subset-sum encryption scheme](scheme.md)
- [Decryption error from subset-noise tails](decryption-error.md)
- [Subset-noise tails for Regev’s Gaussian parameters](gaussian-noise.md)

Regev’s example takes a prime $q$ between $n^2$ and $2n^2$, about $(1+\varepsilon)(n+1)\log_2 q$ public samples for a fixed $\varepsilon>0$, and a discretized Gaussian of width $\alpha=1/(\sqrt n\,\log^2 n)$. The noise bound gives negligible decryption error. Security for this choice, as for the more general sample bound below, is conditional on decision LWE for the public-key distribution.

## Why the ciphertext hides the bit

- [Collision probability of binary subset-sum hashing](subset-sum-collisions.md)
- [Uniformity of binary subset sums with an entropy margin](subset-sum-uniformity.md)
- [IND-CPA security of Regev bit encryption](ind-cpa-security.md)

Decision LWE lets the security proof replace the public key with independent uniform samples. It is under this replacement key, not under a fixed honest key, that the leftover hash lemma hides the bit statistically.

## Sources

- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §5.
- C. Peikert, [“A decade of lattice cryptography”](https://doi.org/10.1561/0400000074), *Foundations and Trends in Theoretical Computer Science* 10(4), 283–424 (2016), §§2.4.2, 4.2.1 and 5.2.1.
