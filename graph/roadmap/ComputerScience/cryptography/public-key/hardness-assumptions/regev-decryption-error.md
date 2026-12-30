# Decryption error of Regev's cryptosystem

Consider [Regev's cryptosystem](regev-lwe-cryptosystem.md) with parameters $n$, $m$, $p$ and $\chi$, and the distance $|x|$ from $0$ of an element $x$ of $\mathbb{Z}_p$ used in its decryption. For an integer $k \ge 0$ let $\chi^{\star k}$ denote the law of a sum, computed in $\mathbb{Z}_p$, of $k$ independent samples of $\chi$, with $\chi^{\star 0}$ the point mass at $0$. Let $\delta > 0$, and suppose that for every $k \in \{0, 1, \dots, m\}$ a sample $e$ of $\chi^{\star k}$ satisfies $|e| < \lfloor p/2 \rfloor / 2$ with probability greater than $1 - \delta$. Then for each bit $\mu$, generating a key pair, encrypting $\mu$ under the public key and decrypting the ciphertext with the private key gives back $\mu$ with probability at least $1 - \delta$.

## Depends on

- [Regev's LWE public-key cryptosystem](regev-lwe-cryptosystem.md)

## Proof depends on

- [Single-bit Regev LWE decryption over a general modulus](../lattice-and-code-based-cryptography/regev-and-dual-regev-encryption/regev-single-bit-general-modulus-correctness.md)

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: Lemma 5.1 and its proof, §5, p. 32, with the distributions $\chi^{\star k}$ and the distance $|x|$ defined just before it. <https://arxiv.org/abs/2401.03703v1>
