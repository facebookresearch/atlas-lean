# Gaussian elimination breaks noiseless LWE and noiseless Regev encryption

Setting the LWE error distribution identically to $e \equiv 0$ over a prime modulus $q$ allows $n$ linearly independent samples to recover the secret $s \in \mathbb{Z}_q^n$ by Gaussian elimination.

Let $q$ be a prime, $n \ge 1$, and $m \ge n$. Consider noiseless LWE samples $(a_i, b_i) \in \mathbb{F}_q^n \times \mathbb{F}_q$ for $1 \le i \le m$ generated with error $e_i = 0$, so that $A s = b$ over $\mathbb{F}_q$ where $A \in \mathbb{F}_q^{m \times n}$ has rows $a_1, \dots, a_m$ and $b = (b_1, \dots, b_m)^{\mathsf T}$.

Whenever $\mathrm{rank}_{\mathbb{F}_q}(A) = n$, Gaussian elimination over $\mathbb{F}_q$ on the augmented matrix $[A \mid b]$ recovers $s \in \mathbb{F}_q^n$ uniquely.

## Proof sketch

Over the field $\mathbb{F}_q$, reduced row echelon form exists and preserves the solution set of $A x = b$. When $\mathrm{rank}(A) = n$, the kernel of $A$ is trivial, so the unique solution $s$ appears in the top $n$ entries of the augmented column after at most $n$ pivot eliminations.

## Depends on

- [Search LWE advantage](../../hardness-assumptions/lwe-search-advantage.md)
- [Decision LWE advantage](../../hardness-assumptions/lwe-advantage.md)
- [Single-bit Regev LWE decryption over a general modulus](../regev-and-dual-regev-encryption/regev-single-bit-general-modulus-correctness.md)
- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Search LWE advantage](../../hardness-assumptions/lwe-search-advantage.md)
- [Decision LWE advantage](../../hardness-assumptions/lwe-advantage.md)
- [Single-bit Regev LWE decryption over a general modulus](../regev-and-dual-regev-encryption/regev-single-bit-general-modulus-correctness.md)
- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- O. Regev, "On lattices, learning with errors, random linear codes, and cryptography", *Journal of the ACM* 56(6), 2009, Section 1 ([DOI 10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324)).
- C. Peikert, "A Decade of Lattice Cryptography", *Foundations and Trends in Theoretical Computer Science* 10(4), 2016, Section 4.2 ([DOI 10.1561/0400000074](https://doi.org/10.1561/0400000074)).
