# Gaussian elimination breaks noiseless LWE and noiseless Regev encryption

Setting the LWE error distribution identically to $e \equiv 0$ over a prime modulus $q$ allows $n$ linearly independent samples to recover the secret $s \in \mathbb{Z}_q^n$ by Gaussian elimination.

Let $q$ be a prime, $n \ge 1$, and $m \ge n$. Consider noiseless LWE samples $(a_i, b_i) \in \mathbb{F}_q^n \times \mathbb{F}_q$ for $1 \le i \le m$ generated with error $e_i = 0$, so that $A s = b$ over $\mathbb{F}_q$ where $A \in \mathbb{F}_q^{m \times n}$ has rows $a_1, \dots, a_m$ and $b = (b_1, \dots, b_m)^{\mathsf T}$.

Whenever $\mathrm{rank}_{\mathbb{F}_q}(A) = n$, Gaussian elimination over $\mathbb{F}_q$ on the augmented matrix $[A \mid b]$ recovers $s \in \mathbb{F}_q^n$ uniquely.

## Proof sketch

Over the field $\mathbb{F}_q$, reduced row echelon form exists and preserves the solution set of $A x = b$. When $\mathrm{rank}(A) = n$, the kernel of $A$ is trivial, so the unique solution $s$ appears in the top $n$ entries of the augmented column after at most $n$ pivot eliminations costing $O(m n)$ operations each. Counting full-rank $m \times n$ matrices column by column gives $\prod_{i=0}^{n-1} (q^m - q^i)$ choices out of $q^{mn}$, and Bernoulli's inequality yields $\prod_{i=0}^{n-1}(1 - q^{i-m}) \ge 1 - n q^{n-m-1}$. With $s$ recovered from the public key, any noiseless Regev ciphertext $(u, v)$ with $u = r^{\mathsf T} A$ and $v = r^{\mathsf T} b + m_b \lfloor q/2 \rfloor \bmod q$ satisfies $v - \langle u, s \rangle \equiv m_b \lfloor q/2 \rfloor \pmod q$, revealing $m_b$ with certainty.

## Expansion

Derived here, not stated in the cited sources:

1. Whenever $\mathrm{rank}_{\mathbb{F}_q}(A) = n$, Gaussian elimination over $\mathbb{F}_q$ reduces the augmented matrix $[A \mid b]$ to reduced row echelon form $[I_n \mid s]$ (with $m - n$ zero rows below) in $O(m n^2)$ field operations, recovering $s \in \mathbb{F}_q^n$ uniquely with probability $1$.
2. For a uniformly random $A \in \mathbb{F}_q^{m \times n}$, the exact full-rank probability is

$$
\Pr_{A}[\mathrm{rank}_{\mathbb{F}_q}(A) = n] = \prod_{i=0}^{n-1} (1 - q^{i - m}) \ge 1 - n q^{n - m - 1}.
$$

Consequently, noiseless search-LWE is solved in polynomial time with probability at least $1 - n q^{n - m - 1}$, and noiseless Regev encryption (whose public key $(A, b = A s)$ has $m \ge n$ samples) is broken in the IND-CPA game with distinguishing advantage at least $1 - n q^{n - m - 1}$ by recovering $s$ from the public key and decrypting the challenge ciphertext directly.

**Worked hypothesis-removal check ($q = 17$, $n = 2$).** With $s = (3, 5)$ and $e \equiv 0$ over $\mathbb{F}_{17}$, two linearly independent samples $a_1 = (4, 7)$, $b_1 = 47 \equiv 13 \pmod{17}$ and $a_2 = (1, 2)$, $b_2 = 13 \pmod{17}$ have $\det A = 4 \cdot 2 - 7 \cdot 1 = 1 \not\equiv 0 \pmod{17}$. Row reduction on $[A \mid b]$ swaps the rows to $[[1, 2 \mid 13], [4, 7 \mid 13]]$, subtracts $4 R_1$ from $R_2$ to obtain $[0, 16 \mid 12] \equiv [0, -1 \mid 12]$, negates $R_2$ to $[0, 1 \mid 5]$, and subtracts $2 R_2$ from $R_1$ to obtain $[1, 0 \mid 3]$, uniquely recovering $s = (3, 5)$.

## Depends on

- [Search LWE advantage](../../hardness-assumptions/lwe-search-advantage.md)
- [Decision LWE advantage](../../hardness-assumptions/lwe-advantage.md)
- [Single-bit Regev LWE decryption over a general modulus](../regev-and-dual-regev-encryption/regev-single-bit-general-modulus-correctness.md)
- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Search LWE advantage](../../hardness-assumptions/lwe-search-advantage.md)
- [Decision LWE advantage](../../hardness-assumptions/lwe-advantage.md)
- [Single-bit Regev LWE decryption over a general modulus](../regev-and-dual-regev-encryption/regev-single-bit-general-modulus-correctness.md)
- [Existence of the reduced row echelon form](../../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- O. Regev, "On lattices, learning with errors, random linear codes, and cryptography", *Journal of the ACM* 56(6), 2009, Section 1 ([DOI 10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324)).
- C. Peikert, "A Decade of Lattice Cryptography", *Foundations and Trends in Theoretical Computer Science* 10(4), 2016, Section 4.2 ([DOI 10.1561/0400000074](https://doi.org/10.1561/0400000074)).
