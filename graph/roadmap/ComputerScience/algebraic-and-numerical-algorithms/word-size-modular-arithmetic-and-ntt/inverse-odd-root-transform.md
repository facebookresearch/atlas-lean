# Recovering coefficients from odd-root evaluations

Let $n$ be a power of two, let $p$ be prime with $2n\mid p-1$, and let $\omega\in\mathbb F_p$ have order $2n$. Put $r=\omega^2$. For $a(X)=\sum_{i=0}^{n-1}a_i X^i$ over $\mathbb F_p$, set $y_j=a(\omega^{2j+1})$ for $0\le j<n$. To recover the coefficient $a_i$, take the inverse length-$n$ number-theoretic transform of $y$ and untwist entry $i$:

$$
a_i=\omega^{-i}n^{-1} D_{r^{-1}}(y)_i
   =\omega^{-i}n^{-1}\sum_{j=0}^{n-1}y_j r^{-ij},\qquad 0\le i<n.
$$

Here $D_{r^{-1}}$ uses the inverse root without normalization; $n^{-1}$ is the inverse of $n$ in $\mathbb F_p$.

## Depends on

- [The number-theoretic transform over a prime field](prime-field-ntt.md)

## Proof depends on

- [Odd-root evaluation by twisting the coefficients](odd-root-evaluation-by-twisting.md)
- [Inversion of the prime-field number-theoretic transform](prime-field-ntt-inversion.md)

## Sources

- Z. Liang and Y. Zhao, [“Number Theoretic Transform and Its Applications in Lattice-based Cryptosystems: A Survey”](https://arxiv.org/pdf/2211.13546v1), §3.2, equations (4)–(6) and Proposition 3.3.
- P. Longa and M. Naehrig, [“Speeding up the Number Theoretic Transform for Faster Ideal Lattice-Based Cryptography”](https://doi.org/10.1007/978-3-319-48965-0_8), 2016, §2.2, “Notation and background” (normalized inverse transform and inverse coefficient weights). [Authors’ copy](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/06/RLWE.pdf).
