# Negacyclic multiplication by two forward transforms and one inverse

Let $n=2^d$ for an integer $d\ge 0$, let $p$ be prime with $2n\mid p-1$, and choose $\omega\in\mathbb F_p$ of multiplicative order $2n$. Put $r=\omega^2$. Write $a_i$ and $b_i$ for the coefficients of the degree-less-than-$n$ representatives of two elements $a,b$ of the negacyclic ring $\mathbb F_p[X]/(X^n+1)$.

Write $F_s$ for the vector returned by the length-$n$ radix-two FFT with root $s$, using positive powers of $s$ and no normalization. Twist both inputs, and multiply the two transformed vectors coordinate by coordinate:

$$
u_i=\omega^i a_i,\qquad v_i=\omega^i b_i,\qquad y_j=F_r(u)_j F_r(v)_j
\qquad(0\le i,j<n).
$$

If $\sum_{i=0}^{n-1}c_i X^i$ represents the product $ab$ in the negacyclic ring, then

$$
c_i=\omega^{-i} n^{-1} F_{r^{-1}}(y)_i,\qquad 0\le i<n,
$$

where $n^{-1}$ is taken in $\mathbb F_p$. All three transforms have length $n$; neither input is padded to length $2n$.

## Proof sketch

The odd powers of $\omega$ are the $n$ distinct roots of $X^n+1$. By the Chinese remainder theorem, evaluation at those roots identifies the quotient ring with $\mathbb F_p^n$ with coordinatewise multiplication. Thus $y$ already determines the product; the inverse transform and untwist recover its coefficients.

## Depends on

- [The negacyclic ring](../../cryptography/public-key/lattice-and-code-based-cryptography/negacyclic-ring.md)
- [Radix-two fast Fourier transform](../fast-fourier-transform/fft.md)

## Proof depends on

- [CRT packing of plaintext slots](../../cryptography/public-key/homomorphic-encryption/leveled-packed-fhe-bgv-and-bfv/crt-plaintext-slots.md)
- [Odd-root evaluation by twisting the coefficients](odd-root-evaluation-by-twisting.md)
- [Recovering coefficients from odd-root evaluations](inverse-odd-root-transform.md)
- [The radix-two FFT computes the prime-field transform](radix-two-prime-field-ntt.md)

## Sources

- V. Lyubashevsky, D. Micciancio, C. Peikert and A. Rosen, [“SWIFFT: A Modest Proposal for FFT Hashing”](https://doi.org/10.1007/978-3-540-71039-4_4), FSE 2008, §§1.1 and 2.1 (odd roots, bijective transform, and length-$n$ product evaluation).
- P. Longa and M. Naehrig, [“Speeding up the Number Theoretic Transform for Faster Ideal Lattice-Based Cryptography”](https://doi.org/10.1007/978-3-319-48965-0_8), 2016, §2.2, “Notation and background” (the full negative wrapped convolution formula, with no padding).
- Z. Liang and Y. Zhao, [“Number Theoretic Transform and Its Applications in Lattice-based Cryptosystems: A Survey”](https://arxiv.org/pdf/2211.13546v1), §3.2, Proposition 3.4; §3.3, equation (8); §5.3 (the Chinese remainder decomposition).
