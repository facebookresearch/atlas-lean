# Odd-root evaluation by twisting the coefficients

Let $n$ be a power of two, $p$ a prime with $2n\mid p-1$, and $\omega\in\mathbb F_p$ an element of order $2n$. Set $r=\omega^2$, a primitive $n$-th root of unity. For a polynomial $a(X)=\sum_{i=0}^{n-1}a_iX^i$ over $\mathbb F_p$, twist its coefficients by setting $t_i=\omega^i a_i$. The length-$n$ number-theoretic transform $D_r$ of this vector gives the evaluations at the odd powers of $\omega$ in their natural order:

$$
a(\omega^{2j+1})=D_r(t)_j=\sum_{i=0}^{n-1}(\omega^i a_i) r^{ij},\qquad 0\le j<n.
$$

## Proof sketch

The two sums have the same terms: $\omega^{(2j+1)i}=\omega^i(\omega^2)^{ij}$. This is the equality used in the SWIFFT transform.

## Depends on

- [The number-theoretic transform over a prime field](prime-field-ntt.md)

## Proof depends on

None.

## Sources

- V. Lyubashevsky, D. Micciancio, C. Peikert and A. Rosen, [“SWIFFT: A Modest Proposal for FFT Hashing”](https://doi.org/10.1007/978-3-540-71039-4_4), FSE 2008, §§1.1 and 2.1 (the coefficient twist and odd-root evaluations); §3, equation (2) displays the equality for the concrete parameters. [Authors’ copy](https://web.eecs.umich.edu/~cpeikert/pubs/swifft.pdf).
- Z. Liang and Y. Zhao, [“Number Theoretic Transform and Its Applications in Lattice-based Cryptosystems: A Survey”](https://arxiv.org/pdf/2211.13546v1), §3.2, equations (3) and (5) (the general forward transform).
