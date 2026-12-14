# Embedding of $H^s(\mathbb R^n)$ into $C_\infty^k(\mathbb R^n)$

Let $k\ge 0$ be an integer and let $s>k+n/2$. Every element $u$ of $H^s(\mathbb R^n)$ has a representative $v\in C_\infty^k(\mathbb R^n)$, and this embedding is continuous. There is a constant $C_{n,s}$ such that for every such $u$ and every multi-index $\alpha$ with $|\alpha|\le k$,

$$
\|\partial^\alpha v\|_\infty\le C_{n,s}\|u\|_{H^s}.
$$

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](sobolev-space-of-real-order.md)
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](weighted-fourier-realization.md)
- [The spaces $C_\infty^k(\mathbb R^n)$](derivatives-vanishing-at-infinity.md)
- [Mixed Partial](../../distributions/spaces-of-test-functions/mixed-partial.md)

## Proof depends on

- [Classical derivatives from integrable Fourier moments](classical-derivatives-from-integrable-fourier-moments.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Attach the square-integrability of $\xi\mapsto(1+|\xi|^2)^{-t/2}$ for $t>n/2$ used in the proof of Teschl, Theorem 7.14, p. 196.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.2, Theorem 7.14, (7.26), p. 196.

## Related topics

- [Sobolev embedding theorem (Morrey regime)](../sobolev-embedding-theorem/sobolev-embedding.md)
