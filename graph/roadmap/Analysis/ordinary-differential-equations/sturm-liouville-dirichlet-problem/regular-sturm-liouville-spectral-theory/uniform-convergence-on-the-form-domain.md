# Uniform convergence of the Sturm–Liouville expansion on the form domain

Let $L$ be a regular separated Sturm–Liouville operator on $[a,b]$, with real normalized eigenfunctions $(u_n)_{n\ge0}$ in order of increasing eigenvalue. For every $f\in\mathcal Q(L)$, its eigenfunction series converges to $f$ uniformly on the whole closed interval:

$$
\lim_{N\to\infty}\;\sup_{a\le x\le b}
\left|f(x)-\sum_{n=0}^N\langle u_n,f\rangle_r\,u_n(x)\right|=0.
$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)
- [Spectral theorem for regular Sturm–Liouville problems](eigenfunction-basis.md)
- [Rayleigh–Ritz minimum for a regular Sturm–Liouville problem](lowest-eigenvalue-minimum.md)
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence

## Proof depends on

- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Attach the form identity (5.73), the shifted-form estimate for the Fourier coefficients of $f$ and of the kernel sections, and the endpoint estimate used for signed boundary terms (Teschl, §5.4, pp. 161–163 and Problem 5.23, p. 166).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, (5.70), p. 160, (5.74), p. 161, and Lemma 5.13, pp. 162–163.
