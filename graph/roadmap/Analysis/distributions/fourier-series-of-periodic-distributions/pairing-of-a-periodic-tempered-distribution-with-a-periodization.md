# Pairing of a periodic tempered distribution with a periodization

Let $L>0$ and let $\chi$ be a smooth function with compact support and $\sum_{k\in\mathbb Z}\chi(x-kL)=1$ for all $x$, as on the page on [such cutoffs](cutoff-whose-translates-sum-to-one.md). For $\varphi\in\mathcal S(\mathbb R)$ let $P\varphi(x)=\sum_{k\in\mathbb Z}\varphi(x+kL)$.

1. The series for $P\varphi$ converges absolutely, and uniformly on every bounded interval. The function $P\varphi$ is smooth and $L$-periodic, and $(P\varphi)^{(j)}=P(\varphi^{(j)})$ for all $j\ge0$.
2. Let $T$ be a tempered distribution on $\mathbb R$ with $\langle T,\varphi(\cdot+L)\rangle=\langle T,\varphi\rangle$ for all $\varphi\in\mathcal S(\mathbb R)$. Then $\langle T,\varphi\rangle=\langle T,\chi\,P\varphi\rangle$ for all $\varphi\in\mathcal S(\mathbb R)$.
3. For every tempered distribution $T$ on $\mathbb R$ there are $C>0$ and an integer $d\ge0$ such that for all smooth $L$-periodic $f\colon\mathbb R\to\mathbb C$

    $$
    |\langle T,\chi f\rangle|\le C\sum_{j=0}^d\sup_{x\in\mathbb R}|f^{(j)}(x)| .
    $$

    In particular $\langle T,\chi f_N\rangle\to\langle T,\chi f\rangle$ if $f_N$ and $f$ are smooth and $L$-periodic and $f_N^{(j)}\to f^{(j)}$ uniformly for every $j$.

## Depends on

- [Schwartz functions and their seminorm topology](../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [A smooth cutoff whose translates sum to one](cutoff-whose-translates-sum-to-one.md)

## Proof depends on

- [A summable bound on the derivatives](../../calculus-in-normed-spaces/smooth-maps/termwise-differentiation-of-series/a-summable-bound-on-the-derivatives.md), for item 1
- [Summing translates gives a periodic function](../../../Topology/function-spaces/periodization-of-continuous-functions/summing-translates-gives-a-periodic-function.md), for item 1
- [Convergence of the shifted $p$-series](../../sequences-and-series/convergence/shifted-p-series.md), with exponent $2$, for the bounds of the translates in item 1
- A continuous linear functional on the Schwartz space is bounded by finitely many seminorms (Mathlib, `Seminorm.bound_of_continuous` with `schwartz_withSeminorms`), for item 3

## Expansion

Compare the statement with the reconstruction of a periodic distribution in the cited book.

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, Chapter 11, §11.11, p. 320, after (11.46) (not read; unverified): background, for the Fourier series of a periodic tempered distribution.

The statement in this form and its proof are derived here.
