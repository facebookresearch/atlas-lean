# The symbol test for preservation of real zeros

For a real-linear endomorphism $T$ of $\mathbb R[x]$, preservation of real-rootedness is equivalent to at least one of these three conditions:

1. The range has real dimension at most two and there are real-linear functionals $u,v$ on $\mathbb R[x]$ and polynomials $Q,R\in\mathbb R[x]$ such that $T(f)=u(f)Q+v(f)R$ for every $f$ and $Q+iR$ has no zero in the open upper half-plane.
2. The symbol $G_T(x,y)$ belongs to $\mathcal{LP}_2(\mathbb R)$.
3. The reflected symbol $G_T(-x,y)$ belongs to $\mathcal{LP}_2(\mathbb R)$.

The symbol uses $(-1)^nT(x^n)/n!$ as the coefficient of $y^n$. There is no bound on input degree.

## Depends on

- [Preservation of real zeros by a linear operator](preserving-real-zeros.md)
- [The transcendental symbol of a polynomial operator](transcendental-symbol.md)
- [Laguerre–Pólya classes of entire functions](laguerre-polya-classes.md)
- [Stable polynomials](../../stable-polynomials/is-stable.md)
- [Linear map](../../../modules/linear-map.md)

## Proof depends on

- [The Hermite–Biehler test for proper position](hermite-biehler-for-proper-position.md), to orient the interlacing pair in the first alternative.
- [Real-linear maps preserving real stability](../../stable-polynomials/algebraic-symbols-for-stability-preservers/real-stability-by-algebraic-symbols.md), for the bounded-degree step in one variable.
- [Cauchy's estimate for derivatives](../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-estimate-for-derivatives.md), for convergence of the coefficients.

## Expansion

Separate the passage from bounded degrees to a single sign in Corollary 1 from the falling-factorial tests of Theorem 12. Include the normal-family bounds and the real-coefficient case. Match the two reflection conventions by simultaneous negation of both variables for real stable approximants.

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), Theorem 2.1, p. 3, for this orientation of the reflection and the low-rank condition. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
- Julius Borcea and Petter Brändén, [*Pólya–Schur master theorems for circular domains and their boundaries*](https://arxiv.org/pdf/math/0607416v6), arXiv:math/0607416v6 (27 July 2008), Corollary 1 and Theorem 5, p. 6, with interlacing and reflection in the second variable; §3.2, pp. 14–16, for the transcendental test. The [arXiv listing](https://arxiv.org/abs/math/0607416v6) (read 19 December 2026) identifies this as the final version accepted for *Annals of Mathematics* and gives the journal reference. Journal edition: [*Annals of Mathematics* **170** (2009), no. 1, 465–492](https://doi.org/10.4007/annals.2009.170.465) (not read; unverified).
