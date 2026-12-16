# Coefficient expansions of an algebraic branch with several dominant singularities

Let $f$ be holomorphic near $0$ and satisfy $P(z,f(z))=0$ there for a nonzero polynomial $P\in\mathbb C[z,y]$, so that $f$ is an [algebraic holomorphic germ](algebraic-holomorphic-germ.md). Write $f_n=[z^n]f(z)$ for its [Taylor coefficients](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md) at $0$, and suppose that the Taylor series has radius of convergence $\rho$ with $0<\rho<\infty$. Let $\xi_1,\ldots,\xi_r$ be the distinct [dominant singularities](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md) of $f$ on $|z|=\rho$, and suppose $r\ge2$. Let $m_j$ be the branching type of $f$ at $\xi_j$, the denominator of the exponents in its [convergent Puiseux expansion](newton-puiseux-expansion-at-an-algebraic-singularity.md) there: $m_j=1$ if $\xi_j$ is a pole and $m_j\ge2$ otherwise.

**Theorem.** There are $\varepsilon>0$ and sequences $u_1(n),\ldots,u_r(n)$, one for each dominant singularity, such that

$$
f_n=\sum_{j=1}^r\xi_j^{-n}u_j(n)+O\bigl((\rho+\varepsilon)^{-n}\bigr)\qquad(n\longrightarrow\infty),
$$

and each $u_j(n)$ has a complete asymptotic expansion

$$
u_j(n)\sim\sum_{k\ge k_j}d_{j,k}\,n^{-1-k/m_j}\qquad(n\longrightarrow\infty)
$$

for an integer $k_j$ and complex numbers $d_{j,k}$: for every integer $K\ge k_j$, $u_j(n)=\sum_{k=k_j}^{K}d_{j,k}\,n^{-1-k/m_j}+o\bigl(n^{-1-K/m_j}\bigr)$. For each $j$, either $m_j\ge2$, or $m_j=1$ and $k_j<0$.

## Remarks

The source's claims beyond the statement above. "In the case of multiple singularities, partial cancellations may occur in some of the dominant terms of (83)" (§VII.7.2, after Theorem VII.8, p. 501). "Fortunately, such delicate arithmetic situations tend not to arise in combinatorial situations." (Ibid.)

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [Dominant singularities of a Taylor series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md)
- [Newton–Puiseux expansion at an algebraic singularity](newton-puiseux-expansion-at-an-algebraic-singularity.md)

## Proof depends on

- [Delta-continuation of an algebraic branch at its dominant singularities](algebraic-branch-delta-continuation.md)
- [Transfer of expansions at several dominant singularities](../transfer-theorems/transfer-in-delta-domains/multiple-singularity-transfer.md)
- [Coefficient expansion of an algebraic power](../transfer-theorems/algebraic-power-coefficients.md)
- [Binomial series for $(1-z)^{-a}$](../../../../../Analysis/sequences-and-series/power-series/binomial-series-for-one-minus-z-to-minus-a.md)

## Proof outline

By the Delta-continuation of algebraic branches, $f$ continues to an indented disc at $\xi_1,\ldots,\xi_r$ and has a convergent Puiseux expansion at each $\xi_j$. "For multiple singularities, Theorem VI.5 (p. 398) based on composite contours is to be used: in that case each $\phi^{(j)}(n)$ is the contribution obtained by transfer of the corresponding local singular element" (proof of Theorem VII.8). The contribution $u_j(n)$ of $\xi_j$ is expanded as in the case of one dominant singularity, through the binomial coefficients of the powers $(1-w)^{k/m_j}$ and the algebraic power coefficients.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: §VII.7, Definition VII.6, (76), printed p. 494; Theorem VII.7 and footnote 13, printed p. 498; §VII.7.2, opening paragraph, printed p. 500; Theorem VII.8, (83), its proof and the cancellation example after it, printed p. 501.
- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: Theorem VI.5, printed pp. 398–399, for the transfer at several singularities invoked in the proof of Theorem VII.8.
