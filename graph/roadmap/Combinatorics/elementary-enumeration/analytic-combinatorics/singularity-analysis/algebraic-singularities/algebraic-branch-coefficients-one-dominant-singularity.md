# Coefficient expansion of an algebraic branch with one dominant singularity

Let $f$ be holomorphic near $0$ and satisfy $P(z,f(z))=0$ there for a nonzero polynomial $P\in\mathbb C[z,y]$, so that $f$ is an [algebraic holomorphic germ](algebraic-holomorphic-germ.md). Write $f_n=[z^n]f(z)$ for its [Taylor coefficients](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md) at $0$, and suppose that the Taylor series has radius of convergence $\rho$ with $0<\rho<\infty$ and exactly one [dominant singularity](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md) $\xi$ on $|z|=\rho$. Let $m$ be the branching type of $f$ at $\xi$, the denominator of the exponents in its [convergent Puiseux expansion](newton-puiseux-expansion-at-an-algebraic-singularity.md) there: $m=1$ if $\xi$ is a pole and $m\ge2$ otherwise.

**Theorem.** If $\xi$ is not a pole, there are an integer $k_0$ and complex numbers $d_k$ for $k\ge k_0$ such that the rescaled coefficients have the complete asymptotic expansion

$$
\xi^n f_n\sim\sum_{k\ge k_0}d_k\,n^{-1-k/m}\qquad(n\longrightarrow\infty),
$$

that is, for every integer $K\ge k_0$,

$$
\xi^n f_n=\sum_{k=k_0}^{K}d_k\,n^{-1-k/m}+o\bigl(n^{-1-K/m}\bigr)\qquad(n\longrightarrow\infty).
$$

If $\xi$ is a pole, the same holds with $m=1$ and $k_0<0$, and the expansion terminates in exponential–polynomial form: $d_k=0$ for every $k\ge0$, so that $\xi^n f_n=\sum_{k=k_0}^{-1}d_k\,n^{-1-k}+o\bigl(n^{-1-K}\bigr)$ for every integer $K\ge0$.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)
- [Dominant singularities of a Taylor series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/dominant-singularity.md)
- [Newton–Puiseux expansion at an algebraic singularity](newton-puiseux-expansion-at-an-algebraic-singularity.md)

## Proof depends on

- [Delta-continuation of an algebraic branch at its dominant singularities](algebraic-branch-delta-continuation.md)
- [Transfer of an expansion at one singularity](../transfer-theorems/transfer-in-delta-domains/single-singularity-transfer.md)
- [Coefficient expansion of an algebraic power](../transfer-theorems/algebraic-power-coefficients.md)
- [Binomial series for $(1-z)^{-a}$](../../../../../Analysis/sequences-and-series/power-series/binomial-series-for-one-minus-z-to-minus-a.md)

## Proof outline

By the Delta-continuation of algebraic branches, $f$ continues to a Delta domain at $\xi$ and has its convergent Puiseux expansion there; these expansions "are of the exact type required by singularity analysis" (proof of Theorem VII.8). Truncating the expansion after the term of index $K$ leaves a finite combination of the powers $(1-z/\xi)^{k/m}$ with a remainder that is $O\bigl(|1-z/\xi|^{(K+1)/m}\bigr)$ as $z\to\xi$ in the Delta domain. Transfer at one singularity turns this into $\xi^n f_n$, given by the exact coefficients of the truncated sum, plus $O\bigl(n^{-1-(K+1)/m}\bigr)$. The exact coefficients of $(1-w)^{k/m}$ are binomial coefficients: they vanish for large $n$ when $k/m$ is a nonnegative integer, are polynomials in $n$ when $k/m$ is a negative integer, as at a pole, and otherwise have the expansion on the scale $n^{-1-k/m-j}$ of the algebraic power coefficients. Collecting terms of equal order gives the expansion.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: §VII.7, Definition VII.6, (76), printed p. 494; Theorem VII.7 and footnote 13, printed p. 498; §VII.7.2, opening paragraph, printed p. 500; Theorem VII.8, (82), and its proof, printed p. 501.
- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: Theorem VI.4, printed p. 393, for the transfer invoked in the proof of Theorem VII.8; [authors’ errata](https://ac.cs.princeton.edu/errata/), p. 393, for the normalising substitution in the proof of Theorem VI.4.
