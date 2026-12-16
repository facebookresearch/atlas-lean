# Pringsheim's theorem for nonnegative Taylor coefficients

Suppose $a_n\ge 0$ for every $n\ge 0$ and $F(z)=\sum_{n\ge 0}a_nz^n$ has radius of convergence $r\in(0,\infty)$. Then the point $z=r$ is a dominant singularity of $F$.



## Expansion

Use Taylor change of centre at a positive point $x<r$ close enough to $r$ that the new series converges at a real point $x+y>r$ in the supposed continuation. The change-of-centre input identifies the coefficient of order $m$ as $\sum_{n\ge m}\binom{n}{m}a_nx^{n-m}$. Match this local series to the one given by Cauchy's formula on the continuation disc. Put zero terms off the triangle $m\le n$ and exchange the two sums using the root theorem [`tsum_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Order.lean#L371) at $\mathbb R_{\ge 0}\cup\{+\infty\}$. Summing over $m$ first gives $a_n(x+y)^n$ by the finite binomial theorem. The finite value comes from the translated series, not from any assumed convergence of the original series at $x+y>r$. For the Taylor input, reuse the scalar specializations of [`FormalMultilinearSeries.hasFPowerSeriesOnBall_changeOrigin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L266) and [`FormalMultilinearSeries.changeOrigin_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ChangeOrigin.lean#L272); the latter is used on an interior neighbourhood to identify the translated series, not to justify evaluation beyond $r$. Record these two inputs in the graph before treating the proof prerequisites as complete.

## Depends on

- [Dominant singularities of a Taylor series](dominant-singularity.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.3.1, Theorem IV.6 and its proof in Note IV.13, pp. 240–242](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [author errata, p. 242, lines 8 and 11](https://ac.cs.princeton.edu/errata): the exponent in the re-centred sum is $n-m$.
