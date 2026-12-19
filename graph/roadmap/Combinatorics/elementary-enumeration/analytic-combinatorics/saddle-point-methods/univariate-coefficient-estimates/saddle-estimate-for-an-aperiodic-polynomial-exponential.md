# Saddle-point estimate for the exponential of an aperiodic nonnegative polynomial

Let $m\ge 1$ be an integer and $P(z)=\sum_{j=1}^{m}p_j z^j$, where the $p_j$
are nonnegative real numbers. Assume $\{j:1\le j\le m,\ p_j>0\}$ is nonempty
and has greatest common divisor $1$.

For each integer $n\ge 1$, let $r_n$ be the unique positive solution of
$r_nP'(r_n)=n$ and set $\lambda_n=r_nP'(r_n)+r_n^2P''(r_n)$.
The Taylor coefficient of degree $n$ at the origin satisfies

$$
[z^n]\exp(P(z))\sim\frac{\exp(P(r_n))}{r_n^n\sqrt{2\pi\lambda_n}}
\qquad(n\to\infty).
$$

## Depends on

- [Hayman auxiliary function $A$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-a.md)
- [Hayman auxiliary function $B$](../../../../../Analysis/complex-analysis/entire-functions/hayman-admissibility/hayman-auxiliary-b.md)

## Proof depends on

- [Eventual positivity of the exponential of a series with gcd-one support](eventual-positivity-of-a-series-exponential.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Weierstrass M-test for uniform convergence](../../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Cauchy power series on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Admissibility of a polynomial exponential with eventually positive coefficients](eventual-positivity-and-admissibility.md)
- [Coefficient asymptotic for an admissible entire function](entire-hayman-coefficient-estimate.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §VIII.5.1, Corollary VIII.2, pp. 568–569 for the hypotheses, saddle equation and estimate; equations (47)–(48), p. 564 for the auxiliary functions; Theorem VIII.5(iii), p. 568 and Theorem VIII.4, pp. 565–566 for the admissibility and coefficient steps.
- Stanley Burris and Karen Yeats, [*Sufficient Conditions for Labelled 0–1 Laws*](https://dmtcs.episciences.org/430/pdf), Discrete Mathematics and Theoretical Computer Science 10(1) (2008), 147–156, §2, Proposition 1, pp. 147–148 for the unique positive saddle and the expanded expression for $\lambda_n$, with the degree taken to be the largest index having positive coefficient.
