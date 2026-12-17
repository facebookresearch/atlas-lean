# Separating equilibrium of the matching contest

In the [matching contest](matching-contests-with-costly-signals.md) with $n = k \ge 2$, write $f_{(i,m)}$ for the density of the $i$-th lowest of $m$ independent draws from $F$, with $f_{(0,m)} = 0$, and $g_{(i,m)}$ likewise for $G$. Write $\mathbb E X_{(i,n)}$ and $\mathbb E Y_{(i,n)}$ for the expected $i$-th lowest of $n$ draws from $F$ and from $G$. Let

$$\beta(x) = \int_0^x s \Big[\sum_{i=1}^{n-1} \big(f_{(i-1,n-1)}(s) - f_{(i,n-1)}(s)\big)\, \mathbb E Y_{(i,n)}\Big]\, ds + \int_0^x s\, f_{(n-1,n-1)}(s)\, \mathbb E Y_{(n,n)}\, ds,$$

and let $\gamma$ be $\beta$ with the roles of men and women exchanged,

$$\gamma(y) = \int_0^y s \Big[\sum_{i=1}^{n-1} \big(g_{(i-1,n-1)}(s) - g_{(i,n-1)}(s)\big)\, \mathbb E X_{(i,n)}\Big]\, ds + \int_0^y s\, g_{(n-1,n-1)}(s)\, \mathbb E X_{(n,n)}\, ds.$$

Then $\beta$ and $\gamma$ are strictly increasing, and the profile in which every man signals $\beta(x)$ and every woman signals $\gamma(y)$ is a symmetric strictly separating equilibrium of the matching contest.

The source states this for $n \ge k$, with the women's function given as the analogously derived one; this page states the case $n = k$, in which the two sides enter symmetrically and $\gamma$ is $\beta$ with the roles of the sides exchanged. The page assumes $n \ge 2$.

## Depends on

- [Matching contests with costly signals](matching-contests-with-costly-signals.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule for derivatives of functions of one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- Heidrun C. Hoppe, Benny Moldovanu and Aner Sela, "The theory of assortative matching based on costly signals", Review of Economic Studies 76 (2009), 253–281, Proposition 1 and equation (1) (Section 3.1), and its proof (Appendix B). <https://doi.org/10.1111/j.1467-937X.2008.00517.x>
