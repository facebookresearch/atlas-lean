# Two-point mean optimality determines the prediction derivative

Let $F:\mathbb R^2\to[0,\infty)$ be of class $C^1$, so both first partial derivatives are continuous on $\mathbb R^2$. Assume $F(x,x)=0$ for every $x\in\mathbb R$. The first argument is the observation and the second is the prediction.

Suppose that for every pair of distinct real numbers $a,b$ and every $0<p<1$, the function

$$
y\longmapsto pF(a,y)+(1-p)F(b,y)
$$

has its unique minimum over $\mathbb R$ at $pa+(1-p)b$.

There is a continuous $H:\mathbb R\to\mathbb R$ such that the partial derivative with respect to the prediction satisfies

$$
\partial_2 F(x,y)=(y-x)H(y)\qquad(x,y\in\mathbb R).
$$

## Depends on

- [Fréchet differentiability at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Partial derivative along a coordinate axis](../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Probability distributions on a finite set](../../../../../Probability/not-yet-classified/is-dist.md)
- [Expectation under a finite weight](../../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation.md)

## Proof depends on

- [Fermat's theorem at a local minimum](../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)

## Sources

- A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, [*Clustering with Bregman Divergences*](https://www.jmlr.org/papers/volume6/banerjee05b/banerjee05b.pdf), Journal of Machine Learning Research 6 (2005), Appendix B, proof of Theorem 10 (pp. 1742–1743), the two-point test leading to (28) and the factorisation (29).
- Theorem 10 credits A. Banerjee, X. Guo and H. Wang, [*On the optimality of conditional expectation as a Bregman predictor*](https://doi.org/10.1109/TIT.2005.850145), IEEE Transactions on Information Theory 51(7) (2005), §§II–III (not read; unverified).
