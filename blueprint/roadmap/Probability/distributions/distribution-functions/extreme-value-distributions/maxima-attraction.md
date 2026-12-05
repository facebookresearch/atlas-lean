# Maximum domain of attraction

Let $F$ and $H$ be cumulative distribution functions of probability measures on $\mathbb R$. Assume that $H$ is nondegenerate: it is not the CDF of a point mass. The **maximum domain of attraction** of $H$ contains $F$ exactly when there are real sequences $a_n>0$ and $b_n$, indexed by positive integers, such that, for every continuity point $x$ of $H$,

$$
\lim_{n\to\infty} F(b_n+a_nx)^n=H(x).
$$

## How to use the definition

Choose the two sequences once for the parent law, **before** choosing $x$. The power is an ordinary real power with natural exponent, not CDF composition. For IID observations with CDF $F$, it is the probability that $(M_n-b_n)/a_n\le x$. A GEV limit is continuous, so in that case the test is pointwise on all of $\mathbb R$. This definition is not an assertion that the sequences exist for every $F$.

## Depends on

- [Distribution functions](../properties-of-distribution-functions/distribution-function-properties.md)
- [Convergence in distribution at continuity points](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

None.

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.1.1, Definition 5.1](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=4)
- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 14](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=7)
