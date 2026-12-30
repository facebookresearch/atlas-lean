# Extreme points of the mean-preserving spreads of a function

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous, with its set of [mean-preserving spreads](mean-preserving-spreads.md) $\mathrm{MPS}(f)$. Then:

1. $g$ is an extreme point of $\mathrm{MPS}(f)$ if and only if there is a collection of disjoint intervals $[\underline x_i, \bar x_i)$, $i \in I$, such that for almost every $x \in [0, 1]$, $g(x) = f(x)$ if $x \notin \bigcup_{i \in I} [\underline x_i, \bar x_i)$ and

    $$
    g(x) = \frac{1}{\bar x_i - \underline x_i}\int_{\underline x_i}^{\bar x_i} f(s)\, ds
    $$

    if $x \in [\underline x_i, \bar x_i)$;

2. every extreme point of $\mathrm{MPS}(f)$ is exposed: for each extreme point $g$ some continuous linear functional on $L^1$ attains its maximum over $\mathrm{MPS}(f)$ only at $g$.

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving spreads of a non-decreasing function](mean-preserving-spreads.md)

## Proof depends on

None.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 2, Theorem 1 and Corollary 1, with proofs in the Appendix (Lemma A.1 and the following lemmas).
