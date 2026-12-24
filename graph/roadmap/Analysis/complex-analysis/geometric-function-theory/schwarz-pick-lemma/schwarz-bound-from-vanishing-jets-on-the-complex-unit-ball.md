# Higher-order Schwarz bound on the complex unit ball

Let $B=\{z\in\mathbb C^n:\|z\|_2<1\}$, and let $f$ be scalar-valued and holomorphic on a neighborhood of $\overline B$. Suppose $f(0)=0$ and $|f|\le M$ on $B$. If all complex partial derivatives $\partial^\alpha f(0)$ of total order $|\alpha|<k$ vanish, for a positive integer $k$, then

$$|f(z)|\le M\|z\|_2^k\qquad(z\in\overline B).$$

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md) and [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the metric here comes from the Euclidean norm on $\mathbb C^n$, induced by the standard Hermitian inner product. The hypothesis bounds the function on the open ball; the conclusion includes its sphere.
- [Taylor Coeff](../../several-complex-variables/rings-of-convergent-power-series/taylor-coeff.md): for $\alpha=(\alpha_1,\ldots,\alpha_n)$ the total degree is $|\alpha|=\sum_j\alpha_j$. The coefficient of $z^\alpha$ at zero is $\partial^\alpha f(0)/\alpha!$, where $\alpha!=\prod_j\alpha_j!$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic on a neighborhood of $\overline B$ means complex differentiable at every point of an open set containing $\overline B$.

## Proof depends on

- [Holomorphic maps of several complex variables are analytic](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-of-differentiable-on.md): $\mathbb C^n$ is a finite-dimensional complex normed space, $\mathbb C$ is a complex Banach space, and $f$ is complex differentiable on an open set containing $0$, so $f$ is analytic at $0$ and its Taylor expansion there applies.
- [Eventually has Sum taylor Coeff](../../several-complex-variables/rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): fix a unit vector $v$ and restrict to $h(\lambda)=f(\lambda v)$. Near zero its Taylor series is obtained by replacing $z^\alpha$ by $\lambda^{|\alpha|}v^\alpha$. Every term of degree less than $k$ vanishes. Thus $q(\lambda)=h(\lambda)/\lambda^k$ extends holomorphically at zero by the remaining power series. Away from zero the quotient is already holomorphic on a neighborhood of the closed unit disc.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md) and [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): continuity extends $|h|\le M$ to the unit circle, where $|q|=|h|$. The maximum of $|q|$ on the closed disc cannot exceed $M$: a larger maximum would be interior, forcing $q$ to be constant, in contradiction with its boundary bound. For $z\ne0$ in $\overline B$ take $v=z/\|z\|_2$ and $\lambda=\|z\|_2$. Multiplying $|q(\lambda)|\le M$ by $\lambda^k$ gives the claim; at zero it follows from $f(0)=0$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=26), v4.5 (December 9, 2026), §1.2. The bound is posed as an exercise in Exercise 1.2.12, p. 26. The radial restriction uses the local power series of Theorem 1.2.1, p. 20, and the coefficient formula of Proposition 1.2.2, p. 22. The maximum principle is Theorem 1.2.8, p. 25, applied in one variable.
