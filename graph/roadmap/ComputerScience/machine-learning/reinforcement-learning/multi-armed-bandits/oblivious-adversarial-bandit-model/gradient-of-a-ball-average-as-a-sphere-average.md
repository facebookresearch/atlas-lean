# Gradient of a ball average as a sphere average

Let $d \ge 1$ and $\delta > 0$, let $B$ be a random vector distributed uniformly on the closed unit ball $\mathbb B$
of $\mathbb R^d$ (Lebesgue measure on $\mathbb B$, normalized), and let $S$ be a random vector drawn from the
[uniform distribution on the unit sphere](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)
$\mathbb S$ of $\mathbb R^d$. For every differentiable function $\ell : \mathbb R^d \to \mathbb R$, the average
$\hat \ell(x) = \mathbb E\, \ell(x + \delta B)$ over the ball of radius $\delta$ around $x$ is differentiable on
$\mathbb R^d$, and its gradient is

$$
\nabla \hat \ell(x) = \frac{d}{\delta}\, \mathbb E\big[\ell(x + \delta S)\, S\big]
\qquad \text{for every } x \in \mathbb R^d .
$$

## Depends on

- [Sphere Law](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Green's first identity](../../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Sphere Law](../../../../../Probability/high-dimensional-probability/noiseless-gaussian-regression/sphere-law.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 6.1, Lemma 6.2, p. 91, and its proof, pp. 91–92, which passes the gradient under the integral over the ball, turns the integral of the gradient over the ball into an integral over the sphere by the divergence theorem (Lemma 6.1, p. 90), and uses that the area of the unit sphere is $d$ times the volume of the unit ball. The identity printed in Lemma 6.1 lacks the factor $1/\delta$ that its proof obtains; Lemma 6.2 is stated with it.
