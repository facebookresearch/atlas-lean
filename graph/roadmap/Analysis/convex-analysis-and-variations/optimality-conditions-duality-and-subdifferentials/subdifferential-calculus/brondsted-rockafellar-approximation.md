# Brøndsted–Rockafellar approximation of ε-subgradients

Let $X$ be a real Banach space and let $f : X \to (-\infty, \infty]$ be convex, lower semicontinuous and proper (not identically $+\infty$). Let $\varepsilon > 0$, let $f(x) < \infty$ and let $x^* \in \partial_\varepsilon f(x)$ be an ε-subgradient of $f$ at $x$. Then for every $\lambda > 0$ there are $\bar x \in X$ and $\bar x^* \in X^*$ with

$$\|\bar x - x\| \le \lambda, \qquad \|\bar x^* - x^*\| \le \varepsilon / \lambda, \qquad \bar x^* \in \partial f(\bar x).$$

So every approximate subgradient is close to an exact subgradient at a nearby point, with the trade-off between the two distances set by $\lambda$; taking $\lambda = \sqrt{\varepsilon}$ makes both at most $\sqrt{\varepsilon}$. The proof orders the domain by $y \prec z$ when

$$
(\varepsilon/\lambda)\|y - z\| \le [f(y) - \langle y, x^* \rangle] - [f(z) - \langle z, x^* \rangle],
$$

takes a maximal chain above $x$ by Zorn's lemma, uses completeness and lower semicontinuity to find its limit $\bar x$, and separates in $X \times \mathbb{R}$ the supergraph of $y \mapsto f(\bar x + y) - f(\bar x) - \langle y, x^* \rangle$ from the open cone $\{(y, \mu) : \mu < -(\varepsilon/\lambda)\|y\|\}$.

## Depends on

- [ε-subdifferential of a convex function](epsilon-subdifferential.md)
- [Subdifferential of a convex function](convex-subdifferential.md)

## Proof depends on

- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Sources

- A. Brøndsted and R. T. Rockafellar, "On the subdifferentiability of convex functions", *Proceedings of the American Mathematical Society* 16(4) (1965), 605–611, <https://doi.org/10.1090/S0002-9939-1965-0178103-8>: Section 3, the Lemma and its proof, (3.2)–(3.4) (pp. 608–609). Read in the published offprint.
