# Star-hull of a function class and sub-root functions

The star-hull of a function class around zero closes it under radial shrinkage in $[0, 1]$, and a sub-root function captures the concave-like square-root growth of localized empirical complexities as a function of variance radius.

Let $\mathcal{X}$ be a set and let $\mathcal{F}$ be a nonempty set of real-valued functions $f : \mathcal{X} \to \mathbb{R}$. The **star-hull** (or **star-shaped hull**) of $\mathcal{F}$ around $0$ is

$$
\operatorname{star}(\mathcal{F}, 0) = \{\alpha f : \alpha \in [0, 1],\; f \in \mathcal{F}\}.
$$

The class $\mathcal{F}$ is **star-shaped around $0$** if $\operatorname{star}(\mathcal{F}, 0) = \mathcal{F}$; every convex class containing $0$ is star-shaped around $0$.

A function $\psi : [0, \infty) \to [0, \infty)$ is called **sub-root** if it is nonnegative, nondecreasing, and the ratio $r \mapsto \psi(r) / \sqrt{r}$ is nonincreasing on $(0, \infty)$. Equivalently, $\psi(\alpha r) \ge \sqrt{\alpha} \, \psi(r)$ for all $r > 0$ and $\alpha \in (0, 1]$, capturing the radial scaling of localized Rademacher complexities over $\operatorname{star}(\mathcal{F}, 0) \subseteq \operatorname{conv}(\mathcal{F} \cup \{0\})$.

## Depends on

- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md)

## Proof depends on

- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md)

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Definition 3.1 and Section 3. <https://doi.org/10.1214/009053605000000282>
