# Polar-coordinate and angular measure characterization of multivariate regular variation

A random vector $X$ in $\mathbb{R}^d$ is multivariate regularly varying with index $\alpha > 0$ if and only if its radial norm $\|X\|$ has a regularly varying tail and its direction $X / \|X\|$ conditioned on $\|X\| > t$ converges weakly to an angular probability measure $H$ on the unit sphere $\mathbb{S}^{d-1}$.

Let $d \ge 1$, fix a norm $\|\cdot\|$ on $\mathbb{R}^d$, let $\mathbb{S}^{d-1} = \{s \in \mathbb{R}^d : \|s\| = 1\}$ be the unit sphere, and let $T : \mathbb{R}^d \setminus \{0\} \to (0, \infty) \times \mathbb{S}^{d-1}$ be the polar-coordinate homeomorphism $T(x) = (\|x\|, x / \|x\|)$. Let $\nu_\alpha$ denote the Pareto radial measure on $(0, \infty)$ determined by $\nu_\alpha((r, \infty)) = r^{-\alpha}$ for $r > 0$. Then the following statements are equivalent for an $\mathbb{R}^d$-valued random vector $X$ and $\alpha > 0$:

1. $X$ is multivariate regularly varying on $[-\infty, \infty]^d \setminus \{0\}$ with tail index $\alpha$ and normalized exponent measure $\nu$ satisfying $\nu(\{x : \|x\| > 1\}) = 1$.
2. There exists a Borel probability measure $H$ on $\mathbb{S}^{d-1}$ (called the **angular** or **spectral measure**) such that $\mathbb{P}(\|X\| > t) > 0$ for all $t > 0$ and, for every $r > 0$ and every Borel set $B \subseteq \mathbb{S}^{d-1}$ with $H(\partial B) = 0$,

$$
\lim_{t \to \infty} \frac{\mathbb{P}(\|X\| > t r,\, X / \|X\| \in B)}{\mathbb{P}(\|X\| > t)} = r^{-\alpha}\, H(B).
$$

3. The pushforward of the exponent measure under polar coordinates factorizes as the product measure $\nu \circ T^{-1} = \nu_\alpha \otimes H$, that is,

$$
(\nu \circ T^{-1})\bigl((r, \infty) \times B\bigr) = \nu_\alpha\bigl((r, \infty)\bigr)\, H(B) = r^{-\alpha}\, H(B)
$$

for all $r > 0$ and Borel sets $B \subseteq \mathbb{S}^{d-1}$.

Under these equivalent conditions, $\|X\|$ and $X / \|X\|$ are asymptotically independent in the extreme radial region, and changing to an equivalent norm replaces $H$ by a transformed angular measure on the new unit sphere while preserving the index $\alpha$.

## Depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Regularly varying function](../regular-variation/is-regularly-varying.md)

## Proof depends on

- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)
- [Regularly varying function](../regular-variation/is-regularly-varying.md)
- [Generalized inverse of a regularly varying function](../regular-variation/regularly-varying-generalized-inverse.md)

## Sources

- S. I. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007), [DOI:10.1007/978-0-387-45024-7](https://doi.org/10.1007/978-0-387-45024-7), Chapter 6, Theorem 6.1 (pp. 173–176).
- L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer (2006), [DOI:10.1007/0-387-34471-3](https://doi.org/10.1007/0-387-34471-3), Chapter 6, Section 6.1.3.
