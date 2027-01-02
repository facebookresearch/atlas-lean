# Maurer's vector-contraction inequality for Rademacher complexities

Composing a vector-valued class with Lipschitz functions of its outputs increases the Rademacher complexity by at most a factor $\sqrt{2}L$ relative to the complexity of the coordinates, extending the scalar contraction principle.

Let $\mathcal{X}$ be a set, $x_1, \dots, x_n \in \mathcal{X}$, $\mathcal{F}$ a class of functions $f : \mathcal{X} \to \ell_2$ (or $\mathbb{R}^K$), and $h_i : \ell_2 \to \mathbb{R}$, $i = 1, \dots, n$, functions that are $L$-Lipschitz for the Euclidean norm, with $L > 0$ (for $L = 0$ the left side below is $0$). Let $\varepsilon_i$ and $\varepsilon_{ik}$ be independent Rademacher variables.

**Theorem (Maurer).** If $\mathcal{F}$ is nonempty and countable, so that almost surely all the coordinate series converge simultaneously, then

$$
\mathbb{E} \sup_{f \in \mathcal{F}} \sum_{i=1}^{n} \varepsilon_i\, h_i(f(x_i)) \le \sqrt{2}\, L\, \mathbb{E} \sup_{f \in \mathcal{F}} \sum_{i=1}^{n} \sum_{k} \varepsilon_{ik}\, f_k(x_i),
$$

where $f_k(x_i)$ is the $k$-th coordinate of $f(x_i)$. For an uncountable class read both sides as suprema of the expectations over finite subclasses; measurability of the suprema alone does not make all the series converge at once. For finitely many coordinates, with offsets, see [vector contraction for Rademacher averages](../vector-contraction-for-rademacher-averages.md). In particular multiclass margin losses and multitask losses composed with linear or kernel classes inherit Rademacher bounds from their coordinate classes.

## Expansion

The proof proceeds one index $i$ at a time, conditioning on the other signs, and uses a two-point inequality: for $L$-Lipschitz $h$ and vectors $u, u'$, the difference $h(u) - h(u')$ is at most $L\|u - u'\| \le \sqrt{2}L\,\mathbb{E}\big|\sum_k \sigma_k(u_k - u'_k)\big|$ for independent fair signs $\sigma_k$, which follows from the Khintchine inequality with optimal constant $1/\sqrt{2}$ for the first absolute moment. Iterating over $i$ gives the result. A good expansion adds pages for the two-point lemma and the sharp Khintchine constant.

## Depends on

- [Empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md)
- [The contraction lemma](../../rademacher-complexity/rademacher-complexity-coord-map-le.md)

## Proof depends on

- [The contraction lemma](../../rademacher-complexity/rademacher-complexity-coord-map-le.md)

## Sources

- Andreas Maurer, *A vector-contraction inequality for Rademacher complexities*, Algorithmic Learning Theory (ALT 2016), LNCS 9925 (2016), Corollary 1 and Section 2 (vector-contraction inequality). <https://doi.org/10.1007/978-3-319-46379-7_1>
