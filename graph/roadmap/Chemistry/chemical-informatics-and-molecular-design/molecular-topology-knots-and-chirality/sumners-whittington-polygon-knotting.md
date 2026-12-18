# Sumners-Whittington Theorem: Long Lattice Polygons Are Knotted

Unknotted self-avoiding polygons in the cubic lattice grow at a strictly smaller exponential rate than all self-avoiding polygons, so the probability that a uniformly random lattice ring of length $n$ is unknotted decays exponentially to zero.

Let $\mathbb{Z}^3$ be the simple cubic lattice. For an integer $n \ge 4$, a self-avoiding polygon of length $n$ is a closed lattice path with $n$ unit edges whose $n$ vertices are pairwise distinct; its image is a tame simple closed curve in $\mathbb{R}^3$. Let $p_n$ be the number of such polygons counted up to translation, and let $p_n^0$ be the number of them that are unknotted, that is, ambient isotopic in $\mathbb{R}^3$ to a round circle. Polygons exist only for even $n$, so all limits below are taken along even $n \to \infty$. By Hammersley's supermultiplicativity argument the connective constant

$$
\kappa = \lim_{n \to \infty,\ n \text{ even}} \frac{1}{n} \log p_n
$$

exists and is finite and positive.

**Theorem.** With the notation above,

$$
\kappa_0 := \limsup_{n \to \infty,\ n \text{ even}} \frac{1}{n} \log p_n^0 < \kappa .
$$

Consequently there are constants $c > 0$ and $N$ such that $p_n^0 / p_n \le e^{-c n}$ for every even $n \ge N$; in particular $p_n^0 / p_n \to 0$.

## Context

This settles, for lattice models of ring polymers, the Frisch-Wasserman-Delbruck conjecture that sufficiently long closed chains are knotted with probability tending to one. It underlies the statistical topology of cyclized DNA and synthetic macrocycles.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof combines Kesten's pattern theorem with the additivity of knotting under connected sum. First one fixes a finite lattice pattern that ties a trefoil inside a small cube and can be inserted into a polygon along a straight segment. Kesten's pattern theorem, extended from self-avoiding walks to polygons, shows that all but exponentially few polygons of length $n$ contain this pattern, so the polygons avoiding it have growth constant strictly below $\kappa$. A polygon containing the pattern is a connected sum of a trefoil with another knot type, and by Schubert's additivity of knot genus (or the unique prime decomposition) it is knotted, so every unknotted polygon avoids the pattern. Prerequisites are the existence of the connective constant via supermultiplicativity and concatenation of polygons, Kesten's pattern theorem for polygons, the tameness of lattice polygons, and the nontriviality of a connected sum with a nontrivial knot.

## Sources

- [D. W. Sumners, S. G. Whittington, Knots in self-avoiding walks, Journal of Physics A 21 (1988) 1689-1694](https://doi.org/10.1088/0305-4470/21/7/030)
- [N. Pippenger, Knots in random walks, Discrete Applied Mathematics 25 (1989) 273-278](https://doi.org/10.1016/0166-218X%2889%2990005-X)
