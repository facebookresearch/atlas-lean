# North–south dynamics and uniform convergence action on the Gromov boundary

Every infinite-order element $g$ of a word-hyperbolic group $G$ acts on $\partial G$ with north–south dynamics fixing exactly two points $g^+, g^- \in \partial G$, a non-elementary hyperbolic group acts on $\partial G$ as a uniform convergence group, and Bowditch's theorem characterizes non-elementary hyperbolic groups by uniform convergence actions on perfect compacta.

**Theorem (Gromov; Tukia; Bowditch).** Let $G$ be a word-hyperbolic group acting by homeomorphisms on its Gromov boundary $\partial G$.

1. (**Loxodromic north–south dynamics.**) Every infinite-order element $g \in G$ is loxodromic: the orbit map $n \mapsto g^n$ ($n \in \mathbb{Z}$) is a quasi-geodesic line determining two distinct fixed points $g^+ = \lim_{n \to +\infty} g^n$ and $g^- = \lim_{n \to -\infty} g^n$ in $\partial G$. No other point of $\partial G$ is fixed by $g$, and for every compact subset $K \subseteq \partial G \setminus \{g^-\}$ and open neighborhood $U$ of $g^+$, there exists $N \ge 1$ such that $g^n(K) \subseteq U$ for all $n \ge N$ (and symmetrically $g^{-n}(K') \to g^-$ for compact $K' \subseteq \partial G \setminus \{g^+\}$).
2. (**Uniform convergence action.**) When $G$ is non-elementary (neither finite nor virtually $\mathbb{Z}$, so $\partial G$ is infinite and perfect), the induced diagonal action of $G$ on the space $\Theta(\partial G)$ of ordered triples of pairwise distinct points of $\partial G$ is properly discontinuous and cocompact.
3. (**Bowditch's dynamical characterization.**) Conversely, if a group $G$ acts by homeomorphisms on a **nonempty perfect** compact metrizable space $M$ (nonempty, compact, metrizable, with no isolated points) so that the induced action on $\Theta(M)$ is properly discontinuous and cocompact, then $G$ is a non-elementary word-hyperbolic group and there exists a $G$-equivariant homeomorphism $M \cong \partial G$.

## Expansion

Separate this frontier result into:

1. **Quasi-geodesicity of cyclic orbits**: proving $n \mapsto g^n$ is a quasi-geodesic for every infinite-order element $g$ in a word-hyperbolic group (Bridson–Haefliger, Ch. III.$\Gamma$, §3).
2. **North–south dynamics on $\partial G$**: deducing fixed-point uniqueness and uniform contraction on compact subsets of $\partial G \setminus \{g^-\}$ from the Morse lemma and Gromov-product estimates.
3. **Properness and cocompactness on $\Theta(\partial G)$ (Tukia 1994)**: projecting each distinct triple $(\xi_1, \xi_2, \xi_3)$ to a bounded-diameter quasi-center in $\operatorname{Cay}(G, S)$.
4. **Bowditch's converse (Bowditch 1998, Theorem 0.1)**: constructing a locally finite hyperbolic graph from covers of $M$ by annuli on which $G$ acts geometrically.

## Depends on

- [Gromov boundary and visual metrics](gromov-boundary-and-visual-metric.md)
- [Gromov compactification and existence of visual metrics](existence-of-visual-metric-and-compactification.md)
- [Word-hyperbolic groups](../is-hyperbolic.md)
- [Every infinite word-hyperbolic group has an element of infinite order](../infinite-hyperbolic-groups-have-elements-of-infinite-order.md)
- [Centralizers of infinite-order elements in word-hyperbolic groups are virtually cyclic](../centralizers-in-hyperbolic-groups.md)

## Proof depends on

- [Gromov compactification and existence of visual metrics](existence-of-visual-metric-and-compactification.md)
- [Morse lemma (stability of quasi-geodesics)](morse-lemma-stability-of-quasi-geodesics.md)
- [Centralizers of infinite-order elements in word-hyperbolic groups are virtually cyclic](../centralizers-in-hyperbolic-groups.md)

## Sources

- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Sections 8.1–8.2.
- Pekka Tukia, *Convergence groups and Gromov's metric hyperbolic spaces*, New Zealand Journal of Mathematics 23 (1994), 157–187.
- Brian H. Bowditch, *A topological characterisation of hyperbolic groups*, Journal of the American Mathematical Society 11 (1998), 643–667, [DOI 10.1090/S0894-0347-98-00264-1](https://doi.org/10.1090/S0894-0347-98-00264-1), Theorem 0.1.
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.$\Gamma$, Section 3.
