# Polarized variation of Hodge structure

A polarized variation of Hodge structure of weight $k$ over a complex manifold $S$ consists of a local system $\mathbb{V}$ of finitely generated $\mathbb{Z}$-modules (or $\mathbb{Q}$-vector spaces), a holomorphic Hodge filtration $\mathcal{F}^\bullet$ on $\mathcal{V} = \mathbb{V} \otimes \mathcal{O}_S$ satisfying Griffiths transversality, and a flat polarization $Q$.

Let $S$ be a connected complex manifold and $k \in \mathbb{Z}$. A **variation of $\mathbb{Z}$-Hodge structure** (VHS) of weight $k$ over $S$ is a pair $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet)$ consisting of:

1. A local system $\mathbb{V}_{\mathbb{Z}}$ of finitely generated abelian groups on $S$ (whose associated holomorphic vector bundle $\mathcal{V} = \mathbb{V}_{\mathbb{Z}} \otimes_{\mathbb{Z}} \mathcal{O}_S$ carries the unique flat holomorphic connection $\nabla : \mathcal{V} \to \mathcal{V} \otimes_{\mathcal{O}_S} \Omega^1_S$ annihilating $\mathbb{V}_{\mathbb{Z}} \otimes 1$).
2. A finite decreasing filtration $\mathcal{V} = \mathcal{F}^{p_{\min}} \supseteq \cdots \supseteq \mathcal{F}^p \supseteq \mathcal{F}^{p+1} \supseteq \cdots \supseteq \mathcal{F}^{p_{\max}+1} = 0$ by holomorphic subbundles such that for every $s \in S$, the fiber $(\mathbb{V}_{\mathbb{Z}, s}, \mathcal{F}^\bullet_s)$ is a pure integral Hodge structure of weight $k$.
3. **Griffiths transversality:** for every $p \in \mathbb{Z}$,

$$\nabla(\mathcal{F}^p) \subseteq \mathcal{F}^{p-1} \otimes_{\mathcal{O}_S} \Omega^1_S.$$

A **polarization** on $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet)$ is a flat $(-1)^k$-symmetric bilinear pairing $Q : \mathbb{V}_{\mathbb{Z}} \otimes_{\mathbb{Z}} \mathbb{V}_{\mathbb{Z}} \to \mathbb{Z}_S$ (equivalently $\nabla Q = 0$) whose restriction to every fiber $s \in S$ polarizes $(\mathbb{V}_{\mathbb{Z}, s}/\mathrm{tors}, \mathcal{F}^\bullet_s)$. A **variation of $\mathbb{Q}$-Hodge structure** replaces $\mathbb{V}_{\mathbb{Z}}$ by a local system of finite-dimensional $\mathbb{Q}$-vector spaces.

## Depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)
- [Fibre monodromy and local coefficients](../../../Topology/algebraic-topology/spectral-sequences/local-coefficient-monodromy.md)
- [Polarized Period Variation](../../../Geometry/not-yet-classified/limiting-hodge-structures/polarized-period-variation.md)

## Proof depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)
- [Fibre monodromy and local coefficients](../../../Topology/algebraic-topology/spectral-sequences/local-coefficient-monodromy.md)
- [Polarized Period Variation](../../../Geometry/not-yet-classified/limiting-hodge-structures/polarized-period-variation.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §10.2.1, Definition 10.13.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §4.3, Definition 4.3.2.
- W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, [Invent. Math. 22 (1973), 211–319](https://doi.org/10.1007/BF01389674), §3, p. 221.
