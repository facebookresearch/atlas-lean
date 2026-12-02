# Classification of surfaces

## The closed unit disc

- [Closed unit disc in the complex plane](closed-unit-disc.md)
- [Boundary point of the unit disc at a real parameter](bdy-pt-of-real.md)

## Classification of surfaces

- [Gluing relation for the orientable normal form](orientable-rel.md)
- [Gluing relation for the non-orientable normal form](non-orientable-rel.md)
- [Classification of compact surfaces](classification-of-surfaces.md)

## Noncompact surfaces

- [Which ends carry genus?](which-ends-carry-genus.md)

## Why a closed surface in three-space is orientable

The [classification of compact surfaces](classification-of-surfaces.md) describes surfaces intrinsically. Requiring the surface to sit inside $\mathbb R^3$ rules out the nonorientable closed models. Here *closed* means compact **without boundary**, and *sit inside* means a topological embedding. An immersed surface with self-intersections does not meet the hypothesis.

Suppose a connected closed surface $S$ embeds in $\mathbb R^3$. Regard its image as a compact subset of the one-point compactification $S^3$. The image is locally contractible because it is homeomorphic to a surface; the embedding need not be smooth or locally flat. Alexander duality gives

$$
H^2(S;\mathbb Z)\ \cong\ \widetilde H_0(S^3\setminus S;\mathbb Z).
$$

The group on the right is free abelian: ordinary $H_0$ has one generator for each path component, and reduced $H_0$ removes one generator. In particular it has no element of order two.

Now suppose $S$ were nonorientable. Its [polygon model](non-orientable-rel.md) has a cell structure with one vertex, $k\ge1$ loops, and a single two-cell attached along $a_1^2\cdots a_k^2$. On integral cellular cochains the map from degree one to degree two is therefore $(m_1,\dots,m_k)\mapsto 2(m_1+\cdots+m_k)$. There are no higher cells, so $H^2(S;\mathbb Z)=\mathbb Z/2\mathbb Z$, contradicting duality. Thus $S$ is orientable. The argument applies component by component. Boundary matters: a Möbius band *does* embed in three-space.

**Reading.** Frédéric Paulin, [*Topologie, analyse et calcul différentiel*, §1.2, p. 11](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=11), points out the restriction in the course of discussing classification. For Alexander duality and the embedding obstruction see Allen Hatcher, [*Algebraic Topology*, §3.3, Corollaries 3.45–3.46 and the example following, pp. 255–256](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=264).
