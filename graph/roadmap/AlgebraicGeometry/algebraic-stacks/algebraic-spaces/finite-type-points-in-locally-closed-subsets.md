# Finite-type points in locally closed subsets

Let $S$ be a scheme, and write $S_{\mathrm{ft\text{-}pts}}$ for the set of its finite-type points.

For every locally closed subset $T \subset S$,

$$
T \ne \emptyset \;\Longrightarrow\; T \cap S_{\mathrm{ft\text{-}pts}} \ne \emptyset.
$$

For every [closed](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) subset $T \subset S$, the subset $T \cap S_{\mathrm{ft\text{-}pts}}$ is dense in $T$.

## Expansion

- Define a point $s$ of a scheme $S$ to be a finite type point when the canonical morphism $\operatorname{Spec}(\kappa(s))\to S$ is of finite type (The Stacks Project, Morphisms, Definition 02J1).
- Define a subset $E$ of a [topological space](../../../Topology/topological-spaces/topological-space.md) $X$ to be locally closed when $E$ is the intersection of an open subset and a closed subset of $X$ (The Stacks Project, Topology, Section 5.3).
- Define a scheme $X$ to be reduced when every local ring $\mathcal O_{X,x}$ is reduced (The Stacks Project, Schemes, Definition 01J0).
- Define a morphism of schemes $f:X\to Y$ to be an immersion when it factors as $j\circ i$ with $i$ a closed immersion and $j$ an [open immersion](../../../Geometry/ringed-spaces/open-immersions/open-immersions-of-presheafed-spaces/open-immersion.md) (The Stacks Project, Schemes, Definition 01IO).
- Define a morphism of schemes $f:X\to S$ to be locally of finite type when every $x\in X$ has an affine open neighbourhood $\operatorname{Spec}(A)\subset X$ mapping into an affine open $\operatorname{Spec}(R)\subset S$ such that the induced ring map $R\to A$ is of finite type (The Stacks Project, Morphisms, Definition 01T1).
- Prove that every closed subset of a scheme is the underlying set of a unique reduced closed subscheme (The Stacks project authors, 2026, Tag 01J3).
- Prove that every immersion of schemes is locally of finite type (The Stacks project authors, 2026, Tag 01T5).
- Prove that a morphism of schemes locally of finite type maps finite-type points to finite-type points (The Stacks project authors, 2026, Tag 02J3).
- Prove that the finite-type points of a scheme $S$ are exactly the points that are closed in some affine open subscheme of $S$ (The Stacks project authors, 2026, Tag 02J2).

## Depends on

- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [An open immersion of presheafed spaces](../../../Geometry/ringed-spaces/open-immersions/open-immersions-of-presheafed-spaces/open-immersion.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Morphisms, Lemma ([Tag 02J4](https://stacks.math.columbia.edu/tag/02J4)).
