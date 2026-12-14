# Morphisms formally smooth on objects

Let $S$ be a scheme and let $p \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. For an object over a scheme $U'$ and a morphism $U \to U'$, the notation $|_U$ denotes pullback to $U$.

A **first-order thickening** $U \subset U'$ means that $U$ is a closed subscheme of $U'$ whose defining quasi-coherent ideal sheaf $\mathcal{I} \subset \mathcal{O}_{U'}$ satisfies $\mathcal{I}^2=0$.

The morphism $p$ is **formally smooth on objects** if, for every first-order thickening $U \subset U'$ of affine schemes over $S$, every object $y'$ of $\mathcal{Y}$ over $U'$, every object $x$ of $\mathcal{X}$ over $U$, and every isomorphism $\gamma \colon p(x) \to y'|_U$, there exist an object $x'$ of $\mathcal{X}$ over $U'$ and isomorphisms

$$
\beta \colon x'|_U \longrightarrow x,
\qquad
\gamma' \colon p(x') \longrightarrow y'
$$

such that, under the pullback identification $p(x'|_U)=p(x')|_U$,

$$
\gamma'|_U = \gamma \circ p(\beta).
$$

The triple $(x',\beta,\gamma')$ is called a **solution** to these data.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)

## Expansion

Proof steps:

- Define first-order thickenings of affine schemes.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Criteria for Representability*, Section “Formally smooth on objects”, [Tag 06CX](https://stacks.math.columbia.edu/tag/06CX).
- The Stacks Project (commit `a04446e57ec1`), Chapter *More on Morphisms*, Definition, part (2), [Tag 04EX](https://stacks.math.columbia.edu/tag/04EX).
