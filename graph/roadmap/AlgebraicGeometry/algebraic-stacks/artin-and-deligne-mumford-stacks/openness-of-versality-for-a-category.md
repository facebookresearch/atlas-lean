# Openness of versality for a category

Let $S$ be a locally Noetherian scheme and let $\mathcal{X}$ be a category fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

A point $u$ of a scheme $V$ is a **finite-type point** if the canonical morphism $\operatorname{Spec}(\kappa(u)) \to V$ is of finite type, where $\kappa(u)$ is the residue field at $u$.

The category $\mathcal{X}$ satisfies **openness of versality** if, for every scheme $U$ locally of finite type over $S$, every object $x$ of $\mathcal{X}$ over $U$, and every finite-type point $u_0 \in U$ at which $x$ is versal, there exists an open neighborhood $u_0 \in U' \subset U$ such that $x$ is versal at every finite-type point of $U'$.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)

## Expansion

Proof steps:

- Define finite-type points.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XQ](https://stacks.math.columbia.edu/tag/07XQ).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Morphisms*, Definition [Tag 02J1](https://stacks.math.columbia.edu/tag/02J1).
