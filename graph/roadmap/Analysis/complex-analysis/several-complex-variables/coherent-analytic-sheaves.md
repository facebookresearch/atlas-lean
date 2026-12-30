# Coherent analytic sheaves

Let $M$ be a complex manifold of dimension $n\geq 0$: a Hausdorff space with a countable
base, covered by charts onto open subsets of $\mathbb C^n$ with holomorphic changes of
coordinates. Write $\mathcal O_M$ for the sheaf of holomorphic functions. An analytic
sheaf $\mathcal F$ on $M$ is a sheaf of $\mathcal O_M$-modules. Its stalk $\mathcal F_x$
consists of germs of sections at $x$, identifying sections that agree near $x$.

The sheaf $\mathcal F$ is **coherent** if both conditions hold:

1. It is locally finitely generated: each point has an open neighborhood $V$ with finitely
   many sections of $\mathcal F$ on $V$ whose germs generate $\mathcal F_y$ over
   $\mathcal O_{M,y}$ for **every** $y\in V$.
2. For every open $U\subseteq M$ and every finite family $s_1,\ldots,s_q\in\mathcal F(U)$,
   the sheaf of relations on $U$ is locally finitely generated in the same sense. This
   is the kernel of the map

    $$
    (\mathcal O_M|_U)^{\oplus q}\longrightarrow \mathcal F|_U,
    \qquad (a_i)_{i=1}^q\longmapsto \sum_{i=1}^q a_i s_i .
    $$

## Depends on

- [Hausdorff space](../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
  and [second countability](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md),
  for the topological assumptions on $M$.
- [Charted space](../../../Geometry/differential-geometry/differentiable-manifolds/charts-atlases-and-structure-groupoids/charted-space/charted-space-structure.md)
  and [manifold of a given smoothness class](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md),
  here with model $\mathbb C^n$ and holomorphic changes of coordinates.
- [Holomorphic structure ring](../../../AlgebraicGeometry/hodge-theory/harmonic-bundles-and-nonabelian-hodge-theory/harmonic-holomorphic-module-models/holomorphic-structure-ring.md)
  and the [sheaf condition for holomorphic functions](../../../AlgebraicGeometry/hodge-theory/harmonic-bundles-and-nonabelian-hodge-theory/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md).
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md), for generation of each stalk by the specified germs.

## Proof depends on

This is a definition.

## Sources

- J.-P. Demailly, [*Basic results on Sheaves and Analytic Sets*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/analytic_geometry_2019/sheaves_and_analytic_sets.pdf#page=8),
  2019 Grenoble course notes (file dated 8 June 2007), (2.8), (2.10)–(2.11) and (2.18), pp. 8–11.
- J.-P. Demailly, [*Complex Analytic and Differential Geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf),
  21 June 2012, I, §§1.A and 3.C, pp. 7 and 23; II, (1.8)–(1.9), pp. 67–68,
  (3.8), (3.10)–(3.11) and (3.18), pp. 87 and 89.
