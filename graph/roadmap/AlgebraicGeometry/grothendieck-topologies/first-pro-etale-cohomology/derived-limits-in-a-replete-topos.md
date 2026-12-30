# Derived limits of surjective systems in a replete topos

Let $\mathcal{X}$ be a [replete topos](replete-topos.md) and $(F_n)_{n \ge 1}$ an inverse system of
abelian group objects of $\mathcal{X}$ whose transition maps $F_{n+1} \to F_n$ are all epimorphisms.
Then $R^p\varprojlim_n F_n = 0$ for every $p \ge 1$. In other words, the canonical map

$$\varprojlim_n F_n \to R\varprojlim_n F_n$$

is an isomorphism in the derived category of abelian group objects of $\mathcal{X}$, where
$R\varprojlim$ is the right derived functor of the limit functor on inverse systems of such objects.

## Expansion

A good expansion adds pages for:

- the acyclicity criterion for a left exact functor and a class of objects that contains the injective
  objects, is stable under quotients, and whose members, as kernels of epimorphisms, give short exact
  sequences after applying the functor;
- the exactness of $\varprojlim$ in a replete topos on a short exact sequence of systems whose kernel has
  epimorphic transition maps.

## Depends on

- [Replete topos](replete-topos.md)

## Proof depends on

- [Enough injectives for inverse sequences](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/enough-injectives-sequential.md)
- [Sequential Injective Transition Split Epi](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/split-transitions-of-injective-inverse-sequences/sequential-injective-transition-split-ep.md),
  for the transition maps of an injective system

## Sources

- The result is derived here from the definition of a replete topos, which is that of B. Bhatt and
  P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>, Definition 3.1.1, p. 16 of the arXiv
  version (not read; unverified).
