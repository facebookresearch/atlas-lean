# Stably pre-cohesive geometric morphisms

Let $p:\mathcal E\to\mathcal S$ be a geometric morphism of elementary toposes. For each
$B\in\mathcal S$ it induces the slice geometric morphism

$$
p/B:\mathcal E/p^*B\longrightarrow\mathcal S/B,
$$

whose inverse image sends $a:A\to B$ to $p^*a:p^*A\to p^*B$.
The morphism $p$ is **stably pre-cohesive** if every $p/B$ is pre-cohesive. In particular
$p$ itself is pre-cohesive, by taking $B=1$.

Each slice's pre-cohesion requires its own four-adjoint string, fully faithful discrete
embedding, finite-product-preserving pieces functor and Nullstellensatz. Continuity is not
part of stable pre-cohesion.

## Depends on

- [Geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Indexed slice adjunction](../../../fibered-categories-and-descent/indexed-categories/slice-indexed-adjunction.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, §5's opening construction and Definition 5.7.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
