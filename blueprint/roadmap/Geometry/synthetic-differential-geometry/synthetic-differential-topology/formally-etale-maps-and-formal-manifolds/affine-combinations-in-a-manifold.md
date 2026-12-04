# Affine combinations of mutual neighbours in a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $(x_0,x_1,\dots,x_k)$ a $(k+1)$-tuple of mutual neighbours in $M$.
For scalars $t_0,\dots,t_k$ with $\sum t_i=1$, the affine combination $\sum_it_i\,x_i$ is well defined
in $M$: computed in any coordinate chart around $x_0$, through the bijection of the monad
$\mathfrak M(x_0)$ with $D(V)$ that the chart induces, it does not depend on the chart. As a function
of $(t_1,\dots,t_k)\in R^k$, with $t_0=1-\sum_{i\geq1}t_i$, it defines a map

$$
[x_0,x_1,\dots,x_k]:R^k\to M,
$$

all of whose values are mutual neighbours. If $N$ is a manifold or a KL vector space, every map
$f:M\to N$ satisfies $f\circ[x_0,\dots,x_k]=[f(x_0),\dots,f(x_k)]$, and the map $[x_0,\dots,x_k]$
preserves affine combinations.

## Depends on

- [Manifolds](manifold-in-kocks-sense.md)
- [The neighbour relations of a manifold](../open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [Maps preserve affine combinations of mutual neighbours](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/affine-combinations-of-neighbours.md)
- [Mutual neighbours and the spaces D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/mutual-neighbours-and-d-tilde.md)
- [The neighbourhood of the diagonal of an open subset of a vector space](../open-inclusions-and-manifolds/neighbourhood-of-the-diagonal-of-an-open-subset.md)
- [Properties of the neighbour relations of a manifold](../open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, \"Affine combinations in manifolds\" and Theorem 2.1.4. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
