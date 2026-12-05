# One-jets correspond to linear maps of tangent spaces

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ and $N$ be manifolds, $x\in M$ and $y\in N$. Call a map $f:\mathfrak M(x)\to\mathfrak M(y)$ with
$f(x)=y$ a $1$-jet from $x$ to $y$; it induces $T_x(f):T_x(M)\to T_y(N)$, $t\mapsto f\circ t$. Then
$f\mapsto T_x(f)$ is a bijection between the $1$-jets from $x$ to $y$ and the linear maps
$T_x(M)\to T_y(N)$.

## Depends on

- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../tangent-bundles/tangent-spaces-of-manifolds.md)
- [Tangent bundle M^D](../tangent-bundles/tangent-bundle.md)

## Proof depends on

- [The log–exp bijection between first neighbours and tangent vectors](log-exp-bijection.md)
- [Homogeneity forces a map of modules to be linear](../directional-derivatives/homogeneity-forces-linearity.md)
- [Maps on monads extend to open neighbourhoods](maps-on-monads-extend-to-open-neighbourhoods.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §4.3, Theorem 4.3.4 and its proof; §4.1, $T_x(f)$ for $1$-jets. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
