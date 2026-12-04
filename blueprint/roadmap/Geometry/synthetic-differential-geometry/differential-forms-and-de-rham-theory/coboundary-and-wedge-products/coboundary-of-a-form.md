# The coboundary of combinatorial forms

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Let $M$ be a manifold and $W$ a KL vector space. The **simplicial coboundary** of a
$W$-valued simplicial $k$-cochain $\omega:M_{\langle k\rangle}\to W$ is the $(k+1)$-cochain

$$
d\omega(x_0,\dots,x_{k+1})=\sum_{i=0}^{k+1}(-1)^i\,\omega(x_0,\dots,\widehat{x_i},\dots,x_{k+1}) .
$$

The **cubical coboundary** of a cubical $k$-cochain $\omega$ on $M_{[\bullet]}$ is
$\hat d\omega(\gamma)=\omega(\partial\gamma)$, where the cubical boundary of a $(k+1)$-dimensional
cube is $\partial\gamma=\sum_{j=1}^{k+1}(-1)^j\bigl(\partial^0_j\gamma-\partial^1_j\gamma\bigr)$. Both
are the standard coboundaries of algebraic topology, so $d\circ d=0$ and $\hat d\circ\hat d=0$, and
both cochain complexes depend contravariantly on $M$.

## Depends on

- [The infinitesimal simplicial and cubical complexes of a manifold](../combinatorial-differential-forms/infinitesimal-simplices.md)
- [Simplicial, whisker and cubical differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.2, (3.2.1) and the paragraph before it; §9.8 for the cubical boundary.
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
