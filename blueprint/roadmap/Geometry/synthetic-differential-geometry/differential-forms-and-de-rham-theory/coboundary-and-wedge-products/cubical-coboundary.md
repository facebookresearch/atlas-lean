# The cubical coboundary of cochains

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $W$ an abelian group object. The **cubical coboundary** of a $W$-valued
cubical $k$-cochain $\omega:M_{[k]}\to W$ is the cubical $(k+1)$-cochain $\hat d\omega(P)=\omega(\partial P)$,
$\omega$ being extended linearly to formal sums; explicitly, for $P=[x_0,x_1,\dots,x_{k+1}]$,

$$
\hat d\omega(P)=\sum_{i=1}^{k+1}(-1)^i\Bigl(\omega[x_0,\dots,\widehat{x_i},\dots,x_{k+1}]
-\omega[x_i,x_1-x_0+x_i,\dots,\widehat{x_i},\dots,x_{k+1}-x_0+x_i]\Bigr).
$$

## Depends on

- [Infinitesimal parallelepipeda](../combinatorial-differential-forms/infinitesimal-parallelepipeda.md)
- [Singular cubes and their boundary](../combinatorial-differential-forms/singular-cubes.md)
- [Infinitesimal parallelepipeda form a cubical subcomplex](../combinatorial-differential-forms/infinitesimal-parallelepipeda-form-a-cubical-subcomplex.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.2, (3.2.2); §9.8, (9.8.7). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
