# Simplicial differential forms are alternating

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold and $W$ a KL vector space.

1. Every simplicial differential $k$-form $\omega$ on $M$ is $S_{k+1}$-alternating:
   $\omega(x_{s(0)},\dots,x_{s(k)})=\mathrm{sign}(s)\,\omega(x_0,\dots,x_k)$ for every permutation $s$
   of $\{0,\dots,k\}$ and every infinitesimal $k$-simplex. Every cubical $k$-form is likewise
   $S_{k+1}$-alternating in the vertices of the spanning simplex of an infinitesimal parallelepipedum.
2. For a map $\omega:M_{\langle k\rangle}\to W$ to be a simplicial differential form it suffices that,
   for some index $j\in\{0,\dots,k\}$, $\omega(x_0,\dots,x_k)=0$ whenever $x_i=x_j$ for some $i\neq j$.

## Depends on

- [Simplicial differential forms](simplicial-differential-form.md)
- [Cubical differential forms](cubical-differential-form.md)

## Proof depends on

- [Whiskers and simplices in an open subset of a coordinate space](coordinates-of-whiskers-and-simplices.md)
- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.1, Theorem 3.1.5 and Proposition 3.1.6. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
