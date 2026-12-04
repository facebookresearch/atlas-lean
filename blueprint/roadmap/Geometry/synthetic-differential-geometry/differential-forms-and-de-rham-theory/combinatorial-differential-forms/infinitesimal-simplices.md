# Infinitesimal whiskers and simplices in a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$, with an openness
notion as in the definition of manifolds.
Let $M$ be a manifold. An **infinitesimal $k$-whisker** at $x_0$ is a $(k+1)$-tuple
$(x_0,x_1,\dots,x_k)$ of points of $M$ with $x_0\sim x_i$ for $i=1,\dots,k$; an **infinitesimal
$k$-simplex** is a $(k+1)$-tuple of mutual neighbours, $x_i\sim x_j$ for all $i,j$. The whiskers form a
bundle $\mathrm{Wh}_k(M)\to M$, $(x_0,\dots,x_k)\mapsto x_0$, with the sub-bundle $M_{\langle k\rangle}$ of
infinitesimal $k$-simplices; $M_{\langle1\rangle}=M_{(1)}$. The symmetric group $S_k$ acts fibrewise on
$\mathrm{Wh}_k(M)$ by permuting $x_1,\dots,x_k$, and $S_{k+1}$ acts on $M_{\langle k\rangle}$ by
permuting all vertices.

## Depends on

- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, \"Infinitesimal simplices and whiskers\", the bundles $\mathrm{Wh}_k(M)$ and $M_{\langle k\rangle}$ and the actions of $S_k$ and $S_{k+1}$. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
