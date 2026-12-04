# Observables on a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object, and let $M$ be a manifold. Write
$S_{[k]}(M)$ for the set of singular $k$-cubes $g:R^k\to M$. For $a,b\in R$ let $[a,b]:R\to R$ be
the affine map $t\mapsto(1-t)a+tb$, and let $g|_i[a,b]$ be $g$ precomposed with $[a,b]$ in the
$i$th coordinate; the pair $(g|_i[a,b],g|_i[b,c])$ is a **subdivision** of $g|_i[a,c]$ in the $i$th
direction. A $k$-cochain $F:S_{[k]}(M)\to R$ satisfies the **subdivision law** if
$F(g)=F(g')+F(g'')$ whenever $g$ subdivides in some direction into $g'$ and $g''$, and it is
**alternating** if $F(g\circ\sigma)=\mathrm{sign}(\sigma)\,F(g)$ for every map $\sigma:R^k\to R^k$
permuting the coordinates. A **$k$-dimensional observable** on $M$ is an alternating $k$-cochain
satisfying the subdivision law. If $F$ is an observable then so is its coboundary $dF$,
$dF(g)=F(\partial g)$.

## Depends on

- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The infinitesimal simplicial and cubical complexes of a manifold](../combinatorial-differential-forms/infinitesimal-simplices.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §9.8, the cubical complex of singular cubes, subdivision, Definition 9.8.2 and
  Proposition 9.8.3. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
