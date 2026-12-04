# Observables on a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$, with an openness
notion as in the definition of manifolds.
Let $M$ be a manifold. A $k$-cochain $F:S_{[k]}(M)\to R$ satisfies the **subdivision law** if
$F(g)=F(g')+F(g'')$ whenever $g$ subdivides, in some direction, into $g'$ and $g''$, and it is
**alternating** if $F(g\circ\sigma)=\mathrm{sign}(\sigma)\,F(g)$ for every map $\sigma:R^k\to R^k$
permuting the coordinates. A **$k$-dimensional observable** on $M$ is an alternating $k$-cochain
satisfying the subdivision law.

## Depends on

- [Singular cubes and their boundary](../combinatorial-differential-forms/singular-cubes.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §9.8, the subdivision law, alternating cochains and Definition 9.8.2. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
