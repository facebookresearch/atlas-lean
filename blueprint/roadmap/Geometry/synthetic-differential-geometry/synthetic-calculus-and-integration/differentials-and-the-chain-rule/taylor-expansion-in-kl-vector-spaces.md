# Taylor expansion of maps into Kock–Lawvere vector spaces

Let $R$ be a commutative ring object in a topos with $\mathbb Q\subseteq R$, let $V$ be a
finite-dimensional vector space and $W$ a Kock–Lawvere vector space.

**Expansion at $0$.** For every map $f:V\to W$ there is a unique sequence of maps
$f_0,f_1,f_2,\dots$, with $f_k:V^k\to W$ symmetric and $k$-linear, such that for each $k\geq0$

$$
f(x)=f_0+f_1(x)+f_2(x,x)+\dots+f_k(x,\dots,x)\qquad\text{for all }x\in D_k(V);
$$

equivalently, there are unique $k$-homogeneous maps $f_{(k)}:V\to W$ with
$f(x)=f_{(0)}+f_{(1)}(x)+\dots+f_{(k)}(x)$ for all $x\in D_k(V)$.

**Expansion at a point.** For a formally open $M\subseteq V$, a map $f:M\to W$ and $x,y\in M$ with
$y\sim_kx$,

$$
f(y)=f(x)+df(x;y-x)+\tfrac1{2!}\,d^2f(x;y-x,y-x)+\dots+\tfrac1{k!}\,d^kf(x;y-x,\dots,y-x).
$$

## Depends on

- [The differential of a map](differential-of-a-map.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)

## Proof depends on

- [Homogeneity forces a map of modules to be linear](../../microlinearity-and-tangent-bundles/directional-derivatives/homogeneity-forces-linearity.md)
- [Clairaut's theorem: higher differentials are symmetric](symmetry-of-higher-differentials.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.4, Theorem 1.4.2 (Taylor expansion), with Lemma 1.4.3, and Theorem 1.4.10; the
  proofs use Theorem 1.4.1 and Theorem 1.4.9.
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
