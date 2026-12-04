# The neighbour relations of a manifold

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$, with an openness
notion as in the definition of manifolds.
Let $M$ be an $n$-dimensional manifold and $k\geq1$. For $x,y$ in $M$, $x\sim_ky$ if there are a
coordinate chart $f:N\to M$ with $N\subseteq R^n$ open and $x',y'$ in $N$ with $x'\sim_ky'$ in $R^n$,
$f(x')=x$ and $f(y')=y$. The **$k$th neighbourhood of the diagonal** is

$$
M_{(k)}=\{(x,y)\in M\times M\mid x\sim_ky\},
$$

with its two projections to $M$, and the **$k$-monad** around $x$ is
$\mathfrak M_k(x)=\{y\in M\mid x\sim_ky\}$, the fibre over $x$ of the first projection
$M_{(k)}\to M$. One writes $x\sim y$ for $x\sim_1y$, calls $x$ and $y$ **neighbours**, and writes
$\mathfrak M(x)=\mathfrak M_1(x)$.

## Depends on

- [Manifolds](../formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §2.1, the definition of the relations $\sim_k$ on a manifold and \"Neighbours, neighbourhoods, monads\". [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
