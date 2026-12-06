# Maps preserve affine combinations of mutual neighbours

Let $R$ be a commutative ring object in a topos in which $2$ is invertible. Let $V$ be a
finite-dimensional vector space, $M\subseteq V$ a formally open subset
($x\in M$ implies $x+D_k(V)\subseteq M$ for all $k$), and $W$ a KL vector space. For every map
$g:M\to W$, every infinitesimal $k$-simplex $(x_0,\dots,x_k)$ in $M$ and all scalars
$t_0,\dots,t_k\in R$ with $\sum_it_i=1$,

$$
g\Bigl(\sum_{i=0}^k t_i\,x_i\Bigr)=\sum_{i=0}^k t_i\,g(x_i).
$$

The affine combination on the left is a neighbour of $x_0$, hence lies in $M$.

## Depends on

- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](kl-axiom-scheme.md)
- [Mutual neighbours and the spaces D̃(m, n)](mutual-neighbours-and-d-tilde.md)
- [The neighbour relations of a vector space](neighbour-relation.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.4 (formally open subsets) and §1.5, Proposition 1.5.1 and its proof.
  [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
