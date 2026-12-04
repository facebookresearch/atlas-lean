# k-jets

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

For a manifold $M$, an object $N$, $x\in M$ and $k\ge0$, a **$k$-jet at $x$
with values in $N$** is a map $j:M_k(x)\to N$. Its target is $j(x)$.
The jets form $J^k(M,N)$ with anchor $j\mapsto(x,j(x))$.
Postcomposition makes this covariant in $N$; restriction gives
$J^l(M,N)\to J^k(M,N)$ for $l\ge k$, with $J^0(M,N)=M\times N$.
If $N$ is a manifold, $j$ factors through $M_k(j(x))$.
The source must have the specified monads; the target need not be a manifold.

## Depends on

- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §2.7, Definition 2.7.1, restriction maps and Proposition 2.7.4.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
- A. Kock, "Formal manifolds and synthetic theory of jet bundles", *Cahiers de Topologie et Geometrie Differentielle* 21(3) (1980), 227–246, §2 for the formal-manifold formulation. [Published scan](https://www.numdam.org/item/CTGDC_1980__21_3_227_0.pdf).
