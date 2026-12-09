# The neighbour relations of a vector space

Let $R$ be a commutative ring object in a topos in which $2$ is invertible, and let $V$ be a
finite-dimensional vector space over $R$. For $k\geq1$, the **$k$th order neighbour relation** on
$V$ is

$$
u\sim_k v\iff u-v\in D_k(V);
$$

$u$ and $v$ are **neighbours**, $u\sim v$, when $u\sim_1v$. The relation $\sim_k$ is reflexive and
symmetric but in general not transitive; however $u\sim_kv$ and $v\sim_lw$ imply $u\sim_{k+l}w$,
since $d\in D_k(V)$ and $d'\in D_l(V)$ imply $d+d'\in D_{k+l}(V)$. Linear maps between
finite-dimensional vector spaces preserve $\sim_k$. An **infinitesimal $k$-simplex** in $V$ is a
$(k+1)$-tuple $(x_0,\dots,x_k)$ of mutual neighbours, $x_i\sim x_j$ for all $i,j$; equivalently
$(x_1-x_0,\dots,x_k-x_0)\in\tilde D(k,V)$.

## Depends on

- [Infinitesimal spaces of a finite-dimensional vector space](infinitesimal-spaces-of-a-vector-space.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.2, Proposition 1.2.5, the definition of $\sim_k$, Proposition 1.2.6, the text
  before Proposition 1.2.15, and §1.5 (infinitesimal $k$-simplices). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
