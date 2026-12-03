# Infinitesimal spaces of a finite-dimensional vector space

Let $R$ be a commutative ring object in a topos $\mathcal E$ in which $2$ is invertible. A
**finite-dimensional vector space** is an $R$-module object $V$ that admits a linear isomorphism
with some $R^n$, the existence being read in the internal logic.

**Coordinate spaces.** For $m,n\geq1$ and $k\geq1$,
$D(n)=\{x\in R^n\mid x_jx_{j'}=0\ \text{for all }j,j'\}$,
$D_k(n)=\{x\in R^n\mid\text{every product of }k+1\text{ of the }x_j\text{ is }0\}$, and, for
$m,n\geq2$,

$$
\tilde D(m,n)=\{[x_{ij}]\in R^{m\times n}\mid x_{ij}x_{i'j'}+x_{i'j}x_{ij'}=0\ \text{for all }i,i',j,j'\},
$$

with $\tilde D(1,n)=D(n)$, $\tilde D(m,1)=D(m)$ and $\tilde D(1,1)=D$. The equations of
$\tilde D(m,n)$ are symmetric in rows and columns, and every row of a matrix in $\tilde D(m,n)$ lies
in $D(n)$.

**Coordinate-free versions.** For a finite-dimensional vector space $V$,

$$
D_k(V)=\{v\in V\mid f(v,\dots,v)=0\ \text{for every }(k+1)\text{-linear }f:V^{k+1}\to R\},
$$

with $D(V)=D_1(V)$, and $\tilde D(k,V)\subseteq V^k$ is the object of $k$-tuples
$(v_1,\dots,v_k)$ of vectors that are neighbours of $0$ and mutual neighbours: $v_i\in D(V)$ and
$v_i-v_{i'}\in D(V)$ for all $i,i'$. For $V=R^n$ these give back the coordinate spaces,
$D_k(R^n)=D_k(n)$ and $\tilde D(k,R^n)=\tilde D(k,n)$, and every linear map $f:V_1\to V_2$ maps
$D_k(V_1)$ into $D_k(V_2)$.

## Depends on

- [The objects D_k, D(n) and D_k(n)](../higher-order-infinitesimals-and-taylor-formulae/higher-order-infinitesimals.md)
- [The Kock–Lawvere axiom for D_k(n)](../higher-order-infinitesimals-and-taylor-formulae/kock-lawvere-axiom-for-d-k-n.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.1 (finite-dimensional vector spaces, $\mathbb Q\subseteq R$); §1.2, the definitions of
  $D(n)$, $D_k(n)$ and $\tilde D(m,n)$, (1.2.1)–(1.2.4), Proposition 1.2.2, Remark 1.2.10 and
  Proposition 1.2.13. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
