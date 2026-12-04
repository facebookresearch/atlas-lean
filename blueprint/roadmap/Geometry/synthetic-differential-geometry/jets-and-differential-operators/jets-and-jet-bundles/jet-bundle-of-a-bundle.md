# The jet bundle J^k E

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

For a manifold $M$ and $\pi:E\to M$, the fibre of the **section jet bundle**
$J^kE\to M$ at $x$ is
$$
(J^kE)_x=\{j:M_k(x)\to E\mid\pi j(y)=y\}.
$$
Let $N_k=\{(x,y):x\sim_k y\}$, $\beta(x,y)=x$, $\alpha(x,y)=y$.
Local cartesian closedness realizes this bundle as
$\beta_*\alpha^*E$ in $\mathcal E/M$, where $\beta_*$ is right adjoint to
pullback. A bundle map $f:E\to F$ induces $J^kf:j\mapsto f\circ j$.
Restriction gives $J^lE\to J^kE$ for $l\ge k$ and $J^0E=E$.
An actual section $s$ prolongs to $j^ks(x)=s|_{M_k(x)}$; not every section
of $J^kE$ is such a prolongation.
For a vector bundle, fibrewise module operations are pointwise on jets.

## Depends on

- [k-jets](k-jet.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §2.7, section jets, functoriality and prolongation; Remark 7.3.1 for the dependent-product construction.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
