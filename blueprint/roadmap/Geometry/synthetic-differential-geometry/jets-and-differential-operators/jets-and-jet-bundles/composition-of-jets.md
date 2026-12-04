# Composition and invertibility of 1-jets

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

For manifolds $M,N,P$, a $k$-jet from $x$ to $y$ factors as
$M_k(x)\to N_k(y)$. Thus a $k$-jet $x\to y$ and a $k$-jet $y\to z$
compose by ordinary map composition, associatively and with identity jets.
For $k=1$, the log–exp bijection identifies these jets with linear maps
$T_xM\to T_yN$. It intertwines composition:
$$
\log_y\circ j=L_j\circ\log_x,\qquad L_{h\circ j}=L_h\circ L_j.
$$
A 1-jet is invertible if and only if its linear part is invertible. If
$L_j$ is invertible, restrict $L_j^{-1}$ to the infinitesimal tangent spaces
and conjugate by log–exp to construct the inverse jet.

## Depends on

- [k-jets](k-jet.md)
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Propositions 2.7.4–2.7.5 and Theorem 4.3.4; §5.1 for invertible jet groupoids.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
