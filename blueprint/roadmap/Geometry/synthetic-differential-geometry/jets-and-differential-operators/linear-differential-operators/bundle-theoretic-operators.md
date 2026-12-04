# Bundle-theoretic differential operators

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

For bundles $E,F$ over a manifold $M$, a **bundle-theoretic differential
operator of order at most $k$** is a bundle map $d:J^kE\to F$ over $M$.
For vector bundles it is linear when fibrewise $R$-linear.
Given $d:J^kE\to F$ and $c:J^lF\to H$, their composite of order at most
$k+l$ is
$$
J^{k+l}E\longrightarrow J^lJ^kE\xrightarrow{J^l d}J^lF\xrightarrow{c}H.
$$
The first map sends $s$ at $x$ to the jet $y\mapsto s|_{M_k(y)}$ for
$y\sim_l x$; the neighbour-order addition law places $M_k(y)$ in
$M_{k+l}(x)$. Iterated section jets are equivalently nonholonomous jets:
$J^lJ^kE\cong J^{l,k}E$ by currying. No fixed finite-order comonad is used.

## Depends on

- [The jet bundle J^k E](../jets-and-jet-bundles/jet-bundle-of-a-bundle.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §7.3, composition of operators; §2.7, Proposition 2.7.9 and the endpoint map of nonholonomous monads.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
