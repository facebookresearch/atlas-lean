# The combinatorial Bianchi identity

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

For the curvature $K$ of a connection in $\Phi\rightrightarrows M$, every
infinitesimal tetrahedron satisfies
$$
\bigl(\nabla(x,y)K(y,z,u)\nabla(y,x)\bigr)
K(x,y,u)K(x,u,z)K(x,z,y)=\mathrm{id}_x.
$$
The first factor is transported back to $x$ by conjugation. On substituting
the triangular-loop formulas, repeated cancellation of an arrow with its
inverse proves the identity. The displayed ordering is essential.

If the vertex groups have a locally trivial associative KL envelope, the
relevant face factors commute, so the same equation is the vanishing of the
multiplicative covariant coboundary
$$
\operatorname{ad}(\nabla(x,y))K(y,z,u)
K(x,z,u)^{-1}K(x,y,u)K(x,y,z)^{-1}=\mathrm{id}_x,
$$
where $\operatorname{ad}(\nabla(x,y))(a)=\nabla(x,y)a\nabla(y,x)$.
This page states the curvature identity on infinitesimal simplices, rather
than a duplicate general categorical loop-cancellation result.

## Depends on

- [Curvature of a connection](curvature-of-a-connection.md)

## Proof depends on

- [Neighbours of zero in an associative algebra](../groups-and-their-lie-algebras/neighbours-of-zero-in-an-algebra.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Theorem 5.2.11 and its cancellation proof; Theorem 6.4.1 and its KL face-factor interpretation.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
