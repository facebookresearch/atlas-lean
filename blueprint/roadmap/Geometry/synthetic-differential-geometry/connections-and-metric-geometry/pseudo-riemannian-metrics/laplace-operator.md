# The Laplace operator with trace normalization

For a Riemannian $n$-manifold, $n\geq1$, assume the D_L(n) KL property.
For a global function $f:M\to R$, use the unique coefficient of its restriction
to each Laplacian monad and define

$$
\Delta f(x)=nL_{f|_{M_L(x)}}(x).
$$

The uniform local-coefficient theorem constructs this map $R^M\to R^M$.
Equivalently the reflected difference is $\Delta f(x)g(x,z)/n$.
The published paper uses $\Delta=nL$. The August 2009 draft's (8.4.2)
uses the coefficient $L$ without the factor $n$. Coordinate trace formulae are separate results.

## Depends on

- [Riemannian metrics](definitions/riemannian-metric.md)
- [The specific KL property for D_L(n)](definitions/d-l-kock-lawvere-property.md)
- [Laplacian (isotropic) neighbours](laplacian-neighbours.md)
- [The connection selected by a pseudo-Riemannian metric](definitions/levi-civita-connection.md)
- [Second-order point reflection](definitions/second-order-reflection.md)
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

- [The unique coefficient of every local Laplacian-monad function](supporting-results/local-laplacian-coefficient.md)

## Sources

- A. Kock, “Infinitesimal aspects of the Laplace operator”, *Theory and Applications of Categories*
  9(1) (2001), 1–16, Theorem 2.4, definition with Delta = nL. [Published
  text](https://www.maths.tcd.ie/EMIS/journals/TAC/volumes/9/n1/n1.pdf).
