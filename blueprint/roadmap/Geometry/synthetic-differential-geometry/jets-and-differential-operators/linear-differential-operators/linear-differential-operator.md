# Linear differential operators

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $E,F$ be locally trivial vector bundles over a manifold $M$, with KL
fibres. A **linear differential operator of order at most $k$ at $x$** is
an $R$-linear map $d:(J^kE)_x\to F_x$.
For $k\ge1$ its annular jet module is
$$
A_x^k(E)=\ker\bigl((J^kE)_x\to(J^{k-1}E)_x\bigr).
$$
A $k$-symbol is a linear map $A_x^k(E)\to F_x$; the symbol of $d$ is its
restriction. An operator of lower order has zero $k$-symbol.
Local KL polynomial extension supplies extensions of section jets between
orders, but no canonical splitting or surjectivity of the symbol map is
asserted without the additional module-extension hypotheses.

## Depends on

- [The jet bundle J^k E](../jets-and-jet-bundles/jet-bundle-of-a-bundle.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §7.1, Definitions 7.1.1–7.1.3, the annular exact sequence, and the local extension principle.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
