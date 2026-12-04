# Coboundary of group-valued forms

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold, let $G$ embed in the units of an associative unital KL
algebra $A$, and put $l(g)=g-1$. Write $d_+$ for additive simplicial coboundary.
For a normalized $G$-valued $k$-form, $k\ge2$,
$$
l(d_\cdot\omega)=d_+(l\omega).
$$
For degree one, on each infinitesimal triangle,
$$
l(d_\cdot\omega)(x,y,z)
=d_+l\omega(x,y,z)+l\omega(x,y)l\omega(y,z)
=\omega(x,y)\omega(y,z)-\omega(x,z).
$$
Equivalently $l(d_\cdot\omega)=d_+l\omega+\tfrac12[l\omega,l\omega]_\cup$,
with cup product paired by the algebra commutator. This does not assert that
untwisted nonabelian coboundary squares to zero. The crossed-module-valued
closedness statement uses its transported Bianchi identity.

## Depends on

- [Differential forms with values in a group](group-valued-form.md)
- [The coboundary of combinatorial forms](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/coboundary-of-a-form.md)
- [The cup product of combinatorial forms](../../differential-forms-and-de-rham-theory/coboundary-and-wedge-products/wedge-of-combinatorial-forms.md)

## Proof depends on

- [Neighbours of zero in an associative algebra](../groups-and-their-lie-algebras/neighbours-of-zero-in-an-algebra.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §6.2, Propositions 6.2.4–6.2.8.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
