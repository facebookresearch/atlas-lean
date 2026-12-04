# Differential forms with values in a group

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $G$ an internal group with identity $e$. A
**$G$-valued 1-form** is a map $\omega:M_{(1)}\to G$ on neighbouring pairs
such that $\omega(x,x)=e$ and $\omega(y,x)=\omega(x,y)^{-1}$. Its right-handed
coboundary is
$$
d_\cdot\omega(x,y,z)=\omega(x,y)\omega(y,z)\omega(z,x).
$$
It is closed if this is $e$ on all infinitesimal triangles. The form
$d_\cdot g(x,y)=g(x)^{-1}g(y)$ is closed for every $g:M\to G$.

For $k\ge2$, a normalized simplicial $G$-valued $k$-form is a map on
infinitesimal $k$-simplices equal to $e$ whenever two vertices coincide.
If $G$ embeds in the units of an associative unital KL algebra $A$, then
$\omega-1$ is an additive simplicial form, and the face factors in the
multiplicative coboundary commute for $k\ge2$:
$$
d_\cdot\omega(x_0,\ldots,x_{k+1})=
\prod_{i=0}^{k+1}\omega(x_0,\ldots,\widehat{x_i},\ldots,x_{k+1})^{(-1)^i}.
$$
The envelope hypothesis is not required for the degree-one definition.

## Depends on

- [Simplicial, whisker and cubical differential forms](../../differential-forms-and-de-rham-theory/combinatorial-differential-forms/simplicial-differential-form.md)
- [Manifolds and their neighbour relations](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Group objects in a cartesian monoidal category](../../../../CategoryTheory/monoidal-categories/group-objects/group-object.md)

## Proof depends on

- [Neighbours of zero in an associative algebra](../groups-and-their-lie-algebras/neighbours-of-zero-in-an-algebra.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §3.7, Definition 3.7.1 and (3.7.1)–(3.7.3); §6.2, Definition 6.2.1 and Propositions 6.2.2–6.2.4.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
