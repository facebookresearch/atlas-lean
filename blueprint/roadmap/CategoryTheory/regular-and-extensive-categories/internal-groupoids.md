# Internal groupoids

Let $\mathcal C$ be a category with pullbacks. An **internal groupoid**
consists of objects $C_0,C_1$ of $\mathcal C$, source and target maps
$s,t:C_1\to C_0$, identities $i:C_0\to C_1$, inversion $j:C_1\to C_1$,
and a composition morphism
$$
m:C_1\times_{t,C_0,s}C_1\to C_1.
$$
Use diagrammatic order: $m(a,b)$ means first $a$, then $b$, with $t(a)=s(b)$.
The laws are
$$
s\circ i=t\circ i=\mathrm{id}_{C_0},\qquad
s\circ j=t,\quad t\circ j=s,
$$
$$
s(m(a,b))=s(a),\qquad t(m(a,b))=t(b),
$$
$$
m(i(s(a)),a)=a=m(a,i(t(a))),\qquad
m(m(a,b),c)=m(a,m(b,c)),
$$
$$
m(a,j(a))=i(s(a)),\qquad m(j(a),a)=i(t(a)).
$$
The element notation denotes identities of morphisms on the indicated
pullbacks, including the iterated pullback of composable triples for
associativity. It applies to all generalized elements $T\to C_1$, not only
global points. Inversion is consequently involutive.

Only pullbacks in $\mathcal C$ are needed: no terminal object, topos, ring,
KL axiom, microlinearity or manifold assumption is imposed. This is a
category object with invertible arrows, not merely an ordinary category
whose hom sets have inverses, and not necessarily a monic equivalence
relation.

## Depends on

- [Category](../categories-and-functors/category.md)
- [Limit of a diagram: a cone with the universal property](../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on


## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §V.7, the definition of category objects in a category with pullbacks, (1)–(4), and its generalized-element interpretation. [DOI](https://doi.org/10.1007/978-1-4612-0927-0).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §5.1, internal groupoids, source, target, identity, inverse and the composition convention; no new numbered theorem is asserted.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
