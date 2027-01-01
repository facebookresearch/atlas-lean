# Trace identities for endomorphisms of an abelian variety

Let $X$ be an abelian variety of dimension $g$ over a field $K$ of characteristic zero. Write
$E = \operatorname{End}_K(X)$ for its ring of group endomorphisms over $K$ and $\operatorname{Tr}_X$
for the [trace defined by degree](endomorphism-trace.md). For $u,v \in E \otimes_{\mathbb Z} \mathbb R$,
$x \in \mathbb R$ and $m \in \mathbb Z$:

1. If $u \in E$, then $\operatorname{Tr}_X(u) \in \mathbb Z$.
2. $\operatorname{Tr}_X(u+xv) = \operatorname{Tr}_X(u) + x\operatorname{Tr}_X(v)$.
3. $\operatorname{Tr}_X(u \circ v) = \operatorname{Tr}_X(v \circ u)$.
4. For multiplication by $m$ on $X$, $\operatorname{Tr}_X([m]_X) = 2gm$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](endomorphism-trace.md)

## Proof depends on

- [Polynomiality of the degree on the endomorphisms of an abelian variety](degree-polynomial-on-endomorphisms.md)
- [The degree polynomial gives the characteristic polynomial on the Tate module](characteristic-polynomial-on-the-tate-module.md)
- [Trace of a product in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, Définition 2.1 and Propriétés 2.2 (1)–(4), p. 2063.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0, 16 March 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 10.9, p. 46 (integral
  coefficients), and Proposition 10.20, p. 50 (trace on the Tate module).
