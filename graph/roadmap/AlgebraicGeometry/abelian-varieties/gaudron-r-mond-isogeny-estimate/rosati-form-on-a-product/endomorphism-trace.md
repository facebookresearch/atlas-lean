# Characteristic polynomial and trace of an abelian variety endomorphism

Let $X$ be an abelian variety of dimension $g$ over a field $K$ of characteristic zero. For
$F = \mathbb Q$ or $\mathbb R$ and $u \in \operatorname{End}_K(X) \otimes_{\mathbb Z} F$, use the
[degree polynomial](degree-polynomial-on-endomorphisms.md) to define

$$P_u(T) = \deg(T\operatorname{id}_X-u) \in F[T], \qquad
\operatorname{Tr}_X(u) = -[T^{2g-1}] P_u(T).$$

Here $\operatorname{End}_K(X)$ is the ring of group endomorphisms over $K$, $P_u$ is the
characteristic polynomial of $u$, and $[T^j]$ denotes coefficient extraction, with value zero for
$j<0$. In particular the trace in dimension zero is zero.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Polynomiality of the degree on the endomorphisms of an abelian variety](degree-polynomial-on-endomorphisms.md)

## Proof depends on

- [Polynomiality of the degree on the endomorphisms of an abelian variety](degree-polynomial-on-endomorphisms.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, Définition 2.1 and Propriétés 2.2 (4), p. 2063.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0, 16 March 2008,
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 10.11, p. 47, the definition
  after the proof of Theorem 10.9, p. 48, and Proposition 10.20, p. 50 (trace on the Tate module).
