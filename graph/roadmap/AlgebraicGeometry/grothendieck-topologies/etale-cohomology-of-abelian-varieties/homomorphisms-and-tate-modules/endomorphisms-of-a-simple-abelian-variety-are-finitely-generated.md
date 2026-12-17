# The endomorphism ring of a simple abelian variety is finitely generated

Let $A$ be a simple [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$. Then the ring
$\operatorname{End}(A)$ of [endomorphisms](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md) of $A$ is a
finitely generated $\mathbb{Z}$-module.

Every nonzero endomorphism of $A$ is an isogeny, so the polynomial function $P$ on $\operatorname{End}^0(A)$ with
$P(\varphi) = \deg \varphi$ takes positive integer values on the nonzero elements of $\operatorname{End}(A)$. For
endomorphisms $e_1, \dots, e_r$ linearly independent over $\mathbb{Z}$, generating a $\mathbb{Z}$-module $M$, the set
$U = \{v \in \mathbb{Q}M : P(v) < 1\}$ is an open neighbourhood of $0$ for the real topology, as $P$ is continuous, and
it meets $\operatorname{End}(A)$ only in $0$; so $\mathbb{Q}M \cap \operatorname{End}(A)$ is discrete in $\mathbb{Q}M$, hence
finitely generated. Taking for the $e_i$ a $\mathbb{Q}$-basis of $\operatorname{End}^0(A)$ gives the statement.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  $\operatorname{End}(A)$

## Proof depends on

- [The degree is a homogeneous polynomial function on the endomorphism algebra](../../../abelian-varieties/isogenies-over-a-field/degree-polynomial-function-on-endomorphisms.md),
  for the polynomial function $P$
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), for the degree of an isogeny,
  a positive integer

## Remarks

- for $A$ simple, that a nonzero endomorphism is an isogeny, so that $\deg$ takes positive integer
  values on $\operatorname{End}(A) \smallsetminus \{0\}$; for $e_1, \dots, e_r \in \operatorname{End}(A)$
  linearly independent over $\mathbb{Z}$, this makes $\operatorname{End}(A)$ discrete in
  $\mathbb{Q} e_1 + \dots + \mathbb{Q} e_r$, so that its intersection with that span is finitely
  generated, and, with the divisibility of homomorphisms detected on Tate modules, it makes
  $T_\ell e_1, \dots, T_\ell e_r$ linearly independent over $\mathbb{Z}_\ell$; hence
  $r \le 4 (\dim A)^2$ and $\operatorname{End}(A)$ is finitely generated (Lemma 12.7 of the 1986
  survey and the proof of Theorem 12.5 after it; the proof of Milne's Theorem I.10.15);

## Sources

- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, the proof of Lemma 12.7, p. 124 (every nonzero endomorphism of a simple $A$ is an isogeny, and the
  discreteness of $\mathbb{Q}M \cap \operatorname{End}(A)$), over the arbitrary base field of the chapter's conventions.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 10.15, p. 49 (the finite
  generation of $\operatorname{End}(A)$ for simple $A$).
