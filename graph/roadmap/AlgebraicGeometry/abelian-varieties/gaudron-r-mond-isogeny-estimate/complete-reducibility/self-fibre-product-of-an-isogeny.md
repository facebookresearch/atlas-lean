# The fibre product of an isogeny with itself

Let $\alpha \colon A \to B$ be an isogeny of abelian varieties over a field $k$. Let
$K = \operatorname{Ker}(\alpha)$ be the scheme-theoretic fibre of $\alpha$ over the zero section
$0_B \colon \operatorname{Spec} k \to B$.

Write $t, s \colon K \times_k A \to A$ for the translation action of $K$ on $A$ and the second
projection, respectively. Then $\alpha \circ t = \alpha \circ s$, and the induced morphism

$$
(t, s) \colon K \times_k A \longrightarrow A \times_B A, \qquad (x, a) \longmapsto (x + a, a)
$$

is an isomorphism of $k$-schemes. The formula holds for $x \in K(T)$ and $a \in A(T)$ over every
$k$-scheme $T$.

## Depends on

- [Abelian Scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for abelian varieties over $k$ and their commutative group law
- [Isogeny of abelian schemes](../is-isogeny.md), for $\alpha$ as a homomorphism of group schemes
- [Hom Kernel](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/hom-kernel.md),
  for $K$ as the pullback along $0_B$

## Proof depends on

- [Kernel Pair Iso](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/kernel-pair-iso.md),
  for the translation isomorphism with source $A \times_k K$
- [Kernel Pair Iso hom fst](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/kernel-pair-iso-hom-fst.md),
  for its first coordinate $(a, x) \mapsto a + x$
- [Kernel Pair Iso hom snd](../../../../CategoryTheory/monoidal-categories/monoid-group-and-ring-objects/group-objects/kernel-pair-iso-hom-snd.md),
  for its second coordinate $(a, x) \mapsto a$

## Sources

- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, corrected reprint (2022), <https://www.jmilne.org/math/Books/iAG2022.pdf>:
  Definition 2.66 and Examples 2.67–2.68, p. 60, and Exercise 2-1, (12)–(13), p. 61
  (the isomorphism for algebraic groups, with a right action and both pairs in the opposite order).
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Corollary 1.4, p. 9
  (commutativity), and the opening of §7 through Proposition 7.1, p. 32 (kernels and isogenies).
- The Stacks Project, <https://stacks.math.columbia.edu/tag/0234>: Lemma 39.16.1, items 1–3
  (the conventions for $s$ and $t$) (not read; unverified).
