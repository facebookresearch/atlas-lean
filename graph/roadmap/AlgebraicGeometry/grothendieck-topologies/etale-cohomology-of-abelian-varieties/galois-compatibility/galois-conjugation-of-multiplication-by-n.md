# Galois conjugation of the covering given by multiplication by n

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, $K$ a separable closure
of $k$, $A_K = A \times_k \operatorname{Spec} K$, $\ell$ a prime different from the characteristic of
$k$, and $n = \ell^m$ for an integer $m \ge 1$. An automorphism $\sigma$ of $K$ over $k$ acts on $A(K)$ by
$P \mapsto \sigma P = P \circ \operatorname{Spec} \sigma$, which applies $\sigma$ to coordinates,
and so on $A_n(K)$; write $s \colon A_n(K) \to A_n(K)$ for this action and
$\alpha = \mathrm{id}_A \times \operatorname{Spec} \sigma$, an
[automorphism](../../l-adic-cohomology/geometric-adic-galois-operators/galois-scheme-operator.md)
of the scheme $A_K$. Write
$t_b$ for the translation by $b \in A(K)$ and $n_{A_K}$ for multiplication by $n$ on $A_K$.

1. $\alpha \circ n_{A_K} = n_{A_K} \circ \alpha$, and $\alpha \circ t_{\sigma a} = t_a \circ \alpha$
   for every $a \in A(K)$.
2. The inverse image along $\alpha$ of the $A_n(K)$-torsor $n_{A_K} \colon A_K \to A_K$, with
   $A_n(K)$ acting by translations
   ([Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md),
   item 1), is isomorphic to the same covering with $a$ acting by $t_{\sigma a}$. Hence, for its
   class $c_n \in H^1(A_{K, \mathrm{et}}, A_n(K))$ and the inverse image
   $\alpha^* \colon H^1(A_{K, \mathrm{et}}, A_n(K)) \to H^1(A_{K, \mathrm{et}}, A_n(K))$, which
   identifies the inverse image of the constant sheaf $A_n(K)$ with itself,
   $\alpha^*(c_n) = (s^{-1})_*(c_n)$.

No cited source states 1 or 2; both are direct computations from the definitions, given below.
Milne's Remark I.12.5 states without proof the Galois compatibility that they serve.

For 1, $\alpha$ is the base change of $\mathrm{id}_A$ along $\operatorname{Spec} \sigma$, so it
commutes with the base changes to $K$ of $n_A$ and of the group law of $A$. For a $K$-point $b$ of
$A_K$, the $K$-point $\alpha \circ b \circ (\operatorname{Spec} \sigma)^{-1}$ is $\sigma^{-1} b$: on
an affine open $\operatorname{Spec} R$ of $A$, $b$ is a $k$-algebra map $R \to K$, and that point is
its composite with $\sigma^{-1}$. Since $\alpha$ commutes with the group law,
$\alpha \circ t_b = t_{\sigma^{-1} b} \circ \alpha$, which is the second identity for $b = \sigma a$.
For 2, by 1 the morphism
$\theta \colon A_K \to A_K \times_{n_{A_K}, A_K, \alpha} A_K$, $y \mapsto (\alpha(y), n_{A_K}(y))$,
is an isomorphism over the second factor, and $\theta(y + \sigma a) = (\alpha(y) + a, n_{A_K}(y))$
for $a \in A_n(K)$; so $\theta$ carries the action of $a$ by $t_{\sigma a}$ to the action of $a$ on
the inverse image. The class of a torsor whose action is twisted by the automorphism $s$ is
$(s^{-1})_*$ of the original class, and inverse image sends the class of a torsor to that of its
fibre product
([The class of a torsor](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
item 2, and [Inverse image of torsor classes](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/inverse-image-of-torsor-classes.md)).

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Galois Scheme Operator](../../l-adic-cohomology/geometric-adic-galois-operators/galois-scheme-operator.md),
  for the automorphism $\alpha = \mathrm{id}_A \times \operatorname{Spec} \sigma$ of $A_K$
- [Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), for
  the torsor given by $n_{A_K}$
- [Inverse image of torsor classes](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/inverse-image-of-torsor-classes.md),
  for the classes of torsors and their inverse images
- [The class of a torsor](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
  for the maps $(s^{-1})_*$ and the class of a twisted torsor (its item 2)
- [Torsors and first cohomology](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md),
  for $c_n$ as an element of $H^1(A_{K, \mathrm{et}}, A_n(K))$

## Proof depends on

- [Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), for
  the torsor structure of $n_{A_K}$ (its item 1)
- [Inverse image of torsor classes](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/inverse-image-of-torsor-classes.md),
  for inverse images of classes
- [The class of a torsor](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
  for the twisting of the action (its item 2)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 12.5, p. 56, the Galois
  compatibility that this computation serves, which Milne states without proof.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, the compatibility of principal bundles and associated bundles with any base change,
  p. 228.
