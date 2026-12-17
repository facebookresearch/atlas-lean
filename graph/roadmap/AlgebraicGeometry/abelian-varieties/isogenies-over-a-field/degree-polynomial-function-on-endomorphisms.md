# The degree is a homogeneous polynomial function on the endomorphism algebra

Let $A$ be an [abelian variety](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g$ over a field $k$. For an
[endomorphism](../homomorphisms-of-abelian-schemes.md) $\varphi$ of $A$, let $\deg \varphi$ be the degree of $\varphi$ if
$\varphi$ is an isogeny, and $0$ otherwise. Since $\deg(n\varphi) = n^{2g} \deg \varphi$, this extends to
$\operatorname{End}^0(A) = \operatorname{End}(A) \otimes \mathbb{Q}$ by setting $\deg \varphi = n^{-2g} \deg(n\varphi)$ whenever
$n\varphi \in \operatorname{End}(A)$. Then $\varphi \mapsto \deg \varphi \colon \operatorname{End}^0(A) \to \mathbb{Q}$ is a homogeneous
polynomial function of degree $2g$ on $\operatorname{End}^0(A)$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md), for
  $\operatorname{End}(A)$
- [Isogenies of abelian schemes](../isogenies-of-abelian-schemes.md), for the degree of an isogeny

## Proof depends on

- [Degree of multiplication by n](degree-of-multiplication-by-n.md), for $\deg n_A = n^{2g}$, which gives
  $\deg(n\varphi) = n^{2g} \deg \varphi$

## Remarks

- the degree: for $\alpha \in \operatorname{End}(A)$, $\deg \alpha$ is the degree of $\alpha$ if
  $\alpha$ is an isogeny and $0$ otherwise, and $\deg$ extends to a homogeneous polynomial function of
  degree $2 \dim A$ on $\operatorname{End}(A) \otimes \mathbb{Q}$ (Milne, Proposition I.10.13, through
  Lemma I.10.12 and intersection numbers; Proposition 12.4 of the 1986 survey);

## Sources

- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, the definition of $\deg$ on $\operatorname{End}^0(A)$ and Proposition 12.4 with its proof, p. 123, over the
  arbitrary base field of the chapter's conventions.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Lemma 10.12 and Proposition 10.13, p. 47, with the
  proof of 10.13, p. 48.
