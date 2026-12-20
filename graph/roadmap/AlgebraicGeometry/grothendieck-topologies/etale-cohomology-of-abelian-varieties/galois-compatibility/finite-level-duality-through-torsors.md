# The finite-level duality through the torsor of multiplication by n

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a separably closed field $k$, $\ell$
a prime different from the characteristic of $k$, and $n = \ell^m$ for an integer $m \ge 1$.
Multiplication by $n$,
$n_A \colon A \to A$, with $A_n(k)$ acting by translations, is a Galois covering of $A$ with group
$A_n(k)$
([Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), item
1), so an $A_n(k)$-torsor on $A_{\mathrm{et}}$; let
$c_n \in H^1(A_{\mathrm{et}}, A_n(k))$ be its class
([The torsor of a Galois covering](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsor-of-a-galois-covering.md)
and [The class of a torsor](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md)).
Then for every homomorphism $f \colon A_n(k) \to \mathbb{Z}/n\mathbb{Z}$, the class $f \circ \rho_n$
of $H^1(A_{\mathrm{et}}, \mathbb{Z}/n\mathbb{Z})$, through the identification of
$H^1(A_{\mathrm{et}}, \mathbb{Z}/n\mathbb{Z})$ with
$\operatorname{Hom}_{\mathrm{cont}}(\pi_1(A, 0), \mathbb{Z}/n\mathbb{Z})$, is $f_*(c_n)$, the image of
$c_n$ under the map induced by $f$ on coefficients. That is, the map
$f \mapsto f \circ \rho_n$ of
[Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), item 4,
the map $\iota_m$ of
[First étale cohomology of an abelian variety with finite coefficients](../first-etale-cohomology-with-finite-coefficients.md),
is $f \mapsto f_*(c_n)$, which involves no base point.

This is the functoriality in the group of the correspondence in SGA 1, XI, §5 between principal
coverings pointed over the base point and continuous homomorphisms from $\pi_1$.

For the proof, identify $H^1(A_{\mathrm{et}}, A_n(k))$ with
$\operatorname{Hom}_{\mathrm{cont}}(\pi_1(A, 0), A_n(k))$ by
[The étale fundamental group and first étale cohomology with finite coefficients](../../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
item 2, for $M = A_n(k)$. It sends $c_n$ to the homomorphism $\rho$ with $\gamma x = x + \rho(\gamma)$
for $x$ in the fibre $A_n(k)$ of $n_A$ over $0$; taking $x = 0$ gives
$\rho(\gamma) = \gamma \cdot 0 = \rho_n(\gamma)$. The identification is natural in $M$, so for
$f \colon A_n(k) \to \mathbb{Z}/n\mathbb{Z}$ it sends $f_*(c_n)$ to $f \circ \rho_n$.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), for
  the covering $n_A$, its group $A_n(k)$ and the homomorphism $\rho_n$
- [The torsor of a Galois covering](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsor-of-a-galois-covering.md),
  for the torsor of $n_A$
- [The class of a torsor](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/class-of-a-torsor.md),
  for the class $c_n$ and the maps $f_*$
- [Torsors and first cohomology](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md),
  for the class $c_n$ as an element of $H^1(A_{\mathrm{et}}, A_n(k))$

## Proof depends on

- [The étale fundamental group and first étale cohomology with finite coefficients](../../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for the identification of $H^1$ with homomorphisms from $\pi_1(A, 0)$, natural in the
  coefficients (its item 2)
- [Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), for
  $\rho_n(\gamma) = \gamma \cdot 0$ and $\gamma x = x + \rho_n(\gamma)$ (its item 2)

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, §5, p. 230 (a connected base with a geometric point) and p. 231, the source followed
  here: the canonical bijection $H^1(S, G) \cong H^1(\pi_1, G)$, functorial in $G$, which for a
  constant group comes from the correspondence between principal coverings pointed over the base
  point and continuous homomorphisms from $\pi_1(S, a)$.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §12, the paragraph after Theorem
  12.1, p. 55, which names the epimorphism $\pi_1(A, 0) \to A_{\ell^n}(k)$ given by the covering
  $\ell^n_A$.
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Example 11.3, p. 78.
