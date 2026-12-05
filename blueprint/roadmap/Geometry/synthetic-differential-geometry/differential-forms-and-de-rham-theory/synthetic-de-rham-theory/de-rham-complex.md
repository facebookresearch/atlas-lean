# The de Rham complex of an object

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom.
Let $M$ be an object. The **$n$-forms** on $M$ are the $R$-valued forms on microcubes,
$\Lambda^n(M):=E^n(M,R)$, and the **exterior derivative** $d:\Lambda^n(M)\to\Lambda^{n+1}(M)$ is their
coboundary. In Moerdijk and Reyes's description, an $n$-form is a map
$M^{D^n}\times D^n\to R$, $(\gamma,h)\mapsto\int_{(\gamma,h)}\omega$, that is homogeneous, alternating and
vanishes when some $h_i=0$; by Kock's
[correspondence with functions of infinitesimal rectangles](../currents-and-stokes-theorem/forms-are-determined-by-rectangles.md)
these are exactly the maps $h_1\cdots h_n\cdot\omega(\gamma)$ for the forms $\omega$ on microcubes, and in
both descriptions $d$ is given by Stokes' formula for infinitesimal cubes. A map $f:M\to N$ induces
$f^*:\Lambda^n(N)\to\Lambda^n(M)$, $(f^*\omega)(\gamma)=\omega(f\circ\gamma)$.

The **de Rham complex** of $M$ is
$\cdots\to\Lambda^{n-1}(M)\xrightarrow{d}\Lambda^n(M)\xrightarrow{d}\Lambda^{n+1}(M)\to\cdots$, with
$\Lambda^n(M)=0$ for $n<0$, and the **de Rham cohomology** $H^n(M)$ is the $R$-module of closed
$n$-forms, the kernel of $d$, modulo the exact $n$-forms, the image of $d$, which are closed.

## Depends on

- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)
- [The coboundary of forms on microcubes](../classical-differential-forms/exterior-derivative.md)
- [The exterior derivative of forms on microcubes squares to zero](exterior-derivative-squares-to-zero-on-microcube-forms.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Elementary topos](../../../../CategoryTheory/topos-theory/elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, the definition of $n$-forms by (1)–(3), exterior differentiation, the de Rham complex and the de Rham cohomology. Section IV.1 works with an object of an
  unspecified model, and its proofs use only the Kock–Lawvere axiom and, where the page assumes it,
  the integration axiom; §IV.3, before Lemma 3.2, calls these the synthetic results of §IV.1, valid in
  every model of synthetic differential geometry.
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Definition 14.2, Proposition 14.4 and Theorem 14.5, for the same forms and coboundary on
  microcubes. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
