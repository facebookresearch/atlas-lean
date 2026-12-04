# The de Rham complex of an object

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom. Let $M$ be any object. An **$n$-form** on $M$ is a map
$\omega:M^{D^n}\times D^n\to R$, $(\gamma,h_1,\dots,h_n)\mapsto\int_{(\gamma,h_1,\dots,h_n)}\omega$, on the
infinitesimal $n$-cubes of $M$ that is

- homogeneous: $\omega(a\cdot_i\gamma,h_1,\dots,h_n)=a\cdot\omega(\gamma,h_1,\dots,h_n)$, where
  $(a\cdot_i\gamma)(x_1,\dots,x_n)=\gamma(x_1,\dots,ax_i,\dots,x_n)$;
- alternating: $\omega(\sigma\gamma,h_1,\dots,h_n)=\mathrm{sgn}(\sigma)\cdot\omega(\gamma,h_{\sigma(1)},\dots,h_{\sigma(n)})$,
  where $\sigma\gamma$ is $\gamma$ composed with the coordinate permutation induced by $\sigma$; and
- degenerate: $\omega(\gamma,h_1,\dots,0,\dots,h_n)=0$.

By the Kock–Lawvere axiom, $\omega(\gamma,h)=h_1\cdots h_n\cdot\tilde\omega(\gamma)$ for a unique
homogeneous alternating $\tilde\omega:M^{D^n}\to R$, so $n$-forms are the $R$-valued forms on
microcubes; they form the $R$-module $\Lambda^n(M)$. The **exterior derivative**
$d:\Lambda^n(M)\to\Lambda^{n+1}(M)$ is defined by Stokes' formula for infinitesimal cubes,
$\int_{(\gamma,h_1,\dots,h_{n+1})}d\omega=\int_{\partial(\gamma,h_1,\dots,h_{n+1})}\omega$, where
$\partial(\gamma,h_1,\dots,h_{n+1})=\sum_{i=1}^{n+1}\sum_{\alpha=0,1}(-1)^{i+\alpha}F_{i\alpha}(\gamma,h_1,\dots,h_{n+1})$
is the boundary of an infinitesimal cube, with the faces $F_{i\alpha}$ of infinitesimal rectangles; since $\partial\circ\partial=0$, also $d\circ d=0$. A map
$f:M\to N$ induces $f^*:\Lambda^n(N)\to\Lambda^n(M)$, $(f^*\omega)(\gamma,h)=\omega(f\circ\gamma,h)$, with
$d\,f^*=f^*d$.

The **de Rham complex** of $M$ is
$\cdots\to\Lambda^{n-1}(M)\xrightarrow{d}\Lambda^n(M)\xrightarrow{d}\Lambda^{n+1}(M)\to\cdots$, with
$\Lambda^n(M)=0$ for $n<0$, and the **de Rham cohomology** $H^n(M)$ is the $R$-module of closed
$n$-forms (the kernel of $d$) modulo exact $n$-forms (the image of $d$). Each map $f:M\to N$ induces
$H^n(f)=f^*:H^n(N)\to H^n(M)$, so that $H^n$ is a contravariant functor.

## Depends on

- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)
- [The coboundary of forms on microcubes](../classical-differential-forms/exterior-derivative.md)
- [Currents and infinitesimal rectangles](../currents-and-stokes-theorem/infinitesimal-current.md)
- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)

## Proof depends on

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, the definition of $n$-forms by (1)–(3), the boundary of infinitesimal
  cubes, exterior differentiation, the de Rham complex and the de Rham cohomology.
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Definition 14.2 and Theorem 14.5, for the same forms and coboundary on
  microcubes. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
