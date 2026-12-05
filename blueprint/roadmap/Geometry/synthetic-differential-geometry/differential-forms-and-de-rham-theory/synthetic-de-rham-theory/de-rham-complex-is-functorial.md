# The de Rham complex is a contravariantly functorial cochain complex

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom.
Every map $f:M\to N$ gives a map of de Rham complexes
$f^*:\Lambda^\bullet(N)\to\Lambda^\bullet(M)$, $d\,f^*=f^*d$, and hence $R$-linear maps
$H^n(f)=f^*:H^n(N)\to H^n(M)$, making each $H^n$ a contravariant functor.

## Depends on

- [The de Rham complex of an object](de-rham-complex.md)

## Proof depends on

- [Infinitesimal singular rectangles and their boundary](../currents-and-stokes-theorem/infinitesimal-current.md)
- [Stokes' formula for infinitesimal rectangles defines the coboundary](../currents-and-stokes-theorem/stokes-for-infinitesimal-currents.md)

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, the naturality $d(f^*\omega)=f^*(d\omega)$, and the functoriality of $H^n$. Section IV.1 works with an object of an
  unspecified model, and its proofs use only the Kock–Lawvere axiom and, where the page assumes it,
  the integration axiom; §IV.3, before Lemma 3.2, calls these the synthetic results of §IV.1, valid in
  every model of synthetic differential geometry.
