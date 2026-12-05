# Homotopy invariance of de Rham cohomology

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom and,
with a preorder compatible with its ring structure, the integration axiom; write $I=[0,1]$.
Maps $f,g:M\to N$ are **homotopic** if $f=F_0$ and $g=F_1$ for some $F:I\times M\to N$, and $M$ and $N$ are
**homotopy equivalent** if there are maps $f:M\to N$ and $g:N\to M$ with $g\circ f$ and $f\circ g$
homotopic to the identities. If $f$ and $g$ are homotopic, then $H^q(f)=H^q(g):H^q(N)\to H^q(M)$ for
every $q$; in particular, homotopy equivalent objects have isomorphic de Rham cohomology.

## Depends on

- [The de Rham complex of an object](de-rham-complex.md)
- [The de Rham complex is a contravariantly functorial cochain complex](de-rham-complex-is-functorial.md)
- [Closed intervals of the line](../../synthetic-calculus-and-integration/the-integration-axiom/closed-interval.md)

## Proof depends on

- [The homotopy formula for differential forms](homotopy-formula.md)

## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, Corollary 1.4 (Homotopy Invariance). Section IV.1 works with an object of an
  unspecified model, and its proofs use only the Kock–Lawvere axiom and, where the page assumes it,
  the integration axiom; §IV.3, before Lemma 3.2, calls these the synthetic results of §IV.1, valid in
  every model of synthetic differential geometry.
