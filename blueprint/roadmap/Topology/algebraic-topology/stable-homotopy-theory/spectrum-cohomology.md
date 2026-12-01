# The reduced cohomology theory of a spectrum

Let $E$ be a spectrum. On based CW complexes the groups

$$
\widetilde E^q(X)=[\Sigma^\infty X,\Sigma^q E],\qquad q\in\mathbb Z,
$$

with pullback by precomposition and the suspension isomorphisms
from stabilization, form a reduced generalized cohomology theory.

## Proof sketch

The suspension spectrum functor, as a left adjoint, takes homotopy
cofibers and wedges to cofibers and coproducts of spectra. Mapping a
cofiber sequence into $\Sigma^q E$ gives a fiber sequence of mapping
spaces and hence the required exact sequence on homotopy classes.
Maps out of a coproduct are a product of maps from its summands.

## Depends on

- [Reduced generalized cohomology theories](generalized-cohomology.md)
- [The category of spectra](spectra.md)
- [Suspension spectra](suspension-spectra.md)

## Proof depends on

- [Suspension spectra](suspension-spectra.md), for the suspension-spectrum adjunction.
- [A CW subcomplex is a cofibration](../homotopy-theory/cw-pair-cofibration.md), so the quotient represents the homotopy cofiber.

## Expansion

Isolate the comparison between based CW quotients and homotopy
cofibers, and show that suspension spectra preserve these cofibers
and wedges. Separate the exact sequence obtained by mapping out of a
cofiber into a fixed spectrum, then match its maps with pullback and
the suspension isomorphism in the reduced theory.

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-latex2.pdf), University of Chicago Press, 1974, Part III, §6, Proposition 6.1 and the discussion following it, for the represented theory and its passage to based CW complexes.
