# The reduced cohomology theory of a spectrum

Choose an $\Omega$-spectrum with spaces $E_m$ representing $E$. For
each integer $q$, on based CW complexes put

$$
\widetilde E^q(X)=[\Sigma^m X,E_{m+q}]_*,
\qquad m\geq \max(0,-q),
$$

using based homotopy classes of maps of spaces. The adjoint structure
equivalences identify these groups as $m$ increases, and the resulting
functors form a reduced cohomology theory with its suspension
isomorphisms.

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

- J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974, Part III, §6, Proposition 6.1 and the discussion following it, for the represented theory and its passage to based CW complexes.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.F, for cohomology represented by an $\Omega$-spectrum.
