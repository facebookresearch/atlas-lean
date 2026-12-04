# Differentiation of phase resolvents on fixed levels

For the phase datum put $\beta=1-t$, $\Delta_t=\Delta^\beta$ and $R_t(\lambda)=(\lambda-\Delta_t)^{-1}$ on a fixed contour left of all spectra. For each real $s$, $\varepsilon>0$ and fixed contour point $\lambda$, this is a continuously differentiable family in bounded operators $H^{s+\varepsilon}\to H^s$, including one-sided endpoints, with

$$\partial_tR_t(\lambda)=R_t(\lambda)\dot\Delta_tR_t(\lambda), \dot\Delta_t=-\Delta_t\log\Delta.$$

The unbounded product is the bounded spectral extension on these fixed levels.

## Proof sketch

Differentiate the scalar multiplier $(\lambda-x^{1-t})^{-1}$. Its first and second parameter derivatives are bounded by fixed logarithmic powers times a resolvent factor; the positive epsilon input margin controls those powers uniformly. Spectral norm calculus gives the Taylor and derivative-difference bounds. The displayed operator identity follows on the smooth core and identifies the extension. No operator-norm convergence on an unshifted H level is asserted at t=1.

## Depends on

- [The spectral phase operator family](../phase-calculus/phase-dirac-operator-family.md)
- [The full Hilbert scale of an invertible spectral operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/invertible-spectral-hilbert-scale.md)

## Proof depends on

- [Uniform weighted resolvents of the phase Laplacians](../phase-calculus/uniform-phase-laplacian-resolvents.md)
- [Logarithmic spectral powers have arbitrarily small positive order](../phase-calculus/spectral-logarithm-order.md)
- [The spectral-integral norm identity](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/spectral-integral-norm-identity.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Resolvent differentiation in the proof of Lemma7.10, pp.114–115; the fixed-level margin is explicit.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics, Graduate Studies in Mathematics 99, AMS, 2009, checked author edition — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Spectral norm calculus, Theorem3.1, pp.90–91.
