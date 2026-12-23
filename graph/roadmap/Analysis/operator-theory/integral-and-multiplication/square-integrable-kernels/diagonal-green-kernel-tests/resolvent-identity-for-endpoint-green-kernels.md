# Resolvent identity for endpoint Green kernels

For the canonical kernel $G$ of the separated self-adjoint realization $A$, let $z,w\in\rho(A)$. For interior $x,y$ the difference at those two parameters is

$$G(z,x,y)-G(w,x,y)=(z-w)\int_a^b G(z,x,t)G(w,t,y)r(t)\,dt.$$

The integration is over the shared spatial variable. The second kernel is taken at $w$, not automatically at $\bar z$.

## Depends on

- [Canonical Green kernel from endpoint solutions](canonical-green-kernel-from-endpoint-solutions.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): For fixed interior $x,y$, the row and column are each in weighted $L^2$: the endpoint formula is a multiple of the corresponding endpoint solution near each end. Thus their product is integrable; neither full kernel need be square integrable.
- [First resolvent identity for a closed operator](../../../spectral-theory/partial-hilbert-operators/first-resolvent-identity-for-a-closed-operator.md): the convention is $R_A(z)=(A-zI)^{-1}$, with $R_A(w)$ acting first in the product.
- [Almost-everywhere properties hold on a dense set for measures positive on open sets](../../../../../MeasureTheory/measures/regular-measures/almost-everywhere-properties-hold-on-a-dense-set.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Expansion

For fixed interior $x$, attach the row formula for $R_A(z)R_A(w)$ on compactly supported test functions and the continuity in $y$ of the integral above. The formula must identify the canonical representatives even at $y=x$, without requiring either kernel to be square integrable on the product.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=241), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.2, proof of Lemma 9.12, first displayed identity on p. 229; §2.4, (2.84), p. 85, for the sign of the first resolvent identity; §9.2, (9.27)–(9.28), p. 224.
- Emmanuel Kowalski, [*Spectral theory in Hilbert spaces*](https://people.math.ethz.ch/~kowalski/spectral-theory.pdf#page=75), ETH Zürich, FS 2009, §4.5, Definition 4.34 and Proposition 4.35(2), pp. 70–71, for the operator identity with the opposite convention $(zI-A)^{-1}$.
- Pinned Mathlib, [density and uniqueness of continuous representatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L108-L130), `MeasureTheory.Measure.dense_of_ae` and `MeasureTheory.Measure.eq_of_ae_eq`, for measures positive on nonempty open sets.
