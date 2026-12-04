# The even phase endpoints are cyclically cohomologous

The phase transgression satisfies

$$bQ_{n-1}^{\mathrm{phase}}=C_n^1-C_n^0, BQ_{n-1}^{\mathrm{phase}}=0.$$

Thus, inserted as a finite periodic tuple, it cobounds the difference of the endpoint even cyclic cocycles.

## Proof sketch

Integrate the pointwise variation identity and use the scalar fundamental theorem of calculus. The second identity is the integral of B^2Phi=0. Cyclicity follows by expanding the graded Dirac insertions and applying controlled trace cyclicity. The variation identity and b²=0 keep bC_n^t constant in t, and it is zero at t=0. Every tuple is finite, so no improper cochain completion is needed.

## Depends on

- [The integrated even phase transgression](even-phase-transgression-cochain.md)
- [The evaluated even cochain along the phase path](evaluated-even-phase-cochain-family.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The even phase cochain variation identity](even-phase-cochain-variation-identity.md)
- [The evaluated Dirac functional is a cyclic cocycle](../dirac-insertion-and-scaling/evaluated-even-dirac-cocycle.md)

## Expansion

- Construct the normalized scalar b,B maps and their tensor/coefficient comparisons in the actual held Hochschild model.
- Compare the phase-context graded cyclic/product/Dirac calculations with these cochains. Compression of A is not a homomorphism; any finite-window product errors must be controlled by the stated trace-cutoff lemma.
- Compare the analytic parameter derivative with the cochain maps and the local gamma-pole continuation.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma7.10 and the integrated endpoint comparison in Theorem7.12, pp.114–116.
