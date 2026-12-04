# The even phase cochain variation identity

For the evaluated phase cochains, set $W_{n-1}^t=\frac12 B\Phi_n^t$. It is a cyclic (n−1)-cochain and

$$bW_{n-1}^t=\partial_t C_n^t.$$

The identity holds pointwise for every coefficient tuple, with the normalized b,B convention and one-sided parameter derivatives at the endpoints.

## Proof sketch

Re-run the cyclic Leibniz/product-commutator calculation on the smooth core with the phase resolvents; no selected-calculus membership is inferred for D_t. The calculation of BbPhi and differentiation of the inserted-D sum give bBPhi=the derivative of that sum plus (2z+n) times the ordinary dot-Dirac cyclic sum. All terms, including [Delta_t,a] and [D_t,dotD_t]_gr, satisfy the uniform trace profiles. The factor 2z+n vanishes at z_n, and the half prefactor gives the displayed derivative. Cyclicity follows from the normalized Connes operator. Trace cutoffs justify the unbounded cyclic operations and continuation.

## Depends on

- [The evaluated even cochain along the phase path](evaluated-even-phase-cochain-family.md)
- [The even phase insertion cochain](even-phase-insertion-cochain.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Differentiation of phase resolvents on fixed levels](phase-resolvent-parameter-derivative.md)
- [Uniform trace bounds for even phase words](uniform-even-phase-trace-words.md)
- [Trace-norm convergence of internal spectral cutoffs](spectral-cutoff-product-trace-convergence.md)
- [Holomorphy and parameter regularity of phase trace brackets](phase-bracket-holomorphy-and-parameter-regularity.md)
- [Differentiation of phase commutators with an order margin](../phase-calculus/phase-commutator-parameter-derivative.md)

## Expansion

- Construct the normalized scalar b,B maps and their tensor/coefficient comparisons in the actual held Hochschild model.
- Compare the phase-context graded cyclic/product/Dirac calculations with these cochains. Compression of A is not a homomorphism; any finite-window product errors must be controlled by the stated trace-cutoff lemma.
- Compare the analytic parameter derivative with the cochain maps and the local gamma-pole continuation.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma7.10 and its complete Bb calculation and resolvent differentiation, pp.114–115; the half prefactor follows from C_n=one-half of the inserted-D sum.
