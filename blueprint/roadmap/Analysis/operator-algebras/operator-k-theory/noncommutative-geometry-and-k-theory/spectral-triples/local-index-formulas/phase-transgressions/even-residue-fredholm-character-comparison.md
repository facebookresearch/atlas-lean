# The even residue class has the normalized Fredholm representative

For even invertible residue data with separable H and the fixed even n≥2 satisfying n>d+1, its finite residue cocycle Phi and the normalized Fredholm character chi_n(F), inserted in degree n, differ by a finite (b+B) coboundary. With Q_res from the existing residue-to-one-degree transgression, a cobounding tuple is $Q_{\mathrm{res}}-\iota_{n-1}Q_{n-1}^{\mathrm{phase}}$.

## Proof sketch

The existing finite transgression gives (b+B)Q_res=Phi−iota_n C_n^0. The phase transgression gives iota_n(C_n^1−C_n^0), and the endpoint normalization identifies C_n^1 with chi_n(F). Subtract the two finite coboundaries. The result follows in the specified coefficient model without assuming a general ordinary-KK-to-periodic-cyclic factorization.

## Depends on

- [The spectral residue cochain](../residue-cocycles/spectral-residue-cocycle.md)
- [The residue sequence is a finite periodic cocycle](../residue-cocycles/finite-periodic-residue-cocycle.md)
- [A finite transgression to one even cyclic degree](../dirac-insertion-and-scaling/residue-to-even-cyclic-transgression.md)
- [The phase endpoint has the normalized Fredholm coefficient](phase-endpoint-fredholm-normalization.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The even phase endpoints are cyclically cohomologous](even-phase-cyclic-coboundary.md)

## Expansion

- Construct the normalized scalar b,B maps and their tensor/coefficient comparisons in the actual held Hochschild model.
- Compare the phase-context graded cyclic/product/Dirac calculations with these cochains. Compression of A is not a homomorphism; any finite-window product errors must be controlled by the stated trace-cutoff lemma.
- Compare the analytic parameter derivative with the cochain maps and the local gamma-pole continuation.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorems7.1 and7.12 with their finite and phase transgressions, pp.109–116.
