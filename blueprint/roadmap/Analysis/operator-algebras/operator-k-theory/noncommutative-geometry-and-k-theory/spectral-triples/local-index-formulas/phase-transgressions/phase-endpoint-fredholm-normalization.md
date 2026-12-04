# The phase endpoint has the normalized Fredholm coefficient

For F=D_1 and every coefficient tuple,

$$C_n^1(a_0,\ldots,a_n)=\frac{\Gamma_E(n/2+1)}{2n!}\operatorname{Tr}(\Gamma F[F,a_0]\cdots[F,a_n])=\chi_n(F)(a_0,\ldots,a_n).$$

The normalized Fredholm character is restricted from its external-unitization model to the represented algebra. The exponent condition n>d+1 supplies trace class for the product.

## Proof sketch

At the endpoint Delta_1=I, so the resolvents are scalar. There are n+1 Dirac insertion terms, with j=0 through n. Moving F to the front changes sign (−1)^(j+1), cancelling its prefix sign. Cauchy's formula gives Gamma(z+n+1)/(2n!) times the displayed trace; evaluate at z=−n/2. The Schatten factorization makes [F,a] belong to S_(n+1), and Holder gives trace class. This keeps the full n+1-term sum and the stated normalization.

## Depends on

- [The evaluated even cochain along the phase path](evaluated-even-phase-cochain-family.md)
- [The normalized periodic Fredholm cocycle](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/higson-normalized-fredholm-character.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Holomorphy and parameter regularity of phase trace brackets](phase-bracket-holomorphy-and-parameter-regularity.md)
- [Schatten factorization of a positive smoothing bound](../phase-calculus/positive-scale-schatten-factorization.md)
- [Hölder multiplication for Schatten operators](../../../../../../operator-theory/spectral-theory/schatten-holder-inequality.md)
- [The raw cyclic cocycle of a summable Fredholm module](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/fredholm-raw-cyclic-cocycle.md)

## Expansion

- Construct the scalar dual coefficient model $N_{\mathbb C}=\operatorname{Hom}_{\mathbb C}(A,\mathbb C)$ with $(a\cdot f\cdot b)(x)=f(bxa)$ and its multilinear/tensor currying.
- Compare the local holomorphic continuation and parameter trace values with the normalized b,B cochain model, retaining the held generic Hochschild construction.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), The endpoint calculation of Theorem7.12, pp.115–116; the complete insertion sum is j=0,...,n despite the displayed truncated lower index.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Normalized Fredholm character, Theorems2.19–2.21, p.80.
