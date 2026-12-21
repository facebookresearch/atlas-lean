# Coordinate translation generator and its spectral type

On complex $L^2(\mathbb R^3)$, fix a standard coordinate vector $e_j$ and consider $(T_j(t)\psi)(x)=\psi(x-te_j)$. Its self-adjoint generator in $T_j(t)=e^{-itP_j}$ is the closure of $-i\partial_{x_j}$ on the Schwartz space. This generator is unitarily equivalent, by Fourier transformation in angular frequency $p$, to multiplication by $p_j$. It has purely absolutely continuous spectrum equal to $\mathbb R$. The assertion concerns the generator, not the spectrum of a single translation $T_j(t)$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Infinitesimal generator of a one-parameter unitary group](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Fourier transform on the Schwartz space](../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Coordinate modulation generator and its spectral type](coordinate-modulation-generator-and-its-spectral-type.md): unitary conjugation transfers the modulation generator, its spectral type and its Schwartz core; the Fourier transform and its inverse preserve Schwartz functions.
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): under the angular-frequency unitary transform the translate has multiplier $e^{-itp_j}$. Under the linked $2\pi$ frequency convention this is $e^{-2\pi it\xi_j}$: the corresponding angular coordinate is $p=2\pi\xi$ with unitary Jacobian rescaling.
- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): Inversion on Schwartz functions and density make the Fourier isometry onto. The derivative multiplier comes instead from integration by parts in (7.4): $\widehat{\partial_j\psi}(p)=ip_j\widehat\psi(p)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=219), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.1, (8.3)–(8.4) and discussion of essential self-adjointness and Fourier equivalence, pp. 207–208; §7.1, Fourier convention (7.3), p. 187; differentiation (7.4), proved by integration by parts, and the translation identity (7.5) of Lemma 7.2, stated with proof left as an exercise, p. 188; Plancherel, Theorem 7.5, p. 190.
