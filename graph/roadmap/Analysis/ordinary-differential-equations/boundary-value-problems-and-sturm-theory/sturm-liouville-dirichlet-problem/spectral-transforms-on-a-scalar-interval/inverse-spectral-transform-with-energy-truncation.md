# Inverse spectral transform with energy truncation

On $I=(a,b)$ let $\tau f=r^{-1}(-(pf')'+qf)$, with real $p^{-1},q,r\in L^1_{\rm loc}(I)$ and $p,r>0$ almost everywhere. Let $A$ be a self-adjoint realization in $L^2(I,r\,dx)$ with separated endpoint conditions (a boundary condition at each limit-circle end, none at a limit-point end). Let $U$ be the unitary spectral map into $\bigoplus_{j=1}^k L^2(\mathbb R,\mu_j)$, with forward integral kernel $u_j(\lambda,x)$ multiplying the input without conjugation. For spectral data $F=(F_j)$ its inverse is represented by

$$(U^{-1}F)(x)=\sum_{j=1}^k\int_{\mathbb R}\overline{u_j(\lambda,x)}F_j(\lambda)\,d\mu_j(\lambda).$$

Take integrals by truncating the energy to $[-R,R]$ and passing to the limit in the **spatial** $L^2(I,r\,dx)$ norm; the sum over channels is the orthogonal-sum limit if there are countably many. No pointwise convergence is required.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Forward kernels for a scalar spectral transform](forward-kernels-for-a-scalar-spectral-transform.md): unitarity makes inversion the adjoint of the forward map, introducing conjugation.
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the pairing for the adjoint of the unitary forward map identifies its inverse and conjugates the kernel.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): interchange the spatial and spectral integrals on localized data, where the pairings are integrable.

## Expansion

Attach the localized kernel pairing and extension by unitarity and density from the proof of Lemma 9.13, p. 233, including the spatial-norm convergence for energy cutoffs in (9.43), p. 232.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=244), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, Lemma 9.13, (9.43), p. 232 and the unitarity calculation on p. 233; §3.1, Lemma 3.4, p. 106.
