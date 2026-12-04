# The EKMM category of S-modules

In the EKMM linear-isometries construction, an $S$-module is an $\mathcal L$-spectrum $M$ for which the canonical unit map $S\wedge_{\!\mathcal L}M\to M$ is an isomorphism. The category $\mathscr M_S$ is the full category of these unital objects. Its tensor is $M\wedge_SN=M\wedge_{\!\mathcal L}N$, and its internal function object is $F_S(M,N)=S\wedge_{\!\mathcal L}F_{\mathcal L}(M,N)$. These definitions specify the EKMM point-set model.

## Depends on

- [The source L-spectrum carrier](carrier-foundations/linear-isometries-and-l-spectra/l-spectrum.md)
- [The actual canonical unit map of an L-spectrum](carrier-foundations/operadic-smash-and-function-spectra/canonical-l-spectrum-unit-map.md)
- [The balanced operadic smash of L-spectra](carrier-foundations/operadic-smash-and-function-spectra/operadic-smash-coequalizer.md)
- [The function L-spectrum constructor](carrier-foundations/operadic-smash-and-function-spectra/function-l-spectrum.md)

## Proof sketch

The strict sphere self-smash isomorphism and the canonical unit-map coherence show that $S\wedge_{\!\mathcal L}E$ is unital for every $\mathcal L$-spectrum $E$ and that the operadic smash restricts to these unital objects. Correct the function $\mathcal L$-spectrum by $S\wedge_{\!\mathcal L}-$ to obtain the function object in the full unital category. This supplies the point-set constructor dependencies of the existing definition; it does not identify this carrier with a modern spectrum model.

## Proof depends on

- [The strict sphere self-smash isomorphism](carrier-foundations/operadic-smash-and-function-spectra/sphere-operadic-self-smash.md)

## Expansion

Represent the actual EKMM $\mathcal L$-spectrum, linear-isometries twisted half-smash, canonical unit map and function-spectrum constructors used by this definition. A supplied modern stable infinity-category or symmetric-spectrum model is not the same carrier without its model comparison.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), II Section 1, Definition 1.1, pp. 31–32; Theorem 1.6, p. 33.
